#ifndef SECP521R1_MODULE_SILENTPAYMENTS_MAIN_H
#define SECP521R1_MODULE_SILENTPAYMENTS_MAIN_H

#include "../../../include/secp521r1_silentpayments.h"
#include "../../hash.h"

/* Branchless compressed point serialization for secret-derived points (e.g. ECDH shared secrets). */
static void secp521r1_sp_ge_serialize_compressed_ct(unsigned char out67[67], const secp521r1_ge *pt) {
    secp521r1_fe x = pt->x;
    secp521r1_fe y = pt->y;
    secp521r1_fe_normalize(&x);
    secp521r1_fe_normalize(&y);
    out67[0] = (unsigned char)(0x02 | (secp521r1_fe_is_odd(&y) & 1));
    secp521r1_fe_get_b66(out67 + 1, &x);
    secp521r1_memclear_explicit(&x, sizeof(x));
    secp521r1_memclear_explicit(&y, sizeof(y));
}

/* Load a secret secp521r1_pubkey (such as an ECDH shared secret) without branching on
 * coordinates or short-circuiting validity checks; only the 1-bit illegal-arg status is declassified. */
static int secp521r1_sp_secret_pubkey_load(const secp521r1_context *ctx, secp521r1_ge *ge, const secp521r1_pubkey *pubkey) {
    secp521r1_fe x, y;
    int lim_ok = secp521r1_fe_set_b66_limit(&x, pubkey->data) &
                 secp521r1_fe_set_b66_limit(&y, pubkey->data + 66);
    int non_zero;
    SECP521R1_DECLASSIFY(ctx, &lim_ok, sizeof(lim_ok));
    if (!lim_ok) {
        secp521r1_callback_call(&ctx->illegal_callback, "Invalid pubkey");
        return 0;
    }
    secp521r1_ge_set_xy(ge, &x, &y);
    non_zero = !(secp521r1_fe_is_zero(&ge->x) & secp521r1_fe_is_zero(&ge->y));
    SECP521R1_DECLASSIFY(ctx, &non_zero, sizeof(non_zero));
    ARG_CHECK(non_zero);
    return 1;
}

static void secp521r1_sp_input_hash(secp521r1_scalar *out, const unsigned char *smallest_outpoint, size_t smallest_outpoint_len, const secp521r1_ge *sum_pubkey) {
    secp521r1_sha512 sha;
    unsigned char pub_ser[67];
    unsigned char hash64[64];

    secp521r1_sp_ge_serialize_compressed_ct(pub_ser, sum_pubkey);
    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"BIP0352/Inputs", 14);
    secp521r1_sha512_write(&sha, smallest_outpoint, smallest_outpoint_len);
    secp521r1_sha512_write(&sha, pub_ser, 67);
    secp521r1_sha512_finalize(&sha, hash64);
    secp521r1_scalar_set_b64(out, hash64);
    secp521r1_sha512_clear(&sha);
    secp521r1_memclear_explicit(pub_ser, sizeof(pub_ser));
    secp521r1_memclear_explicit(hash64, sizeof(hash64));
}

static void secp521r1_sp_shared_secret_tweak(secp521r1_scalar *t_k, const secp521r1_ge *shared_secret, uint32_t k) {
    secp521r1_sha512 sha;
    unsigned char ser[67];
    unsigned char kbuf[4];
    unsigned char hash64[64];

    secp521r1_sp_ge_serialize_compressed_ct(ser, shared_secret);
    secp521r1_write_be32(kbuf, k);

    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"BIP0352/SharedSecret", 20);
    secp521r1_sha512_write(&sha, ser, 67);
    secp521r1_sha512_write(&sha, kbuf, 4);
    secp521r1_sha512_finalize(&sha, hash64);
    secp521r1_scalar_set_b64(t_k, hash64);
    secp521r1_sha512_clear(&sha);
    secp521r1_memclear_explicit(ser, sizeof(ser));
    secp521r1_memclear_explicit(hash64, sizeof(hash64));
}

int secp521r1_silentpayments_recipient_create_label_tweak(const secp521r1_context *ctx, unsigned char *label_tweak66, const unsigned char *scan_seckey66, uint32_t label) {
    secp521r1_sha512 sha;
    secp521r1_scalar sk, m_tweak, zero;
    unsigned char kbuf[4];
    unsigned char hash64[64];
    int valid;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(label_tweak66 != NULL);
    ARG_CHECK(scan_seckey66 != NULL);

    secp521r1_scalar_set_int(&zero, 0);
    valid = secp521r1_scalar_set_b66_seckey(&sk, scan_seckey66);

    secp521r1_write_be32(kbuf, label);
    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"BIP0352/Label", 13);
    secp521r1_sha512_write(&sha, scan_seckey66, 66);
    secp521r1_sha512_write(&sha, kbuf, 4);
    secp521r1_sha512_finalize(&sha, hash64);
    secp521r1_scalar_set_b64(&m_tweak, hash64);
    secp521r1_scalar_cmov(&m_tweak, &zero, !valid);
    secp521r1_scalar_get_b66(label_tweak66, &m_tweak);

    secp521r1_scalar_clear(&sk);
    secp521r1_scalar_clear(&m_tweak);
    secp521r1_sha512_clear(&sha);
    secp521r1_memclear_explicit(hash64, sizeof(hash64));
    return valid;
}

int secp521r1_silentpayments_recipient_create_labeled_spend_pubkey(const secp521r1_context *ctx, secp521r1_pubkey *labeled_spend_pubkey, const secp521r1_pubkey *spend_pubkey, const unsigned char *label_tweak66) {
    secp521r1_ge pk, out_pt;
    secp521r1_gep t_proj, out_proj;
    secp521r1_scalar m_tweak;
    int overflow = 0;
    int ok;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(labeled_spend_pubkey != NULL);
    ARG_CHECK(spend_pubkey != NULL);
    ARG_CHECK(label_tweak66 != NULL);

    if (!secp521r1_pubkey_load(ctx, &pk, spend_pubkey)) {
        return 0;
    }

    /* label_tweak66 is derived from scan_seckey66 and must be multiplied via constant-time ecmult_gen. */
    secp521r1_scalar_set_b66(&m_tweak, label_tweak66, &overflow);
    secp521r1_scalar_cmov(&m_tweak, &secp521r1_scalar_one, overflow);
    secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &t_proj, &m_tweak);
    secp521r1_gep_add_ge(&out_proj, &t_proj, &pk);
    ok = !(overflow | secp521r1_gep_is_infinity(&out_proj));
    secp521r1_ge_set_gep(&out_pt, &out_proj);

    SECP521R1_DECLASSIFY(ctx, &ok, sizeof(ok));
    if (ok) {
        SECP521R1_DECLASSIFY(ctx, &out_pt, sizeof(out_pt));
        secp521r1_pubkey_save(labeled_spend_pubkey, &out_pt);
    }

    secp521r1_scalar_clear(&m_tweak);
    secp521r1_gep_clear(&t_proj);
    secp521r1_gep_clear(&out_proj);
    secp521r1_ge_clear(&out_pt);
    return ok;
}

int secp521r1_silentpayments_sender_create_outputs(const secp521r1_context *ctx, secp521r1_xonly_pubkey **outputs, const secp521r1_silentpayments_recipient *const *recipients, size_t n_recipients, const unsigned char *smallest_outpoint, size_t smallest_outpoint_len, const unsigned char *const *seckeys66, size_t n_seckeys) {
    secp521r1_scalar a_sum, input_hash, a_eff;
    secp521r1_gep a_pub_proj;
    secp521r1_ge a_pub;
    size_t i, j;
    int ret = 1;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(outputs != NULL);
    ARG_CHECK(recipients != NULL);
    ARG_CHECK(n_recipients > 0);
    ARG_CHECK(smallest_outpoint != NULL && smallest_outpoint_len > 0);
    ARG_CHECK(seckeys66 != NULL);
    ARG_CHECK(n_seckeys > 0);

    secp521r1_scalar_set_int(&a_sum, 0);
    {
        int keys_ok = 1;
        for (i = 0; i < n_seckeys; i++) {
            secp521r1_scalar ai;
            ARG_CHECK(seckeys66[i] != NULL);
            keys_ok &= secp521r1_scalar_set_b66_seckey(&ai, seckeys66[i]);
            secp521r1_scalar_add(&a_sum, &a_sum, &ai);
            secp521r1_scalar_clear(&ai);
        }
        keys_ok &= !secp521r1_scalar_is_zero(&a_sum);
        SECP521R1_DECLASSIFY(ctx, &keys_ok, sizeof(keys_ok));
        if (!keys_ok) {
            ret = 0;
            goto cleanup;
        }
    }

    secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &a_pub_proj, &a_sum);
    secp521r1_ge_set_gep(&a_pub, &a_pub_proj);
    secp521r1_sp_input_hash(&input_hash, smallest_outpoint, smallest_outpoint_len, &a_pub);
    secp521r1_scalar_mul(&a_eff, &input_hash, &a_sum);
    {
        int eff_zero = secp521r1_scalar_is_zero(&a_eff);
        SECP521R1_DECLASSIFY(ctx, &eff_zero, sizeof(eff_zero));
        if (eff_zero) {
            ret = 0;
            goto cleanup;
        }
    }

    /* Group by scan_pubkey without heap allocation: for each recipient i, count how many
     * earlier recipients j < i share the exact same scan_pubkey to determine counter k. */
    for (i = 0; i < n_recipients; i++) {
        secp521r1_ge b_scan, b_spend, ecdh_pt, out_pt;
        secp521r1_gep ecdh_proj, t_proj, out_proj;
        secp521r1_scalar t_k;
        uint32_t k = 0;
        int ecdh_inf, out_inf;

        ARG_CHECK(recipients[i] != NULL);
        ARG_CHECK(recipients[i]->index < n_recipients);
        ARG_CHECK(outputs[recipients[i]->index] != NULL);

        if (!secp521r1_pubkey_load(ctx, &b_scan, &recipients[i]->scan_pubkey) ||
            !secp521r1_pubkey_load(ctx, &b_spend, &recipients[i]->spend_pubkey)) {
            ret = 0;
            goto cleanup;
        }

        for (j = 0; j < i; j++) {
            secp521r1_ge prev_scan;
            secp521r1_pubkey_load(ctx, &prev_scan, &recipients[j]->scan_pubkey);
            if (secp521r1_fe_equal(&b_scan.x, &prev_scan.x) &&
                secp521r1_fe_equal(&b_scan.y, &prev_scan.y)) {
                k++;
            }
        }

        secp521r1_ecmult_const(&ecdh_proj, &b_scan, &a_eff);
        ecdh_inf = secp521r1_gep_is_infinity(&ecdh_proj);
        SECP521R1_DECLASSIFY(ctx, &ecdh_inf, sizeof(ecdh_inf));
        if (ecdh_inf) {
            secp521r1_gep_clear(&ecdh_proj);
            ret = 0;
            goto cleanup;
        }
        secp521r1_ge_set_gep(&ecdh_pt, &ecdh_proj);
        secp521r1_sp_shared_secret_tweak(&t_k, &ecdh_pt, k);

        secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &t_proj, &t_k);
        secp521r1_gep_add_ge(&out_proj, &t_proj, &b_spend);
        out_inf = secp521r1_gep_is_infinity(&out_proj);
        SECP521R1_DECLASSIFY(ctx, &out_inf, sizeof(out_inf));
        if (out_inf) {
            secp521r1_scalar_clear(&t_k);
            secp521r1_ge_clear(&ecdh_pt);
            secp521r1_gep_clear(&ecdh_proj);
            secp521r1_gep_clear(&t_proj);
            secp521r1_gep_clear(&out_proj);
            ret = 0;
            goto cleanup;
        }
        secp521r1_ge_set_gep(&out_pt, &out_proj);
        secp521r1_extrakeys_ge_even_y(&out_pt);
        /* Derived x-only output pubkey is a public transaction output. */
        SECP521R1_DECLASSIFY(ctx, &out_pt, sizeof(out_pt));
        secp521r1_xonly_pubkey_save(outputs[recipients[i]->index], &out_pt);

        secp521r1_scalar_clear(&t_k);
        secp521r1_ge_clear(&ecdh_pt);
        secp521r1_gep_clear(&ecdh_proj);
        secp521r1_gep_clear(&t_proj);
        secp521r1_gep_clear(&out_proj);
    }

cleanup:
    secp521r1_scalar_clear(&a_sum);
    secp521r1_scalar_clear(&input_hash);
    secp521r1_scalar_clear(&a_eff);
    secp521r1_gep_clear(&a_pub_proj);
    secp521r1_ge_clear(&a_pub);
    return ret;
}

int secp521r1_silentpayments_recipient_create_shared_secret(const secp521r1_context *ctx, secp521r1_pubkey *shared_secret, const unsigned char *scan_seckey66, const secp521r1_pubkey *const *input_pubkeys, size_t n_input_pubkeys, const unsigned char *smallest_outpoint, size_t smallest_outpoint_len) {
    secp521r1_scalar b_scan, input_hash, b_eff;
    secp521r1_gep sum_proj, ss_proj;
    secp521r1_ge sum_pt, ss_pt;
    size_t i;
    int ret = 1;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(shared_secret != NULL);
    ARG_CHECK(scan_seckey66 != NULL);
    ARG_CHECK(input_pubkeys != NULL);
    ARG_CHECK(n_input_pubkeys > 0);
    ARG_CHECK(smallest_outpoint != NULL && smallest_outpoint_len > 0);

    {
        int scan_ok = secp521r1_scalar_set_b66_seckey(&b_scan, scan_seckey66);
        SECP521R1_DECLASSIFY(ctx, &scan_ok, sizeof(scan_ok));
        if (!scan_ok) {
            secp521r1_scalar_clear(&b_scan);
            return 0;
        }
    }

    secp521r1_gep_set_infinity(&sum_proj);
    for (i = 0; i < n_input_pubkeys; i++) {
        secp521r1_ge pt;
        ARG_CHECK(input_pubkeys[i] != NULL);
        if (!secp521r1_pubkey_load(ctx, &pt, input_pubkeys[i])) {
            ret = 0;
            goto cleanup;
        }
        secp521r1_gep_add_ge(&sum_proj, &sum_proj, &pt);
    }

    if (secp521r1_gep_is_infinity(&sum_proj)) {
        ret = 0;
        goto cleanup;
    }

    secp521r1_ge_set_gep(&sum_pt, &sum_proj);
    secp521r1_sp_input_hash(&input_hash, smallest_outpoint, smallest_outpoint_len, &sum_pt);
    /* Since b_scan != 0 and group order n is prime, input_hash * b_scan == 0 iff input_hash == 0. */
    if (secp521r1_scalar_is_zero(&input_hash)) {
        ret = 0;
        goto cleanup;
    }
    secp521r1_scalar_mul(&b_eff, &input_hash, &b_scan);

    secp521r1_ecmult_const(&ss_proj, &sum_pt, &b_eff);
    {
        int ss_inf = secp521r1_gep_is_infinity(&ss_proj);
        SECP521R1_DECLASSIFY(ctx, &ss_inf, sizeof(ss_inf));
        if (ss_inf) {
            ret = 0;
            goto cleanup;
        }
    }
    secp521r1_ge_set_gep(&ss_pt, &ss_proj);
    /* ss_inf == 0 is proven above; keep coordinates secret (tainted) in shared_secret. */
    ss_pt.infinity = 0;
    secp521r1_pubkey_save(shared_secret, &ss_pt);

cleanup:
    secp521r1_scalar_clear(&b_scan);
    secp521r1_scalar_clear(&input_hash);
    secp521r1_scalar_clear(&b_eff);
    secp521r1_gep_clear(&ss_proj);
    secp521r1_ge_clear(&ss_pt);
    return ret;
}

int secp521r1_silentpayments_recipient_create_output_pubkey(const secp521r1_context *ctx, secp521r1_xonly_pubkey *output_pubkey, const secp521r1_pubkey *shared_secret, const secp521r1_pubkey *spend_pubkey, uint32_t k) {
    secp521r1_ge ss, spend, out_pt;
    secp521r1_gep t_proj, out_proj;
    secp521r1_scalar t_k;
    int out_inf;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output_pubkey != NULL);
    ARG_CHECK(shared_secret != NULL);
    ARG_CHECK(spend_pubkey != NULL);

    if (!secp521r1_sp_secret_pubkey_load(ctx, &ss, shared_secret) ||
        !secp521r1_pubkey_load(ctx, &spend, spend_pubkey)) {
        secp521r1_ge_clear(&ss);
        return 0;
    }

    secp521r1_sp_shared_secret_tweak(&t_k, &ss, k);
    secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &t_proj, &t_k);
    secp521r1_gep_add_ge(&out_proj, &t_proj, &spend);
    secp521r1_scalar_clear(&t_k);
    secp521r1_ge_clear(&ss);
    secp521r1_gep_clear(&t_proj);

    out_inf = secp521r1_gep_is_infinity(&out_proj);
    SECP521R1_DECLASSIFY(ctx, &out_inf, sizeof(out_inf));
    if (out_inf) {
        secp521r1_gep_clear(&out_proj);
        return 0;
    }
    secp521r1_ge_set_gep(&out_pt, &out_proj);
    secp521r1_gep_clear(&out_proj);
    secp521r1_extrakeys_ge_even_y(&out_pt);
    /* Derived x-only output pubkey is a public transaction output. */
    SECP521R1_DECLASSIFY(ctx, &out_pt, sizeof(out_pt));
    secp521r1_xonly_pubkey_save(output_pubkey, &out_pt);
    return 1;
}

int secp521r1_silentpayments_recipient_create_spend_seckey(const secp521r1_context *ctx, unsigned char *output_seckey66, const secp521r1_pubkey *shared_secret, const unsigned char *spend_seckey66, const unsigned char *label_tweak66, uint32_t k) {
    secp521r1_ge ss;
    secp521r1_scalar d, t_k, lbl, zero;
    int overflow = 0;
    int ret;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output_seckey66 != NULL);
    ARG_CHECK(shared_secret != NULL);
    ARG_CHECK(spend_seckey66 != NULL);

    if (!secp521r1_sp_secret_pubkey_load(ctx, &ss, shared_secret)) {
        return 0;
    }

    secp521r1_scalar_set_int(&zero, 0);
    ret = secp521r1_scalar_set_b66_seckey(&d, spend_seckey66);

    secp521r1_sp_shared_secret_tweak(&t_k, &ss, k);
    secp521r1_scalar_add(&d, &d, &t_k);
    if (label_tweak66 != NULL) {
        secp521r1_scalar_set_b66(&lbl, label_tweak66, &overflow);
        ret &= !overflow;
        secp521r1_scalar_add(&d, &d, &lbl);
        secp521r1_scalar_clear(&lbl);
    }

    ret &= !secp521r1_scalar_is_zero(&d);
    secp521r1_scalar_cmov(&d, &zero, !ret);
    secp521r1_scalar_get_b66(output_seckey66, &d);

    secp521r1_ge_clear(&ss);
    secp521r1_scalar_clear(&d);
    secp521r1_scalar_clear(&t_k);
    return ret;
}

int secp521r1_silentpayments_recipient_scan_outputs(const secp521r1_context *ctx, size_t *found_tx_indices, uint32_t *found_k, int *found_label_idx, size_t *n_found, const secp521r1_xonly_pubkey *const *tx_outputs, size_t n_tx_outputs, const secp521r1_pubkey *shared_secret, const secp521r1_pubkey *spend_pubkey, const secp521r1_pubkey *const *label_pubkeys, size_t n_labels) {
    secp521r1_ge ss, spend;
    size_t capacity, count = 0;
    uint32_t k = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(found_tx_indices != NULL);
    ARG_CHECK(found_k != NULL);
    ARG_CHECK(found_label_idx != NULL);
    ARG_CHECK(n_found != NULL);
    ARG_CHECK(tx_outputs != NULL);
    ARG_CHECK(shared_secret != NULL);
    ARG_CHECK(spend_pubkey != NULL);
    ARG_CHECK(label_pubkeys != NULL || n_labels == 0);

    capacity = *n_found;
    *n_found = 0;

    if (!secp521r1_sp_secret_pubkey_load(ctx, &ss, shared_secret) ||
        !secp521r1_pubkey_load(ctx, &spend, spend_pubkey)) {
        secp521r1_ge_clear(&ss);
        return 0;
    }

    for (;;) {
        secp521r1_scalar t_k;
        secp521r1_gep t_proj, p_proj;
        secp521r1_ge p_k, neg_p_k;
        int matched_this_k = 0;
        int p_inf;
        size_t i;

        secp521r1_sp_shared_secret_tweak(&t_k, &ss, k);
        secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &t_proj, &t_k);
        secp521r1_scalar_clear(&t_k);
        secp521r1_gep_add_ge(&p_proj, &t_proj, &spend);
        secp521r1_gep_clear(&t_proj);
        p_inf = secp521r1_gep_is_infinity(&p_proj);
        SECP521R1_DECLASSIFY(ctx, &p_inf, sizeof(p_inf));
        if (p_inf) {
            secp521r1_gep_clear(&p_proj);
            break;
        }
        secp521r1_ge_set_gep(&p_k, &p_proj);
        secp521r1_gep_clear(&p_proj);
        /* Candidate output pubkey P_k = t_k * G + B_spend is matched against public tx_outputs. */
        SECP521R1_DECLASSIFY(ctx, &p_k, sizeof(p_k));
        secp521r1_ge_neg(&neg_p_k, &p_k);

        for (i = 0; i < n_tx_outputs; i++) {
            secp521r1_ge tx_out;
            if (tx_outputs[i] == NULL || !secp521r1_xonly_pubkey_load(ctx, &tx_out, tx_outputs[i])) {
                continue;
            }
            /* Direct unlabeled match: x(tx_out) == x(P_k). */
            if (secp521r1_fe_equal(&tx_out.x, &p_k.x)) {
                if (count < capacity) {
                    found_tx_indices[count] = i;
                    found_k[count] = k;
                    found_label_idx[count] = -1;
                    count++;
                }
                matched_this_k = 1;
                break;
            }

            /* Label match: check if tx_out - P_k or (-tx_out) - P_k equals any L_m. */
            if (n_labels > 0) {
                secp521r1_gep tx_proj, diff_even_j, diff_odd_j;
                secp521r1_ge diff_even, diff_odd, neg_tx_out;
                size_t l;

                secp521r1_gep_set_ge(&tx_proj, &tx_out);
                secp521r1_gep_add_ge(&diff_even_j, &tx_proj, &neg_p_k);
                secp521r1_ge_set_gep(&diff_even, &diff_even_j);

                secp521r1_ge_neg(&neg_tx_out, &tx_out);
                secp521r1_gep_set_ge(&tx_proj, &neg_tx_out);
                secp521r1_gep_add_ge(&diff_odd_j, &tx_proj, &neg_p_k);
                secp521r1_ge_set_gep(&diff_odd, &diff_odd_j);

                for (l = 0; l < n_labels; l++) {
                    secp521r1_ge lbl_pt;
                    if (label_pubkeys[l] == NULL || !secp521r1_pubkey_load(ctx, &lbl_pt, label_pubkeys[l])) {
                        continue;
                    }
                    if ((!diff_even.infinity && secp521r1_fe_equal(&diff_even.x, &lbl_pt.x) && secp521r1_fe_equal(&diff_even.y, &lbl_pt.y)) ||
                        (!diff_odd.infinity  && secp521r1_fe_equal(&diff_odd.x, &lbl_pt.x)  && secp521r1_fe_equal(&diff_odd.y, &lbl_pt.y))) {
                        if (count < capacity) {
                            found_tx_indices[count] = i;
                            found_k[count] = k;
                            found_label_idx[count] = (int)l;
                            count++;
                        }
                        matched_this_k = 1;
                        break;
                    }
                }
                if (matched_this_k) {
                    break;
                }
            }
        }

        if (!matched_this_k) {
            break;
        }
        k++;
    }

    secp521r1_ge_clear(&ss);
    *n_found = count;
    return 1;
}

#endif /* SECP521R1_MODULE_SILENTPAYMENTS_MAIN_H */
