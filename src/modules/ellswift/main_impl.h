#ifndef SECP521R1_MODULE_ELLSWIFT_MAIN_H
#define SECP521R1_MODULE_ELLSWIFT_MAIN_H

#include "../../../include/secp521r1_ellswift.h"
#include "../../hash.h"
#include "../../spec_generated.h"

static const secp521r1_fe secp521r1_swu_c1     = SECP521R1_SPEC_SWU_C1_INIT;
static const secp521r1_fe secp521r1_swu_c2     = SECP521R1_SPEC_SWU_C2_INIT;
static const secp521r1_fe secp521r1_swu_inv_c1 = SECP521R1_SPEC_SWU_INV_C1_INIT;
static const secp521r1_fe secp521r1_swu_inv_z  = SECP521R1_SPEC_SWU_INV_Z_INIT;

/* Compute g(x) = x^3 - 3x + b mod p. */
static void secp521r1_swu_g(secp521r1_fe *out, const secp521r1_fe *x) {
    secp521r1_fe x2, x3, three_x;
    secp521r1_fe_sqr(&x2, x);
    secp521r1_fe_mul(&x3, &x2, x);
    three_x = *x;
    secp521r1_fe_mul_int(&three_x, 3);
    secp521r1_fe_sub(out, &x3, &three_x);
    secp521r1_fe_add(out, &secp521r1_curve_b);
}

/* Constant-time Simplified SWU map (RFC 9380 Section 6.6.2) for P-521 with Z = -4. */
static void secp521r1_swu_map(secp521r1_ge *out, const secp521r1_fe *u) {
    secp521r1_fe u2, tv1, tv2, inv_tv2, one_plus, x1, gx1, x2, gx2, y1, y2, x, y, neg_y;
    int tv2_zero, gx1_sq, flip_y;

    /* tv1 = Z * u^2 = -4 * u^2 */
    secp521r1_fe_sqr(&u2, u);
    secp521r1_fe_mul_int(&u2, 4);
    secp521r1_fe_negate(&tv1, &u2);

    /* tv2 = tv1^2 + tv1 */
    secp521r1_fe_sqr(&tv2, &tv1);
    secp521r1_fe_add(&tv2, &tv1);
    tv2_zero = secp521r1_fe_is_zero(&tv2);

    /* x1 = c1 * (1 + 1/tv2), or c2 when tv2 == 0 */
    secp521r1_fe_inv(&inv_tv2, &tv2);
    one_plus = inv_tv2;
    secp521r1_fe_add(&one_plus, &secp521r1_fe_one);
    secp521r1_fe_mul(&x1, &secp521r1_swu_c1, &one_plus);
    secp521r1_fe_cmov(&x1, &secp521r1_swu_c2, tv2_zero);

    secp521r1_swu_g(&gx1, &x1);
    secp521r1_fe_mul(&x2, &tv1, &x1);
    secp521r1_swu_g(&gx2, &x2);

    gx1_sq = secp521r1_fe_sqrt(&y1, &gx1);
    secp521r1_fe_sqrt(&y2, &gx2);

    x = x2;
    y = y2;
    secp521r1_fe_cmov(&x, &x1, gx1_sq);
    secp521r1_fe_cmov(&y, &y1, gx1_sq);

    flip_y = (secp521r1_fe_is_odd(u) != secp521r1_fe_is_odd(&y));
    secp521r1_fe_negate(&neg_y, &y);
    secp521r1_fe_cmov(&y, &neg_y, flip_y);

    secp521r1_fe_normalize(&x);
    secp521r1_fe_normalize(&y);
    secp521r1_ge_set_xy(out, &x, &y);
}

static void secp521r1_swu_append_unique(secp521r1_fe sols[4], int *count, const secp521r1_fe *cand, const secp521r1_ge *target) {
    secp521r1_ge mapped;
    int i;
    if (*count >= 4) {
        return;
    }
    secp521r1_swu_map(&mapped, cand);
    if (!secp521r1_fe_equal(&mapped.x, &target->x) || !secp521r1_fe_equal(&mapped.y, &target->y)) {
        return;
    }
    for (i = 0; i < *count; i++) {
        if (secp521r1_fe_equal(&sols[i], cand)) {
            return;
        }
    }
    sols[*count] = *cand;
    secp521r1_fe_normalize(&sols[*count]);
    (*count)++;
}

/* Invert Simplified SWU on point target: populates sols[0..*count-1] with all u in F_p
 * such that swu_map(u) == target (at most 4 preimages). */
static int secp521r1_swu_invert(secp521r1_fe sols[4], const secp521r1_ge *target) {
    secp521r1_fe zero, neg_one, x_over_c1, t, d, disc, s, v, u2, u, neg_u, A, four_A, A2;
    int count = 0;

    if (secp521r1_ge_is_infinity(target)) {
        return 0;
    }

    secp521r1_fe_set_int(&zero, 0);
    secp521r1_fe_negate(&neg_one, &secp521r1_fe_one);

    /* Special case u = 0 */
    if (secp521r1_fe_equal(&target->x, &secp521r1_swu_c2)) {
        secp521r1_swu_append_unique(sols, &count, &zero, target);
    }

    secp521r1_fe_mul(&x_over_c1, &target->x, &secp521r1_swu_inv_c1);

    /* Case 1: target->x == x1 => v^2 + v - 1/(x/c1 - 1) = 0, where v = Z * u^2 */
    secp521r1_fe_sub(&t, &x_over_c1, &secp521r1_fe_one);
    if (!secp521r1_fe_is_zero(&t)) {
        secp521r1_fe_inv(&d, &t);
        disc = d;
        secp521r1_fe_mul_int(&disc, 4);
        secp521r1_fe_add(&disc, &secp521r1_fe_one);
        if (secp521r1_fe_sqrt(&s, &disc)) {
            int sign;
            for (sign = 0; sign < 2; sign++) {
                if (sign == 0) {
                    secp521r1_fe_sub(&v, &s, &secp521r1_fe_one);
                } else {
                    secp521r1_fe_negate(&v, &s);
                    secp521r1_fe_sub(&v, &v, &secp521r1_fe_one);
                }
                secp521r1_fe_half(&v);
                if (!secp521r1_fe_is_zero(&v) && !secp521r1_fe_equal(&v, &neg_one)) {
                    secp521r1_fe_mul(&u2, &v, &secp521r1_swu_inv_z);
                    if (secp521r1_fe_sqrt(&u, &u2)) {
                        secp521r1_swu_append_unique(sols, &count, &u, target);
                        secp521r1_fe_negate(&neg_u, &u);
                        secp521r1_swu_append_unique(sols, &count, &neg_u, target);
                    }
                }
            }
        }
    }

    /* Case 2: target->x == x2 = v * x1 => v^2 + A*v + A = 0, where A = 1 - x/c1 */
    secp521r1_fe_sub(&A, &secp521r1_fe_one, &x_over_c1);
    secp521r1_fe_sqr(&A2, &A);
    four_A = A;
    secp521r1_fe_mul_int(&four_A, 4);
    secp521r1_fe_sub(&disc, &A2, &four_A);
    if (secp521r1_fe_sqrt(&s, &disc)) {
        int sign;
        for (sign = 0; sign < 2; sign++) {
            secp521r1_fe neg_A;
            secp521r1_fe_negate(&neg_A, &A);
            if (sign == 0) {
                v = neg_A;
                secp521r1_fe_add(&v, &s);
            } else {
                secp521r1_fe_sub(&v, &neg_A, &s);
            }
            secp521r1_fe_half(&v);
            if (!secp521r1_fe_is_zero(&v) && !secp521r1_fe_equal(&v, &neg_one)) {
                secp521r1_fe_mul(&u2, &v, &secp521r1_swu_inv_z);
                if (secp521r1_fe_sqrt(&u, &u2)) {
                    secp521r1_swu_append_unique(sols, &count, &u, target);
                    secp521r1_fe_negate(&neg_u, &u);
                    secp521r1_swu_append_unique(sols, &count, &neg_u, target);
                }
            }
        }
    }

    return count;
}

/* Encode field element x into 66 bytes with uniformly randomized top 7 bits h in 0..127
 * such that fe_set_b66_mod(out66) == x mod p, making all 528 bits uniform. */
static void secp521r1_ellswift_fe_to_uniform_b66(unsigned char out66[66], const secp521r1_fe *x, unsigned char hi7) {
    secp521r1_fe h_fe, v;
    unsigned char h = (unsigned char)(hi7 & 0x7fU);
    secp521r1_fe_set_int(&h_fe, (int)h);
    secp521r1_fe_sub(&v, x, &h_fe);
    secp521r1_fe_normalize(&v);
    secp521r1_fe_get_b66(out66, &v);
    out66[0] = (unsigned char)((out66[0] & 0x01U) | (h << 1));
}

int secp521r1_ellswift_decode(const secp521r1_context *ctx, secp521r1_pubkey *pubkey, const unsigned char *ell132) {
    secp521r1_fe u, t;
    secp521r1_ge pu, pt, sum;
    secp521r1_gep puj, sumj;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    ARG_CHECK(ell132 != NULL);

    secp521r1_fe_set_b66_mod(&u, ell132);
    secp521r1_fe_set_b66_mod(&t, ell132 + 66);

    secp521r1_swu_map(&pu, &u);
    secp521r1_swu_map(&pt, &t);

    secp521r1_gep_set_ge(&puj, &pu);
    secp521r1_gep_add_ge(&sumj, &puj, &pt);
    if (secp521r1_gep_is_infinity(&sumj)) {
        memset(pubkey, 0, sizeof(*pubkey));
        return 0;
    }

    secp521r1_ge_set_gep(&sum, &sumj);
    secp521r1_pubkey_save(pubkey, &sum);
    return 1;
}

static int secp521r1_ellswift_encode_ge(unsigned char ell132[132], const secp521r1_ge *target, const unsigned char seed_material[130], size_t seed_len) {
    secp521r1_rfc6979_hmac_sha512 rng;
    secp521r1_gep target_proj;
    unsigned char buf[128];

    secp521r1_gep_set_ge(&target_proj, target);
    secp521r1_rfc6979_hmac_sha512_initialize(&rng, seed_material, seed_len);

    for (;;) {
        secp521r1_fe u, sols[4];
        secp521r1_ge pu, neg_pu, q;
        secp521r1_gep qj;
        int n_sols, slot;

        secp521r1_rfc6979_hmac_sha512_generate(&rng, buf, sizeof(buf));
        /* PRF output buf samples a public encoding (u, t) independent of seckey (matching libsecp256k1). */
        SECP521R1_VALGRIND_DECLASSIFY(buf, sizeof(buf));
        secp521r1_fe_set_b66_mod(&u, buf);
        slot = (int)(buf[66] & 3U);

        secp521r1_swu_map(&pu, &u);
        secp521r1_ge_neg(&neg_pu, &pu);
        secp521r1_gep_add_ge(&qj, &target_proj, &neg_pu);
        if (secp521r1_gep_is_infinity(&qj)) {
            continue;
        }
        secp521r1_ge_set_gep(&q, &qj);

        /* Uniform 4-slot rejection sampling ensures exact uniform distribution over the fiber. */
        n_sols = secp521r1_swu_invert(sols, &q);
        if (slot < n_sols) {
            secp521r1_ellswift_fe_to_uniform_b66(ell132, &u, buf[67]);
            secp521r1_ellswift_fe_to_uniform_b66(ell132 + 66, &sols[slot], buf[68]);
            break;
        }
    }

    secp521r1_rfc6979_hmac_sha512_finalize(&rng);
    secp521r1_memclear_explicit(buf, sizeof(buf));
    return 1;
}

int secp521r1_ellswift_encode(const secp521r1_context *ctx, unsigned char *ell132, const secp521r1_pubkey *pubkey, const unsigned char *rnd64) {
    secp521r1_ge pt;
    unsigned char seed[130];
    unsigned char ser[67];
    size_t len = 67;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(ell132 != NULL);
    ARG_CHECK(pubkey != NULL);
    ARG_CHECK(rnd64 != NULL);

    if (!secp521r1_pubkey_load(ctx, &pt, pubkey)) {
        return 0;
    }
    secp521r1_eckey_pubkey_serialize(&pt, ser, &len, 1);
    memcpy(seed, rnd64, 64);
    memcpy(seed + 64, ser, 66);

    secp521r1_ellswift_encode_ge(ell132, &pt, seed, sizeof(seed));
    secp521r1_memclear_explicit(seed, sizeof(seed));
    return 1;
}

int secp521r1_ellswift_create(const secp521r1_context *ctx, unsigned char *ell132, const unsigned char *seckey66, const unsigned char *auxrnd64) {
    secp521r1_scalar sk;
    secp521r1_ge pk;
    unsigned char seed[130];

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(ell132 != NULL);
    memset(ell132, 0, 132);
    ARG_CHECK(seckey66 != NULL);

    {
        int ret = secp521r1_ec_pubkey_create_helper(&ctx->ecmult_gen_ctx, &sk, &pk, seckey66);
        SECP521R1_DECLASSIFY(ctx, &ret, sizeof(ret));
        if (!ret) {
            return 0;
        }
        /* pk is the public key being encoded into the public ElligatorSwift output. */
        SECP521R1_DECLASSIFY(ctx, &pk, sizeof(pk));
    }

    memcpy(seed, seckey66, 66);
    if (auxrnd64 != NULL) {
        memcpy(seed + 66, auxrnd64, 64);
    } else {
        memset(seed + 66, 0, 64);
    }

    secp521r1_ellswift_encode_ge(ell132, &pk, seed, sizeof(seed));
    secp521r1_scalar_clear(&sk);
    secp521r1_memclear_explicit(seed, sizeof(seed));
    return 1;
}

static int ellswift_xdh_hash_function_bip324(unsigned char *output, const unsigned char *x66, const unsigned char *ell_a132, const unsigned char *ell_b132, void *data) {
    secp521r1_sha512 sha;
    (void)data;
    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"bip324_ellswift_xonly_ecdh", 26);
    secp521r1_sha512_write(&sha, ell_a132, 132);
    secp521r1_sha512_write(&sha, ell_b132, 132);
    secp521r1_sha512_write(&sha, x66, 66);
    secp521r1_sha512_finalize(&sha, output);
    secp521r1_sha512_clear(&sha);
    return 1;
}

const secp521r1_ellswift_xdh_hash_function secp521r1_ellswift_xdh_hash_function_bip324 = ellswift_xdh_hash_function_bip324;

int secp521r1_ellswift_xdh(const secp521r1_context *ctx, unsigned char *output, const unsigned char *ell_a132, const unsigned char *ell_b132, const unsigned char *seckey66, int party, secp521r1_ellswift_xdh_hash_function hashfp, void *data) {
    int ret = 0;
    int overflow = 0;
    secp521r1_scalar s;
    secp521r1_pubkey their_pk;
    secp521r1_ge pt, res_aff;
    secp521r1_gep res;
    unsigned char x66[66];
    const unsigned char *their_ell;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output != NULL);
    ARG_CHECK(ell_a132 != NULL);
    ARG_CHECK(ell_b132 != NULL);
    ARG_CHECK(seckey66 != NULL);
    ARG_CHECK(party == 0 || party == 1);

    if (hashfp == NULL) {
        hashfp = secp521r1_ellswift_xdh_hash_function_bip324;
    }

    their_ell = (party == 0) ? ell_b132 : ell_a132;
    if (!secp521r1_ellswift_decode(ctx, &their_pk, their_ell)) {
        return 0;
    }
    if (!secp521r1_pubkey_load(ctx, &pt, &their_pk)) {
        return 0;
    }

    secp521r1_scalar_set_b66(&s, seckey66, &overflow);
    overflow |= secp521r1_scalar_is_zero(&s);
    secp521r1_scalar_cmov(&s, &secp521r1_scalar_one, overflow);

    secp521r1_ecmult_const(&res, &pt, &s);
    secp521r1_ge_set_gep(&res_aff, &res);
    secp521r1_fe_get_b66(x66, &res_aff.x);

    ret = hashfp(output, x66, ell_a132, ell_b132, data);

    secp521r1_memclear_explicit(x66, sizeof(x66));
    secp521r1_scalar_clear(&s);
    secp521r1_gep_clear(&res);
    secp521r1_ge_clear(&res_aff);
    return (ret & (!overflow));
}

#endif /* SECP521R1_MODULE_ELLSWIFT_MAIN_H */
