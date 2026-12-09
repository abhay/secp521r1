#ifndef SECP521R1_MODULE_MUSIG_MAIN_H
#define SECP521R1_MODULE_MUSIG_MAIN_H

#include "../../../include/secp521r1_musig.h"
#include "../../hash.h"

static const unsigned char SECP521R1_MUSIG_KEYAGG_CACHE_MAGIC[4] = { 0xf4, 0xad, 0xbb, 0xdf };
static const unsigned char SECP521R1_MUSIG_SECNONCE_MAGIC[4]     = { 0x22, 0x0e, 0xdc, 0xf1 };
static const unsigned char SECP521R1_MUSIG_PUBNONCE_MAGIC[4]     = { 0xf5, 0x7a, 0x3d, 0xa0 };
static const unsigned char SECP521R1_MUSIG_AGGNONCE_MAGIC[4]     = { 0xa8, 0xb7, 0xe4, 0x67 };
static const unsigned char SECP521R1_MUSIG_SESSION_MAGIC[4]      = { 0x9d, 0xed, 0xe9, 0x17 };
static const unsigned char SECP521R1_MUSIG_PARTIALSIG_MAGIC[4]   = { 0xeb, 0xfb, 0x1a, 0x32 };

typedef struct {
    secp521r1_ge pk;
    unsigned char second_pk_ser[67];
    int has_second_pk;
    unsigned char pks_hash[64];
    secp521r1_scalar tweak;
    int parity_acc;
} secp521r1_musig_keyagg_cache_internal;

typedef struct {
    int fin_nonce_parity;
    unsigned char fin_nonce[66];
    secp521r1_scalar noncecoef;
    secp521r1_scalar challenge;
    secp521r1_scalar s_part;
} secp521r1_musig_session_internal;

/* KeyAgg cache layout (340 bytes):
 * [0..3]     magic (4)
 * [4..135]   pk storage (132)
 * [136..202] second_pk compressed (67)
 * [203]      flags: bit 0 = parity_acc, bit 1 = has_second_pk (1)
 * [204..267] pks_hash (64)
 * [268..333] tweak scalar (66)
 * [334..339] reserved zeros (6) */
static void secp521r1_musig_keyagg_cache_save(secp521r1_musig_keyagg_cache *cache, const secp521r1_musig_keyagg_cache_internal *ci) {
    secp521r1_ge_storage st;
    memset(cache->data, 0, sizeof(cache->data));
    memcpy(cache->data, SECP521R1_MUSIG_KEYAGG_CACHE_MAGIC, 4);
    secp521r1_ge_to_storage(&st, &ci->pk);
    memcpy(cache->data + 4, st.data, 132);
    memcpy(cache->data + 136, ci->second_pk_ser, 67);
    cache->data[203] = (unsigned char)((ci->parity_acc ? 1 : 0) | (ci->has_second_pk ? 2 : 0));
    memcpy(cache->data + 204, ci->pks_hash, 64);
    secp521r1_scalar_get_b66(cache->data + 268, &ci->tweak);
}

static int secp521r1_musig_keyagg_cache_load(const secp521r1_context *ctx, secp521r1_musig_keyagg_cache_internal *ci, const secp521r1_musig_keyagg_cache *cache) {
    secp521r1_ge_storage st;
    int overflow = 0;
    ARG_CHECK(memcmp(cache->data, SECP521R1_MUSIG_KEYAGG_CACHE_MAGIC, 4) == 0);
    memcpy(st.data, cache->data + 4, 132);
    secp521r1_ge_from_storage(&ci->pk, &st);
    memcpy(ci->second_pk_ser, cache->data + 136, 67);
    ci->parity_acc = cache->data[203] & 1;
    ci->has_second_pk = (cache->data[203] >> 1) & 1;
    memcpy(ci->pks_hash, cache->data + 204, 64);
    secp521r1_scalar_set_b66(&ci->tweak, cache->data + 268, &overflow);
    return !overflow;
}

static void secp521r1_musig_pubnonce_save(secp521r1_musig_pubnonce *nonce, const secp521r1_ge *ge) {
    secp521r1_ge_storage st0, st1;
    memcpy(nonce->data, SECP521R1_MUSIG_PUBNONCE_MAGIC, 4);
    secp521r1_ge_to_storage(&st0, &ge[0]);
    secp521r1_ge_to_storage(&st1, &ge[1]);
    memcpy(nonce->data + 4, st0.data, 132);
    memcpy(nonce->data + 136, st1.data, 132);
}

static int secp521r1_musig_pubnonce_load(const secp521r1_context *ctx, secp521r1_ge *ge, const secp521r1_musig_pubnonce *nonce) {
    secp521r1_ge_storage st0, st1;
    ARG_CHECK(memcmp(nonce->data, SECP521R1_MUSIG_PUBNONCE_MAGIC, 4) == 0);
    memcpy(st0.data, nonce->data + 4, 132);
    memcpy(st1.data, nonce->data + 136, 132);
    secp521r1_ge_from_storage(&ge[0], &st0);
    secp521r1_ge_from_storage(&ge[1], &st1);
    return 1;
}

static void secp521r1_musig_aggnonce_save(secp521r1_musig_aggnonce *nonce, const secp521r1_ge *ge) {
    int i;
    memset(nonce->data, 0, sizeof(nonce->data));
    memcpy(nonce->data, SECP521R1_MUSIG_AGGNONCE_MAGIC, 4);
    for (i = 0; i < 2; i++) {
        size_t off = 4 + (size_t)i * 133;
        if (secp521r1_ge_is_infinity(&ge[i])) {
            nonce->data[off] = 1;
        } else {
            secp521r1_ge_storage st;
            nonce->data[off] = 0;
            secp521r1_ge_to_storage(&st, &ge[i]);
            memcpy(nonce->data + off + 1, st.data, 132);
        }
    }
}

static int secp521r1_musig_aggnonce_load(const secp521r1_context *ctx, secp521r1_ge *ge, const secp521r1_musig_aggnonce *nonce) {
    int i;
    ARG_CHECK(memcmp(nonce->data, SECP521R1_MUSIG_AGGNONCE_MAGIC, 4) == 0);
    for (i = 0; i < 2; i++) {
        size_t off = 4 + (size_t)i * 133;
        if (nonce->data[off] != 0) {
            secp521r1_ge_set_infinity(&ge[i]);
        } else {
            secp521r1_ge_storage st;
            memcpy(st.data, nonce->data + off + 1, 132);
            secp521r1_ge_from_storage(&ge[i], &st);
        }
    }
    return 1;
}

static void secp521r1_musig_session_save(secp521r1_musig_session *session, const secp521r1_musig_session_internal *si) {
    memset(session->data, 0, sizeof(session->data));
    memcpy(session->data, SECP521R1_MUSIG_SESSION_MAGIC, 4);
    session->data[4] = (unsigned char)(si->fin_nonce_parity ? 1 : 0);
    memcpy(session->data + 5, si->fin_nonce, 66);
    secp521r1_scalar_get_b66(session->data + 71, &si->noncecoef);
    secp521r1_scalar_get_b66(session->data + 137, &si->challenge);
    secp521r1_scalar_get_b66(session->data + 203, &si->s_part);
}

static int secp521r1_musig_session_load(const secp521r1_context *ctx, secp521r1_musig_session_internal *si, const secp521r1_musig_session *session) {
    int ov1 = 0, ov2 = 0, ov3 = 0;
    ARG_CHECK(memcmp(session->data, SECP521R1_MUSIG_SESSION_MAGIC, 4) == 0);
    si->fin_nonce_parity = session->data[4] & 1;
    memcpy(si->fin_nonce, session->data + 5, 66);
    secp521r1_scalar_set_b66(&si->noncecoef, session->data + 71, &ov1);
    secp521r1_scalar_set_b66(&si->challenge, session->data + 137, &ov2);
    secp521r1_scalar_set_b66(&si->s_part, session->data + 203, &ov3);
    return !(ov1 || ov2 || ov3);
}

static void secp521r1_musig_partial_sig_save(secp521r1_musig_partial_sig *sig, const secp521r1_scalar *s) {
    memcpy(sig->data, SECP521R1_MUSIG_PARTIALSIG_MAGIC, 4);
    secp521r1_scalar_get_b66(sig->data + 4, s);
}

static int secp521r1_musig_partial_sig_load(const secp521r1_context *ctx, secp521r1_scalar *s, const secp521r1_musig_partial_sig *sig) {
    int overflow = 0;
    ARG_CHECK(memcmp(sig->data, SECP521R1_MUSIG_PARTIALSIG_MAGIC, 4) == 0);
    secp521r1_scalar_set_b66(s, sig->data + 4, &overflow);
    return !overflow;
}

static void secp521r1_musig_keyaggcoef_internal(secp521r1_scalar *r, const unsigned char *pks_hash64, const unsigned char *pk_ser67, const unsigned char *second_pk_ser67, int has_second_pk) {
    if (has_second_pk && memcmp(pk_ser67, second_pk_ser67, 67) == 0) {
        secp521r1_scalar_set_int(r, 1);
    } else {
        secp521r1_sha512 sha;
        unsigned char buf[64];
        secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"KeyAgg coefficient", 18);
        secp521r1_sha512_write(&sha, pks_hash64, 64);
        secp521r1_sha512_write(&sha, pk_ser67, 67);
        secp521r1_sha512_finalize(&sha, buf);
        secp521r1_scalar_set_b64(r, buf);
        secp521r1_sha512_clear(&sha);
    }
}

int secp521r1_musig_pubnonce_parse(const secp521r1_context *ctx, secp521r1_musig_pubnonce *nonce, const unsigned char *in134) {
    secp521r1_ge ge[2];
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(nonce != NULL);
    ARG_CHECK(in134 != NULL);

    if (!secp521r1_eckey_pubkey_parse(&ge[0], in134, 67) ||
        !secp521r1_eckey_pubkey_parse(&ge[1], in134 + 67, 67)) {
        return 0;
    }
    secp521r1_musig_pubnonce_save(nonce, ge);
    return 1;
}

int secp521r1_musig_pubnonce_serialize(const secp521r1_context *ctx, unsigned char *out134, const secp521r1_musig_pubnonce *nonce) {
    secp521r1_ge ge[2];
    size_t len = 67;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out134 != NULL);
    memset(out134, 0, 134);
    ARG_CHECK(nonce != NULL);

    if (!secp521r1_musig_pubnonce_load(ctx, ge, nonce)) {
        return 0;
    }
    if (!secp521r1_eckey_pubkey_serialize(&ge[0], out134, &len, 1) ||
        !secp521r1_eckey_pubkey_serialize(&ge[1], out134 + 67, &len, 1)) {
        return 0;
    }
    return 1;
}

int secp521r1_musig_aggnonce_parse(const secp521r1_context *ctx, secp521r1_musig_aggnonce *nonce, const unsigned char *in134) {
    secp521r1_ge ge[2];
    int i;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(nonce != NULL);
    ARG_CHECK(in134 != NULL);

    for (i = 0; i < 2; i++) {
        const unsigned char *p = in134 + (size_t)i * 67;
        if (secp521r1_is_zero_ct(p, 67)) {
            secp521r1_ge_set_infinity(&ge[i]);
        } else if (!secp521r1_eckey_pubkey_parse(&ge[i], p, 67)) {
            return 0;
        }
    }
    secp521r1_musig_aggnonce_save(nonce, ge);
    return 1;
}

int secp521r1_musig_aggnonce_serialize(const secp521r1_context *ctx, unsigned char *out134, const secp521r1_musig_aggnonce *nonce) {
    secp521r1_ge ge[2];
    int i;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out134 != NULL);
    memset(out134, 0, 134);
    ARG_CHECK(nonce != NULL);

    if (!secp521r1_musig_aggnonce_load(ctx, ge, nonce)) {
        return 0;
    }
    for (i = 0; i < 2; i++) {
        if (secp521r1_ge_is_infinity(&ge[i])) {
            memset(out134 + (size_t)i * 67, 0, 67);
        } else {
            size_t len = 67;
            if (!secp521r1_eckey_pubkey_serialize(&ge[i], out134 + (size_t)i * 67, &len, 1)) {
                return 0;
            }
        }
    }
    return 1;
}

int secp521r1_musig_partial_sig_parse(const secp521r1_context *ctx, secp521r1_musig_partial_sig *sig, const unsigned char *in66) {
    secp521r1_scalar s;
    int overflow = 0;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig != NULL);
    ARG_CHECK(in66 != NULL);

    secp521r1_scalar_set_b66(&s, in66, &overflow);
    if (overflow) {
        return 0;
    }
    secp521r1_musig_partial_sig_save(sig, &s);
    return 1;
}

int secp521r1_musig_partial_sig_serialize(const secp521r1_context *ctx, unsigned char *out66, const secp521r1_musig_partial_sig *sig) {
    secp521r1_scalar s;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out66 != NULL);
    ARG_CHECK(sig != NULL);

    if (!secp521r1_musig_partial_sig_load(ctx, &s, sig)) {
        return 0;
    }
    secp521r1_scalar_get_b66(out66, &s);
    return 1;
}

int secp521r1_musig_pubkey_agg(const secp521r1_context *ctx, secp521r1_xonly_pubkey *agg_pk, secp521r1_musig_keyagg_cache *keyagg_cache, const secp521r1_pubkey *const *pubkeys, size_t n_pubkeys) {
    secp521r1_musig_keyagg_cache_internal ci;
    secp521r1_sha512 sha;
    secp521r1_gep acc;
    unsigned char first_ser[67];
    size_t i;

    VERIFY_CHECK(ctx != NULL);
    if (agg_pk != NULL) {
        memset(agg_pk, 0, sizeof(*agg_pk));
    }
    ARG_CHECK(pubkeys != NULL);
    ARG_CHECK(n_pubkeys > 0);

    memset(&ci, 0, sizeof(ci));
    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"KeyAgg list", 11);

    for (i = 0; i < n_pubkeys; i++) {
        secp521r1_ge pt;
        unsigned char ser[67];
        size_t len = 67;
        ARG_CHECK(pubkeys[i] != NULL);
        if (!secp521r1_pubkey_load(ctx, &pt, pubkeys[i])) {
            return 0;
        }
        secp521r1_eckey_pubkey_serialize(&pt, ser, &len, 1);
        secp521r1_sha512_write(&sha, ser, 67);
        if (i == 0) {
            memcpy(first_ser, ser, 67);
        } else if (!ci.has_second_pk && memcmp(ser, first_ser, 67) != 0) {
            memcpy(ci.second_pk_ser, ser, 67);
            ci.has_second_pk = 1;
        }
    }
    secp521r1_sha512_finalize(&sha, ci.pks_hash);
    secp521r1_sha512_clear(&sha);

    secp521r1_gep_set_infinity(&acc);
    for (i = 0; i < n_pubkeys; i++) {
        secp521r1_ge pt;
        secp521r1_gep ptj, term;
        secp521r1_scalar coef;
        unsigned char ser[67];
        size_t len = 67;
        secp521r1_pubkey_load(ctx, &pt, pubkeys[i]);
        secp521r1_eckey_pubkey_serialize(&pt, ser, &len, 1);
        secp521r1_musig_keyaggcoef_internal(&coef, ci.pks_hash, ser, ci.second_pk_ser, ci.has_second_pk);
        secp521r1_gep_set_ge(&ptj, &pt);
        secp521r1_ecmult(&term, &ptj, &coef, NULL);
        secp521r1_gep_add(&acc, &acc, &term);
    }

    if (secp521r1_gep_is_infinity(&acc)) {
        return 0;
    }

    secp521r1_ge_set_gep(&ci.pk, &acc);
    secp521r1_scalar_set_int(&ci.tweak, 0);
    ci.parity_acc = 0;

    if (keyagg_cache != NULL) {
        secp521r1_musig_keyagg_cache_save(keyagg_cache, &ci);
    }
    if (agg_pk != NULL) {
        secp521r1_ge xpk = ci.pk;
        secp521r1_extrakeys_ge_even_y(&xpk);
        secp521r1_xonly_pubkey_save(agg_pk, &xpk);
    }
    return 1;
}

int secp521r1_musig_pubkey_get(const secp521r1_context *ctx, secp521r1_pubkey *agg_pk, const secp521r1_musig_keyagg_cache *keyagg_cache) {
    secp521r1_musig_keyagg_cache_internal ci;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(agg_pk != NULL);
    memset(agg_pk, 0, sizeof(*agg_pk));
    ARG_CHECK(keyagg_cache != NULL);

    if (!secp521r1_musig_keyagg_cache_load(ctx, &ci, keyagg_cache)) {
        return 0;
    }
    secp521r1_pubkey_save(agg_pk, &ci.pk);
    return 1;
}

static int secp521r1_musig_pubkey_tweak_add_internal(const secp521r1_context *ctx, secp521r1_pubkey *output_pubkey, secp521r1_musig_keyagg_cache *keyagg_cache, const unsigned char *tweak66, int xonly) {
    secp521r1_musig_keyagg_cache_internal ci;
    secp521r1_scalar tweak;
    int overflow = 0;

    VERIFY_CHECK(ctx != NULL);
    if (output_pubkey != NULL) {
        memset(output_pubkey, 0, sizeof(*output_pubkey));
    }
    ARG_CHECK(keyagg_cache != NULL);
    ARG_CHECK(tweak66 != NULL);

    if (!secp521r1_musig_keyagg_cache_load(ctx, &ci, keyagg_cache)) {
        return 0;
    }
    secp521r1_scalar_set_b66(&tweak, tweak66, &overflow);
    if (overflow) {
        return 0;
    }

    if (xonly && secp521r1_extrakeys_ge_even_y(&ci.pk)) {
        ci.parity_acc ^= 1;
        secp521r1_scalar_negate(&ci.tweak, &ci.tweak);
    }

    if (!secp521r1_eckey_pubkey_tweak_add(&ci.pk, &tweak)) {
        return 0;
    }
    secp521r1_scalar_add(&ci.tweak, &ci.tweak, &tweak);
    secp521r1_musig_keyagg_cache_save(keyagg_cache, &ci);
    if (output_pubkey != NULL) {
        secp521r1_pubkey_save(output_pubkey, &ci.pk);
    }
    return 1;
}

int secp521r1_musig_pubkey_ec_tweak_add(const secp521r1_context *ctx, secp521r1_pubkey *output_pubkey, secp521r1_musig_keyagg_cache *keyagg_cache, const unsigned char *tweak66) {
    return secp521r1_musig_pubkey_tweak_add_internal(ctx, output_pubkey, keyagg_cache, tweak66, 0);
}

int secp521r1_musig_pubkey_xonly_tweak_add(const secp521r1_context *ctx, secp521r1_pubkey *output_pubkey, secp521r1_musig_keyagg_cache *keyagg_cache, const unsigned char *tweak66) {
    return secp521r1_musig_pubkey_tweak_add_internal(ctx, output_pubkey, keyagg_cache, tweak66, 1);
}

/* Generate two full 521-bit uniform nonces k[0], k[1] via counter-expanded tagged SHA-512. */
static void secp521r1_musig_nonce_gen_internal(const secp521r1_context *ctx, secp521r1_musig_secnonce *secnonce, secp521r1_musig_pubnonce *pubnonce, const unsigned char *rand64, const unsigned char *seckey66, const secp521r1_ge *pk, const unsigned char *msg64, const secp521r1_musig_keyagg_cache_internal *ci, const unsigned char *extra_input64) {
    secp521r1_sha512 sha, sha0, sha1;
    unsigned char rand_masked[66];
    unsigned char pk_ser[67];
    size_t pk_len = 67;
    secp521r1_ge pk_copy = *pk;
    secp521r1_scalar k[2];
    secp521r1_ge r_aff[2];
    int i;

    if (seckey66 != NULL) {
        unsigned char aux_hash[64], aux_hi[64];
        secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"MuSig/aux", 9);
        secp521r1_sha512_write(&sha, rand64, 64);
        secp521r1_sha512_finalize(&sha, aux_hash);
        secp521r1_sha512_initialize(&sha);
        secp521r1_sha512_write(&sha, aux_hash, 64);
        secp521r1_sha512_finalize(&sha, aux_hi);

        rand_masked[0] = (unsigned char)(seckey66[0] ^ aux_hi[0]);
        rand_masked[1] = (unsigned char)(seckey66[1] ^ aux_hi[1]);
        for (i = 0; i < 64; i++) {
            rand_masked[2 + i] = (unsigned char)(seckey66[2 + i] ^ aux_hash[i]);
        }
        secp521r1_memclear_explicit(aux_hash, sizeof(aux_hash));
        secp521r1_memclear_explicit(aux_hi, sizeof(aux_hi));
    } else {
        rand_masked[0] = 0;
        rand_masked[1] = 0;
        memcpy(rand_masked + 2, rand64, 64);
    }

    secp521r1_eckey_pubkey_serialize(&pk_copy, pk_ser, &pk_len, 1);

    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"MuSig/nonce", 11);
    secp521r1_sha512_write(&sha, rand_masked, 66);
    {
        unsigned char len1 = 67;
        secp521r1_sha512_write(&sha, &len1, 1);
        secp521r1_sha512_write(&sha, pk_ser, 67);
    }
    if (ci != NULL) {
        unsigned char agg_x[66];
        unsigned char len1 = 66;
        secp521r1_fe_get_b66(agg_x, &ci->pk.x);
        secp521r1_sha512_write(&sha, &len1, 1);
        secp521r1_sha512_write(&sha, agg_x, 66);
    } else {
        unsigned char zero = 0;
        secp521r1_sha512_write(&sha, &zero, 1);
    }
    if (msg64 != NULL) {
        unsigned char one = 1;
        unsigned char len8[8];
        secp521r1_write_be64(len8, 64);
        secp521r1_sha512_write(&sha, &one, 1);
        secp521r1_sha512_write(&sha, len8, 8);
        secp521r1_sha512_write(&sha, msg64, 64);
    } else {
        unsigned char zero = 0;
        secp521r1_sha512_write(&sha, &zero, 1);
    }
    if (extra_input64 != NULL) {
        unsigned char len4[4];
        secp521r1_write_be32(len4, 64);
        secp521r1_sha512_write(&sha, len4, 4);
        secp521r1_sha512_write(&sha, extra_input64, 64);
    } else {
        unsigned char zero4[4] = { 0, 0, 0, 0 };
        secp521r1_sha512_write(&sha, zero4, 4);
    }

    for (i = 0; i < 2; i++) {
        unsigned char idx = (unsigned char)i;
        unsigned char wide[128];
        static const unsigned char c0 = 0x00, c1 = 0x01;
        secp521r1_gep rj;

        sha0 = sha;
        secp521r1_sha512_write(&sha0, &idx, 1);
        sha1 = sha0;
        secp521r1_sha512_write(&sha0, &c0, 1);
        secp521r1_sha512_finalize(&sha0, wide);
        secp521r1_sha512_write(&sha1, &c1, 1);
        secp521r1_sha512_finalize(&sha1, wide + 64);

        secp521r1_scalar_set_b128_mod(&k[i], wide);
        secp521r1_scalar_cmov(&k[i], &secp521r1_scalar_one, secp521r1_scalar_is_zero(&k[i]));
        secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &rj, &k[i]);
        secp521r1_ge_set_gep(&r_aff[i], &rj);
        secp521r1_memclear_explicit(wide, sizeof(wide));
        secp521r1_gep_clear(&rj);
    }

    /* Save secnonce: [0..3] magic, [4..69] k0, [70..135] k1, [136..267] pk storage */
    {
        secp521r1_ge_storage st;
        memcpy(secnonce->data, SECP521R1_MUSIG_SECNONCE_MAGIC, 4);
        secp521r1_scalar_get_b66(secnonce->data + 4, &k[0]);
        secp521r1_scalar_get_b66(secnonce->data + 70, &k[1]);
        secp521r1_ge_to_storage(&st, pk);
        memcpy(secnonce->data + 136, st.data, 132);
    }
    /* Public nonces R1 = k[0]*G and R2 = k[1]*G are public outputs; k[0], k[1] stay secret. */
    SECP521R1_DECLASSIFY(ctx, r_aff, sizeof(r_aff));
    secp521r1_musig_pubnonce_save(pubnonce, r_aff);

    secp521r1_scalar_clear(&k[0]);
    secp521r1_scalar_clear(&k[1]);
    secp521r1_memclear_explicit(rand_masked, sizeof(rand_masked));
    secp521r1_sha512_clear(&sha);
    secp521r1_sha512_clear(&sha0);
    secp521r1_sha512_clear(&sha1);
}

int secp521r1_musig_nonce_gen(const secp521r1_context *ctx, secp521r1_musig_secnonce *secnonce, secp521r1_musig_pubnonce *pubnonce, unsigned char *session_secrand64, const unsigned char *seckey66, const secp521r1_pubkey *pubkey, const unsigned char *msg64, const secp521r1_musig_keyagg_cache *keyagg_cache, const unsigned char *extra_input64) {
    secp521r1_ge pk;
    secp521r1_musig_keyagg_cache_internal ci;
    const secp521r1_musig_keyagg_cache_internal *ci_ptr = NULL;
    unsigned char rand64[64];

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(secnonce != NULL);
    memset(secnonce, 0, sizeof(*secnonce));
    ARG_CHECK(pubnonce != NULL);
    memset(pubnonce, 0, sizeof(*pubnonce));
    ARG_CHECK(session_secrand64 != NULL);
    ARG_CHECK(pubkey != NULL);

    /* Ensure session_secrand64 is non-zero and overwrite it to prevent accidental reuse. */
    {
        int rand_zero = secp521r1_is_zero_ct(session_secrand64, 64);
        SECP521R1_DECLASSIFY(ctx, &rand_zero, sizeof(rand_zero));
        if (rand_zero) {
            return 0;
        }
    }
    memcpy(rand64, session_secrand64, 64);
    secp521r1_memclear_explicit(session_secrand64, 64);

    if (!secp521r1_pubkey_load(ctx, &pk, pubkey)) {
        secp521r1_memclear_explicit(rand64, sizeof(rand64));
        return 0;
    }
    if (keyagg_cache != NULL) {
        if (!secp521r1_musig_keyagg_cache_load(ctx, &ci, keyagg_cache)) {
            secp521r1_memclear_explicit(rand64, sizeof(rand64));
            return 0;
        }
        ci_ptr = &ci;
    }

    secp521r1_musig_nonce_gen_internal(ctx, secnonce, pubnonce, rand64, seckey66, &pk, msg64, ci_ptr, extra_input64);
    secp521r1_memclear_explicit(rand64, sizeof(rand64));
    return 1;
}

int secp521r1_musig_nonce_agg(const secp521r1_context *ctx, secp521r1_musig_aggnonce *aggnonce, const secp521r1_musig_pubnonce *const *pubnonces, size_t n_pubnonces) {
    secp521r1_gep acc[2];
    secp521r1_ge out[2];
    size_t i;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(aggnonce != NULL);
    ARG_CHECK(pubnonces != NULL);
    ARG_CHECK(n_pubnonces > 0);

    secp521r1_gep_set_infinity(&acc[0]);
    secp521r1_gep_set_infinity(&acc[1]);

    for (i = 0; i < n_pubnonces; i++) {
        secp521r1_ge ge[2];
        ARG_CHECK(pubnonces[i] != NULL);
        if (!secp521r1_musig_pubnonce_load(ctx, ge, pubnonces[i])) {
            return 0;
        }
        secp521r1_gep_add_ge(&acc[0], &acc[0], &ge[0]);
        secp521r1_gep_add_ge(&acc[1], &acc[1], &ge[1]);
    }

    secp521r1_ge_set_gep(&out[0], &acc[0]);
    secp521r1_ge_set_gep(&out[1], &acc[1]);
    secp521r1_musig_aggnonce_save(aggnonce, out);
    return 1;
}

int secp521r1_musig_nonce_process(const secp521r1_context *ctx, secp521r1_musig_session *session, const secp521r1_musig_aggnonce *aggnonce, const unsigned char *msg64, const secp521r1_musig_keyagg_cache *keyagg_cache) {
    secp521r1_musig_keyagg_cache_internal ci;
    secp521r1_musig_session_internal si;
    secp521r1_ge aggnonce_pts[2];
    unsigned char aggnonce_ser[134];
    unsigned char aggpk_x[66];
    unsigned char noncecoef_buf[64];
    secp521r1_sha512 sha;
    secp521r1_gep r1j, r2j, fin_rj;
    secp521r1_ge fin_r;
    secp521r1_scalar e;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(session != NULL);
    ARG_CHECK(aggnonce != NULL);
    ARG_CHECK(msg64 != NULL);
    ARG_CHECK(keyagg_cache != NULL);

    if (!secp521r1_musig_keyagg_cache_load(ctx, &ci, keyagg_cache) ||
        !secp521r1_musig_aggnonce_load(ctx, aggnonce_pts, aggnonce) ||
        !secp521r1_musig_aggnonce_serialize(ctx, aggnonce_ser, aggnonce)) {
        return 0;
    }

    secp521r1_fe_get_b66(aggpk_x, &ci.pk.x);

    /* b = H_tag("MuSig/noncecoef", aggnonce_ser || aggpk_x || msg64) */
    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"MuSig/noncecoef", 15);
    secp521r1_sha512_write(&sha, aggnonce_ser, 134);
    secp521r1_sha512_write(&sha, aggpk_x, 66);
    secp521r1_sha512_write(&sha, msg64, 64);
    secp521r1_sha512_finalize(&sha, noncecoef_buf);
    secp521r1_scalar_set_b64(&si.noncecoef, noncecoef_buf);
    secp521r1_sha512_clear(&sha);

    /* R = R1 + b * R2 (if R == O, use G per BIP-327). */
    secp521r1_gep_set_ge(&r1j, &aggnonce_pts[0]);
    secp521r1_gep_set_ge(&r2j, &aggnonce_pts[1]);
    secp521r1_ecmult(&fin_rj, &r2j, &si.noncecoef, NULL);
    secp521r1_gep_add(&fin_rj, &fin_rj, &r1j);
    if (secp521r1_gep_is_infinity(&fin_rj)) {
        fin_r = secp521r1_ge_const_g;
    } else {
        secp521r1_ge_set_gep(&fin_r, &fin_rj);
    }

    secp521r1_fe_normalize(&fin_r.x);
    secp521r1_fe_normalize(&fin_r.y);
    si.fin_nonce_parity = secp521r1_fe_is_odd(&fin_r.y);
    secp521r1_fe_get_b66(si.fin_nonce, &fin_r.x);

    /* e = H_tag("BIP0340/challenge", fin_nonce_x || aggpk_x || msg64) */
    secp521r1_schnorrsig_challenge(&e, si.fin_nonce, msg64, 64, aggpk_x);
    si.challenge = e;

    /* Precompute tweak contribution: s_part = e * g * tacc (where g = -1 if agg_pk.y is odd). */
    secp521r1_scalar_mul(&si.s_part, &e, &ci.tweak);
    if (secp521r1_fe_is_odd(&ci.pk.y)) {
        secp521r1_scalar_negate(&si.s_part, &si.s_part);
    }

    secp521r1_musig_session_save(session, &si);
    return 1;
}

int secp521r1_musig_partial_sign(const secp521r1_context *ctx, secp521r1_musig_partial_sig *partial_sig, secp521r1_musig_secnonce *secnonce, const secp521r1_keypair *keypair, const secp521r1_musig_keyagg_cache *keyagg_cache, const secp521r1_musig_session *session) {
    secp521r1_musig_keyagg_cache_internal ci;
    secp521r1_musig_session_internal si;
    secp521r1_scalar sk, k[2], coef, s, bk2;
    secp521r1_ge pk, secnonce_pk;
    secp521r1_ge_storage st;
    unsigned char pk_ser[67];
    size_t pk_len = 67;
    int ov0 = 0, ov1 = 0;
    int ret = 1;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(partial_sig != NULL);
    ARG_CHECK(secnonce != NULL);
    ARG_CHECK(keypair != NULL);
    ARG_CHECK(keyagg_cache != NULL);
    ARG_CHECK(session != NULL);

    /* Validate secnonce magic and immediately zeroize secnonce to guarantee single-use. */
    {
        int magic_ok = secp521r1_memcmp_ct(secnonce->data, SECP521R1_MUSIG_SECNONCE_MAGIC, 4);
        SECP521R1_DECLASSIFY(ctx, &magic_ok, sizeof(magic_ok));
        if (!magic_ok) {
            secp521r1_memclear_explicit(secnonce, sizeof(*secnonce));
            return 0;
        }
    }
    secp521r1_scalar_set_b66(&k[0], secnonce->data + 4, &ov0);
    secp521r1_scalar_set_b66(&k[1], secnonce->data + 70, &ov1);
    memcpy(st.data, secnonce->data + 136, 132);
    secp521r1_memclear_explicit(secnonce, sizeof(*secnonce));

    {
        int nonces_ok = !(ov0 | ov1 | secp521r1_scalar_is_zero(&k[0]) | secp521r1_scalar_is_zero(&k[1]));
        SECP521R1_DECLASSIFY(ctx, &nonces_ok, sizeof(nonces_ok));
        if (!nonces_ok) {
            ret = 0;
            goto cleanup;
        }
    }

    if (!secp521r1_musig_keyagg_cache_load(ctx, &ci, keyagg_cache) ||
        !secp521r1_musig_session_load(ctx, &si, session) ||
        !secp521r1_keypair_load(ctx, &sk, &pk, keypair)) {
        ret = 0;
        goto cleanup;
    }

    /* Bytes [136..267] of secnonce store the signer's public key, not secret nonce scalars. */
    SECP521R1_DECLASSIFY(ctx, st.data, sizeof(st.data));
    secp521r1_ge_from_storage(&secnonce_pk, &st);
    if (!secp521r1_fe_equal(&pk.x, &secnonce_pk.x) || !secp521r1_fe_equal(&pk.y, &secnonce_pk.y)) {
        ret = 0;
        goto cleanup;
    }

    /* Negate d if g * gacc == -1 (where g = -1 iff agg_pk.y is odd, gacc = -1 iff parity_acc == 1). */
    secp521r1_scalar_cond_negate(&sk, secp521r1_fe_is_odd(&ci.pk.y) ^ ci.parity_acc);

    /* Negate k[0], k[1] if final nonce R has odd y. */
    secp521r1_scalar_cond_negate(&k[0], si.fin_nonce_parity);
    secp521r1_scalar_cond_negate(&k[1], si.fin_nonce_parity);

    secp521r1_eckey_pubkey_serialize(&pk, pk_ser, &pk_len, 1);
    secp521r1_musig_keyaggcoef_internal(&coef, ci.pks_hash, pk_ser, ci.second_pk_ser, ci.has_second_pk);

    /* s = k[0] + b * k[1] + e * coef * d */
    secp521r1_scalar_mul(&s, &si.challenge, &coef);
    secp521r1_scalar_mul(&s, &s, &sk);
    secp521r1_scalar_mul(&bk2, &si.noncecoef, &k[1]);
    secp521r1_scalar_add(&s, &s, &k[0]);
    secp521r1_scalar_add(&s, &s, &bk2);

    secp521r1_musig_partial_sig_save(partial_sig, &s);
    SECP521R1_DECLASSIFY(ctx, partial_sig, sizeof(*partial_sig));

cleanup:
    secp521r1_scalar_clear(&sk);
    secp521r1_scalar_clear(&k[0]);
    secp521r1_scalar_clear(&k[1]);
    secp521r1_scalar_clear(&bk2);
    secp521r1_scalar_clear(&s);
    return ret;
}

int secp521r1_musig_partial_sig_verify(const secp521r1_context *ctx, const secp521r1_musig_partial_sig *partial_sig, const secp521r1_musig_pubnonce *pubnonce, const secp521r1_pubkey *pubkey, const secp521r1_musig_keyagg_cache *keyagg_cache, const secp521r1_musig_session *session) {
    secp521r1_musig_keyagg_cache_internal ci;
    secp521r1_musig_session_internal si;
    secp521r1_scalar s, coef, e_coef, neg_s;
    secp521r1_ge pk, r[2];
    secp521r1_gep r1j, r2j, pkj, rhs, lhs, diff;
    unsigned char pk_ser[67];
    size_t pk_len = 67;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(partial_sig != NULL);
    ARG_CHECK(pubnonce != NULL);
    ARG_CHECK(pubkey != NULL);
    ARG_CHECK(keyagg_cache != NULL);
    ARG_CHECK(session != NULL);

    if (!secp521r1_musig_partial_sig_load(ctx, &s, partial_sig) ||
        !secp521r1_musig_pubnonce_load(ctx, r, pubnonce) ||
        !secp521r1_pubkey_load(ctx, &pk, pubkey) ||
        !secp521r1_musig_keyagg_cache_load(ctx, &ci, keyagg_cache) ||
        !secp521r1_musig_session_load(ctx, &si, session)) {
        return 0;
    }

    secp521r1_eckey_pubkey_serialize(&pk, pk_ser, &pk_len, 1);
    secp521r1_musig_keyaggcoef_internal(&coef, ci.pks_hash, pk_ser, ci.second_pk_ser, ci.has_second_pk);

    /* e_coef = e * a * g * gacc */
    secp521r1_scalar_mul(&e_coef, &si.challenge, &coef);
    if (secp521r1_fe_is_odd(&ci.pk.y) ^ ci.parity_acc) {
        secp521r1_scalar_negate(&e_coef, &e_coef);
    }

    /* R_eff = R1 + b * R2 (negated if fin_nonce_parity == 1) */
    secp521r1_gep_set_ge(&r1j, &r[0]);
    secp521r1_gep_set_ge(&r2j, &r[1]);
    secp521r1_ecmult(&rhs, &r2j, &si.noncecoef, NULL);
    secp521r1_gep_add(&rhs, &rhs, &r1j);
    if (si.fin_nonce_parity) {
        secp521r1_gep_neg(&rhs, &rhs);
    }

    /* Check R_eff + e_coef * P - s * G == O */
    secp521r1_scalar_negate(&neg_s, &s);
    secp521r1_gep_set_ge(&pkj, &pk);
    secp521r1_ecmult(&lhs, &pkj, &e_coef, &neg_s);
    secp521r1_gep_add(&diff, &rhs, &lhs);
    return secp521r1_gep_is_infinity(&diff);
}

int secp521r1_musig_partial_sig_agg(const secp521r1_context *ctx, unsigned char *sig132, const secp521r1_musig_session *session, const secp521r1_musig_partial_sig *const *partial_sigs, size_t n_sigs) {
    secp521r1_musig_session_internal si;
    secp521r1_scalar s;
    size_t i;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig132 != NULL);
    ARG_CHECK(session != NULL);
    ARG_CHECK(partial_sigs != NULL);
    ARG_CHECK(n_sigs > 0);

    if (!secp521r1_musig_session_load(ctx, &si, session)) {
        return 0;
    }

    s = si.s_part;
    for (i = 0; i < n_sigs; i++) {
        secp521r1_scalar term;
        ARG_CHECK(partial_sigs[i] != NULL);
        if (!secp521r1_musig_partial_sig_load(ctx, &term, partial_sigs[i])) {
            return 0;
        }
        secp521r1_scalar_add(&s, &s, &term);
    }

    memcpy(sig132, si.fin_nonce, 66);
    secp521r1_scalar_get_b66(sig132 + 66, &s);
    return 1;
}

#endif /* SECP521R1_MODULE_MUSIG_MAIN_H */
