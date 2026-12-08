#ifndef SECP521R1_MODULE_SCHNORRSIG_MAIN_H
#define SECP521R1_MODULE_SCHNORRSIG_MAIN_H

#include "../../../include/secp521r1_schnorrsig.h"
#include "../../hash.h"

/* BIP-340-analog nonce generation for P-521 / SHA-512:
 * Generates 128 bytes (1024 bits) via counter-mode tagged SHA-512 and reduces mod n
 * so the 521-bit nonce k has < 2^-503 statistical bias (zero top-bit leakage). */
static int nonce_function_bip340(unsigned char *nonce66, const unsigned char *msg, size_t msglen, const unsigned char *key66, const unsigned char *xonly_pk66, const unsigned char *algo, size_t algolen, void *data) {
    secp521r1_sha512 sha, sha0, sha1;
    unsigned char masked_key[66];
    unsigned char wide[128];
    secp521r1_scalar k;
    static const unsigned char zero = 0x00;
    static const unsigned char one = 0x01;
    int i;

    if (algo == NULL) {
        return 0;
    }

    memcpy(masked_key, key66, 66);
    if (data != NULL) {
        unsigned char aux_hash[64];
        unsigned char aux_hi[64];
        secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"BIP0340/aux", 11);
        secp521r1_sha512_write(&sha, (const unsigned char *)data, 64);
        secp521r1_sha512_finalize(&sha, aux_hash);

        secp521r1_sha512_initialize(&sha);
        secp521r1_sha512_write(&sha, aux_hash, 64);
        secp521r1_sha512_finalize(&sha, aux_hi);

        masked_key[0] ^= aux_hi[0];
        masked_key[1] ^= aux_hi[1];
        for (i = 0; i < 64; i++) {
            masked_key[2 + i] ^= aux_hash[i];
        }
        secp521r1_memclear_explicit(aux_hash, sizeof(aux_hash));
        secp521r1_memclear_explicit(aux_hi, sizeof(aux_hi));
    }

    secp521r1_sha512_initialize_tagged(&sha, algo, algolen);
    secp521r1_sha512_write(&sha, masked_key, 66);
    secp521r1_sha512_write(&sha, xonly_pk66, 66);
    if (algolen != 13 || memcmp(algo, "BIP0340/nonce", 13) != 0 || msglen != 64) {
        unsigned char lenbuf[8];
        secp521r1_write_be64(lenbuf, (uint64_t)msglen);
        secp521r1_sha512_write(&sha, lenbuf, 8);
    }
    if (msglen > 0) {
        secp521r1_sha512_write(&sha, msg, msglen);
    }

    /* Expand to 128 bytes via domain-separated counters 0x00 and 0x01. */
    sha0 = sha;
    sha1 = sha;
    secp521r1_sha512_write(&sha0, &zero, 1);
    secp521r1_sha512_finalize(&sha0, wide);
    secp521r1_sha512_write(&sha1, &one, 1);
    secp521r1_sha512_finalize(&sha1, wide + 64);

    secp521r1_scalar_set_b128_mod(&k, wide);
    secp521r1_scalar_get_b66(nonce66, &k);

    secp521r1_scalar_clear(&k);
    secp521r1_memclear_explicit(masked_key, sizeof(masked_key));
    secp521r1_memclear_explicit(wide, sizeof(wide));
    secp521r1_sha512_clear(&sha);
    secp521r1_sha512_clear(&sha0);
    secp521r1_sha512_clear(&sha1);
    return 1;
}

const secp521r1_nonce_function_hardened secp521r1_nonce_function_bip340 = nonce_function_bip340;

static void secp521r1_schnorrsig_challenge(secp521r1_scalar *e, const unsigned char *r66, const unsigned char *msg, size_t msglen, const unsigned char *pubkey66) {
    unsigned char buf[64];
    secp521r1_sha512 sha;

    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"BIP0340/challenge", 17);
    secp521r1_sha512_write(&sha, r66, 66);
    secp521r1_sha512_write(&sha, pubkey66, 66);
    if (msglen > 0) {
        secp521r1_sha512_write(&sha, msg, msglen);
    }
    secp521r1_sha512_finalize(&sha, buf);
    secp521r1_scalar_set_b64(e, buf);
    secp521r1_sha512_clear(&sha);
}

static int secp521r1_schnorrsig_sign_internal(const secp521r1_context *ctx, unsigned char *sig132, const unsigned char *msg, size_t msglen, const secp521r1_keypair *keypair, secp521r1_nonce_function_hardened noncefp, void *ndata) {
    secp521r1_scalar sk, e, k;
    secp521r1_gep rj;
    secp521r1_ge pk, r;
    unsigned char buf[66];
    unsigned char pk_buf[66];
    unsigned char seckey[66];
    int ret = 1;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig132 != NULL);
    ARG_CHECK(msg != NULL || msglen == 0);
    ARG_CHECK(keypair != NULL);

    if (noncefp == NULL) {
        noncefp = secp521r1_nonce_function_bip340;
    }

    ret &= secp521r1_keypair_load(ctx, &sk, &pk, keypair);
    if (!ret) {
        return 0;
    }

    secp521r1_scalar_cond_negate(&sk, secp521r1_extrakeys_ge_even_y(&pk));
    secp521r1_scalar_get_b66(seckey, &sk);
    secp521r1_fe_get_b66(pk_buf, &pk.x);

    ret &= !!noncefp(buf, msg, msglen, seckey, pk_buf, (const unsigned char *)"BIP0340/nonce", 13, ndata);
    secp521r1_scalar_set_b66(&k, buf, NULL);
    ret &= !secp521r1_scalar_is_zero(&k);
    secp521r1_scalar_cmov(&k, &secp521r1_scalar_one, !ret);

    secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &rj, &k);
    secp521r1_ge_set_gep(&r, &rj);

    secp521r1_fe_normalize(&r.x);
    secp521r1_fe_normalize(&r.y);
    secp521r1_scalar_cond_negate(&k, secp521r1_fe_is_odd(&r.y));
    secp521r1_fe_get_b66(sig132, &r.x);

    secp521r1_schnorrsig_challenge(&e, sig132, msg, msglen, pk_buf);
    secp521r1_scalar_mul(&e, &e, &sk);
    secp521r1_scalar_add(&e, &e, &k);
    secp521r1_scalar_get_b66(sig132 + 66, &e);

    /* Fault-attack countermeasure: verify the produced public signature before returning. */
    SECP521R1_DECLASSIFY(ctx, &ret, sizeof(ret));
    SECP521R1_DECLASSIFY(ctx, sig132, 132);
    {
        secp521r1_xonly_pubkey xpk;
        secp521r1_xonly_pubkey_save(&xpk, &pk);
        ret &= secp521r1_schnorrsig_verify(ctx, sig132, msg, msglen, &xpk);
    }

    secp521r1_memclear_explicit(buf, sizeof(buf));
    secp521r1_memclear_explicit(seckey, sizeof(seckey));
    secp521r1_scalar_clear(&sk);
    secp521r1_scalar_clear(&k);
    secp521r1_scalar_clear(&e);
    secp521r1_gep_clear(&rj);
    secp521r1_ge_clear(&r);

    if (!ret) {
        memset(sig132, 0, 132);
    }
    return ret;
}

int secp521r1_schnorrsig_sign64(const secp521r1_context *ctx, unsigned char *sig132, const unsigned char *msg64, const secp521r1_keypair *keypair, const unsigned char *aux_rand64) {
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(msg64 != NULL);
    return secp521r1_schnorrsig_sign_internal(ctx, sig132, msg64, 64, keypair, secp521r1_nonce_function_bip340, (void *)(uintptr_t)aux_rand64);
}

int secp521r1_schnorrsig_sign_custom(const secp521r1_context *ctx, unsigned char *sig132, const unsigned char *msg, size_t msglen, const secp521r1_keypair *keypair, secp521r1_schnorrsig_extraparams *extraparams) {
    secp521r1_nonce_function_hardened noncefp = NULL;
    void *ndata = NULL;
    VERIFY_CHECK(ctx != NULL);

    if (extraparams != NULL) {
        const unsigned char magic[4] = SECP521R1_SCHNORRSIG_EXTRAPARAMS_MAGIC;
        ARG_CHECK(memcmp(extraparams->magic, magic, 4) == 0);
        noncefp = extraparams->noncefp;
        ndata = extraparams->ndata;
    }
    return secp521r1_schnorrsig_sign_internal(ctx, sig132, msg, msglen, keypair, noncefp, ndata);
}

int secp521r1_schnorrsig_verify(const secp521r1_context *ctx, const unsigned char *sig132, const unsigned char *msg, size_t msglen, const secp521r1_xonly_pubkey *pubkey) {
    secp521r1_scalar s, e;
    secp521r1_gej rj, pkj;
    secp521r1_ge pk, r;
    secp521r1_fe rx;
    unsigned char buf[66];
    int overflow = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig132 != NULL);
    ARG_CHECK(msg != NULL || msglen == 0);
    ARG_CHECK(pubkey != NULL);

    if (!secp521r1_fe_set_b66_limit(&rx, sig132)) {
        return 0;
    }
    secp521r1_scalar_set_b66(&s, sig132 + 66, &overflow);
    if (overflow) {
        return 0;
    }
    if (!secp521r1_xonly_pubkey_load(ctx, &pk, pubkey)) {
        return 0;
    }

    secp521r1_fe_get_b66(buf, &pk.x);
    secp521r1_schnorrsig_challenge(&e, sig132, msg, msglen, buf);

    /* R = s * G - e * P */
    secp521r1_scalar_negate(&e, &e);
    secp521r1_gej_set_ge(&pkj, &pk);
    secp521r1_ecmult_gej_var(&rj, &pkj, &e, &s);

    if (secp521r1_gej_is_infinity(&rj)) {
        return 0;
    }
    /* Fast rejection of invalid signatures without a field inversion. */
    if (!secp521r1_gej_eq_x_var(&rx, &rj)) {
        return 0;
    }
    secp521r1_ge_set_gej_var(&r, &rj);
    return !secp521r1_fe_is_odd(&r.y);
}

#endif /* SECP521R1_MODULE_SCHNORRSIG_MAIN_H */
