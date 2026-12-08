#ifndef SECP521R1_MODULE_BIP32_MAIN_H
#define SECP521R1_MODULE_BIP32_MAIN_H

#include "../../../include/secp521r1_bip32.h"
#include "../../eckey.h"
#include "../../ecmult.h"
#include "../../hash.h"
#include "../../scalar.h"
#include "../../util.h"

/* Domain-separated wide-output derivation (128-byte tweak mod n + 64-byte chain code):
 *   tweak128[0..63]  = HMAC-SHA512(key, data || 0x01)
 *   tweak128[64..127] = HMAC-SHA512(key, data || 0x02)
 *   il               = scalar_set_b128_mod(tweak128)
 *   chain_out[0..63] = HMAC-SHA512(key, data || 0x00)
 * Returns 1 iff il != 0. */
static int secp521r1_bip32_derive_tweak_and_chain(
    secp521r1_scalar *il_out,
    unsigned char chain_out[64],
    const unsigned char *key,
    size_t key_len,
    const unsigned char *data,
    size_t data_len
) {
    static const unsigned char dom0[1] = { 0x00 };
    static const unsigned char dom1[1] = { 0x01 };
    static const unsigned char dom2[1] = { 0x02 };
    secp521r1_hmac_sha512 hmac_base, hmac;
    unsigned char tweak128[128];

    secp521r1_hmac_sha512_initialize(&hmac_base, key, key_len);
    if (data_len > 0) {
        secp521r1_hmac_sha512_write(&hmac_base, data, data_len);
    }

    hmac = hmac_base;
    secp521r1_hmac_sha512_write(&hmac, dom1, 1);
    secp521r1_hmac_sha512_finalize(&hmac, tweak128);

    hmac = hmac_base;
    secp521r1_hmac_sha512_write(&hmac, dom2, 1);
    secp521r1_hmac_sha512_finalize(&hmac, tweak128 + 64);

    hmac = hmac_base;
    secp521r1_hmac_sha512_write(&hmac, dom0, 1);
    secp521r1_hmac_sha512_finalize(&hmac, chain_out);

    secp521r1_scalar_set_b128_mod(il_out, tweak128);

    secp521r1_memclear_explicit(tweak128, sizeof(tweak128));
    secp521r1_memclear_explicit(&hmac, sizeof(hmac));
    secp521r1_memclear_explicit(&hmac_base, sizeof(hmac_base));

    return !secp521r1_scalar_is_zero(il_out);
}

static void secp521r1_bip32_fingerprint(unsigned char fp4[4], const unsigned char pk67[67]) {
    secp521r1_sha512 sha;
    unsigned char digest[64];

    secp521r1_sha512_initialize(&sha);
    secp521r1_sha512_write(&sha, pk67, 67);
    secp521r1_sha512_finalize(&sha, digest);
    memcpy(fp4, digest, 4);

    secp521r1_sha512_clear(&sha);
    secp521r1_memclear_explicit(digest, sizeof(digest));
}

int secp521r1_bip32_master(
    const secp521r1_context *ctx,
    secp521r1_bip32_xprv *out,
    const unsigned char *seed,
    size_t seed_len
) {
    static const unsigned char master_key[9] = { 'P', '5', '2', '1', ' ', 's', 'e', 'e', 'd' };
    secp521r1_scalar key;
    unsigned char chain_code[64];
    int ok;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out != NULL);
    ARG_CHECK(seed != NULL || seed_len == 0);

    ok = secp521r1_bip32_derive_tweak_and_chain(&key, chain_code, master_key, sizeof(master_key), seed, seed_len);
    SECP521R1_DECLASSIFY(ctx, &ok, sizeof(ok));
    if (!ok) {
        secp521r1_memclear_explicit(out, sizeof(*out));
        secp521r1_scalar_clear(&key);
        secp521r1_memclear_explicit(chain_code, sizeof(chain_code));
        return 0;
    }

    secp521r1_scalar_get_b66(out->key, &key);
    memcpy(out->chain_code, chain_code, 64);
    out->depth = 0;
    memset(out->parent_fp, 0, 4);
    out->child_num = 0;

    secp521r1_scalar_clear(&key);
    secp521r1_memclear_explicit(chain_code, sizeof(chain_code));
    return 1;
}

int secp521r1_bip32_neuter(
    const secp521r1_context *ctx,
    secp521r1_bip32_xpub *out,
    const secp521r1_bip32_xprv *xprv
) {
    secp521r1_scalar sk;
    secp521r1_ge pk;
    int ok;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out != NULL);
    ARG_CHECK(xprv != NULL);

    ok = secp521r1_ec_pubkey_create_helper(&ctx->ecmult_gen_ctx, &sk, &pk, xprv->key);
    SECP521R1_DECLASSIFY(ctx, &ok, sizeof(ok));
    SECP521R1_DECLASSIFY(ctx, &pk, sizeof(pk));
    if (!ok || secp521r1_ge_is_infinity(&pk)) {
        memset(out, 0, sizeof(*out));
        secp521r1_scalar_clear(&sk);
        secp521r1_ge_clear(&pk);
        return 0;
    }

    secp521r1_pubkey_save(&out->pubkey, &pk);
    memcpy(out->chain_code, xprv->chain_code, 64);
    out->depth = xprv->depth;
    memcpy(out->parent_fp, xprv->parent_fp, 4);
    out->child_num = xprv->child_num;

    secp521r1_scalar_clear(&sk);
    secp521r1_ge_clear(&pk);
    return 1;
}

int secp521r1_bip32_ckd_priv(
    const secp521r1_context *ctx,
    secp521r1_bip32_xprv *out,
    const secp521r1_bip32_xprv *parent,
    uint32_t index
) {
    secp521r1_scalar parent_sk, il, child_sk;
    secp521r1_ge parent_pk;
    unsigned char pk67[67];
    unsigned char data[71];
    unsigned char ir[64];
    unsigned char fp[4];
    size_t pk67_len = sizeof(pk67);
    uint8_t next_depth;
    int ok = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out != NULL);
    ARG_CHECK(parent != NULL);

    secp521r1_scalar_set_int(&parent_sk, 0);
    secp521r1_scalar_set_int(&il, 0);
    secp521r1_scalar_set_int(&child_sk, 0);
    secp521r1_ge_set_infinity(&parent_pk);

    if (parent->depth == 0xffU) {
        goto cleanup;
    }
    next_depth = (uint8_t)(parent->depth + 1U);

    {
        int key_ok = secp521r1_ec_pubkey_create_helper(&ctx->ecmult_gen_ctx, &parent_sk, &parent_pk, parent->key);
        SECP521R1_DECLASSIFY(ctx, &key_ok, sizeof(key_ok));
        if (!key_ok) {
            goto cleanup;
        }
        SECP521R1_DECLASSIFY(ctx, &parent_pk, sizeof(parent_pk));
    }
    if (!secp521r1_eckey_pubkey_serialize(&parent_pk, pk67, &pk67_len, 1) || pk67_len != 67) {
        goto cleanup;
    }

    if (index >= SECP521R1_BIP32_HARDENED_OFFSET) {
        data[0] = 0x00;
        secp521r1_scalar_get_b66(data + 1, &parent_sk);
    } else {
        memcpy(data, pk67, 67);
    }
    secp521r1_write_be32(data + 67, index);

    {
        int il_ok = secp521r1_bip32_derive_tweak_and_chain(&il, ir, parent->chain_code, 64, data, sizeof(data));
        SECP521R1_DECLASSIFY(ctx, &il_ok, sizeof(il_ok));
        if (!il_ok) {
            goto cleanup;
        }
    }

    secp521r1_scalar_add(&child_sk, &parent_sk, &il);
    {
        int child_zero = secp521r1_scalar_is_zero(&child_sk);
        SECP521R1_DECLASSIFY(ctx, &child_zero, sizeof(child_zero));
        if (child_zero) {
            goto cleanup;
        }
    }

    secp521r1_bip32_fingerprint(fp, pk67);

    secp521r1_scalar_get_b66(out->key, &child_sk);
    memcpy(out->chain_code, ir, 64);
    out->depth = next_depth;
    memcpy(out->parent_fp, fp, 4);
    out->child_num = index;
    ok = 1;

cleanup:
    if (!ok) {
        secp521r1_memclear_explicit(out, sizeof(*out));
    }
    secp521r1_scalar_clear(&parent_sk);
    secp521r1_scalar_clear(&il);
    secp521r1_scalar_clear(&child_sk);
    secp521r1_ge_clear(&parent_pk);
    secp521r1_memclear_explicit(pk67, sizeof(pk67));
    secp521r1_memclear_explicit(data, sizeof(data));
    secp521r1_memclear_explicit(ir, sizeof(ir));
    secp521r1_memclear_explicit(fp, sizeof(fp));
    return ok;
}

int secp521r1_bip32_ckd_pub(
    const secp521r1_context *ctx,
    secp521r1_bip32_xpub *out,
    const secp521r1_bip32_xpub *parent,
    uint32_t index
) {
    secp521r1_scalar il;
    secp521r1_ge parent_pk, child_pk;
    secp521r1_gep il_g, child_pj;
    unsigned char pk67[67];
    unsigned char data[71];
    unsigned char ir[64];
    unsigned char fp[4];
    size_t pk67_len = sizeof(pk67);
    uint8_t next_depth;
    int ok = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out != NULL);
    ARG_CHECK(parent != NULL);

    secp521r1_scalar_set_int(&il, 0);
    secp521r1_ge_set_infinity(&parent_pk);
    secp521r1_ge_set_infinity(&child_pk);
    secp521r1_gep_set_infinity(&il_g);
    secp521r1_gep_set_infinity(&child_pj);

    if (index >= SECP521R1_BIP32_HARDENED_OFFSET || parent->depth == 0xffU) {
        goto cleanup;
    }
    next_depth = (uint8_t)(parent->depth + 1U);

    if (!secp521r1_pubkey_load(ctx, &parent_pk, &parent->pubkey)) {
        goto cleanup;
    }
    if (!secp521r1_eckey_pubkey_serialize(&parent_pk, pk67, &pk67_len, 1) || pk67_len != 67) {
        goto cleanup;
    }

    memcpy(data, pk67, 67);
    secp521r1_write_be32(data + 67, index);

    if (!secp521r1_bip32_derive_tweak_and_chain(&il, ir, parent->chain_code, 64, data, sizeof(data))) {
        goto cleanup;
    }

    secp521r1_ecmult_gen(&ctx->ecmult_gen_ctx, &il_g, &il);
    secp521r1_gep_add_ge(&child_pj, &il_g, &parent_pk);
    if (secp521r1_gep_is_infinity(&child_pj)) {
        goto cleanup;
    }
    secp521r1_ge_set_gep(&child_pk, &child_pj);

    secp521r1_bip32_fingerprint(fp, pk67);

    secp521r1_pubkey_save(&out->pubkey, &child_pk);
    memcpy(out->chain_code, ir, 64);
    out->depth = next_depth;
    memcpy(out->parent_fp, fp, 4);
    out->child_num = index;
    ok = 1;

cleanup:
    if (!ok) {
        memset(out, 0, sizeof(*out));
    }
    secp521r1_scalar_clear(&il);
    secp521r1_ge_clear(&parent_pk);
    secp521r1_ge_clear(&child_pk);
    secp521r1_gep_clear(&il_g);
    secp521r1_gep_clear(&child_pj);
    secp521r1_memclear_explicit(pk67, sizeof(pk67));
    secp521r1_memclear_explicit(data, sizeof(data));
    secp521r1_memclear_explicit(ir, sizeof(ir));
    secp521r1_memclear_explicit(fp, sizeof(fp));
    return ok;
}

int secp521r1_bip32_derive_path_priv(
    const secp521r1_context *ctx,
    secp521r1_bip32_xprv *out,
    const secp521r1_bip32_xprv *root,
    const uint32_t *path,
    size_t path_len
) {
    secp521r1_bip32_xprv cur;
    size_t i;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out != NULL);
    ARG_CHECK(root != NULL);
    ARG_CHECK(path != NULL || path_len == 0);

    cur = *root;
    for (i = 0; i < path_len; i++) {
        if (!secp521r1_bip32_ckd_priv(ctx, &cur, &cur, path[i])) {
            secp521r1_memclear_explicit(&cur, sizeof(cur));
            secp521r1_memclear_explicit(out, sizeof(*out));
            return 0;
        }
    }

    *out = cur;
    secp521r1_memclear_explicit(&cur, sizeof(cur));
    return 1;
}

int secp521r1_bip32_derive_path_pub(
    const secp521r1_context *ctx,
    secp521r1_bip32_xpub *out,
    const secp521r1_bip32_xpub *root,
    const uint32_t *path,
    size_t path_len
) {
    secp521r1_bip32_xpub cur;
    size_t i;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out != NULL);
    ARG_CHECK(root != NULL);
    ARG_CHECK(path != NULL || path_len == 0);

    cur = *root;
    for (i = 0; i < path_len; i++) {
        if (!secp521r1_bip32_ckd_pub(ctx, &cur, &cur, path[i])) {
            secp521r1_memclear_explicit(&cur, sizeof(cur));
            memset(out, 0, sizeof(*out));
            return 0;
        }
    }

    *out = cur;
    secp521r1_memclear_explicit(&cur, sizeof(cur));
    return 1;
}

#endif /* SECP521R1_MODULE_BIP32_MAIN_H */
