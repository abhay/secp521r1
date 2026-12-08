#ifndef SECP521R1_MODULE_EXTRAKEYS_MAIN_H
#define SECP521R1_MODULE_EXTRAKEYS_MAIN_H

#include "../../../include/secp521r1_extrakeys.h"

static SECP521R1_INLINE int secp521r1_xonly_pubkey_load(const secp521r1_context *ctx, secp521r1_ge *ge, const secp521r1_xonly_pubkey *pubkey) {
    return secp521r1_pubkey_load(ctx, ge, (const secp521r1_pubkey *)pubkey);
}

static SECP521R1_INLINE void secp521r1_xonly_pubkey_save(secp521r1_xonly_pubkey *pubkey, secp521r1_ge *ge) {
    secp521r1_pubkey_save((secp521r1_pubkey *)pubkey, ge);
}

static int secp521r1_extrakeys_ge_even_y(secp521r1_ge *r) {
    secp521r1_ge neg;
    int y_parity;
    VERIFY_CHECK(!secp521r1_ge_is_infinity(r));
    y_parity = secp521r1_fe_is_odd(&r->y);
    secp521r1_ge_neg(&neg, r);
    secp521r1_ge_cmov(r, &neg, y_parity);
    return y_parity;
}

int secp521r1_xonly_pubkey_parse(const secp521r1_context *ctx, secp521r1_xonly_pubkey *pubkey, const unsigned char *input66) {
    secp521r1_ge pk;
    secp521r1_fe x;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    memset(pubkey, 0, sizeof(*pubkey));
    ARG_CHECK(input66 != NULL);

    if (!secp521r1_fe_set_b66_limit(&x, input66)) {
        return 0;
    }
    if (!secp521r1_ge_set_xo_var(&pk, &x, 0)) {
        return 0;
    }
    secp521r1_xonly_pubkey_save(pubkey, &pk);
    return 1;
}

int secp521r1_xonly_pubkey_serialize(const secp521r1_context *ctx, unsigned char *output66, const secp521r1_xonly_pubkey *pubkey) {
    secp521r1_ge pk;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output66 != NULL);
    memset(output66, 0, 66);
    ARG_CHECK(pubkey != NULL);

    if (!secp521r1_xonly_pubkey_load(ctx, &pk, pubkey)) {
        return 0;
    }
    secp521r1_fe_get_b66(output66, &pk.x);
    return 1;
}

int secp521r1_xonly_pubkey_cmp(const secp521r1_context *ctx, const secp521r1_xonly_pubkey *pk0, const secp521r1_xonly_pubkey *pk1) {
    unsigned char out[2][66];
    const secp521r1_xonly_pubkey *pk[2];
    int i;

    VERIFY_CHECK(ctx != NULL);
    pk[0] = pk0;
    pk[1] = pk1;
    for (i = 0; i < 2; i++) {
        if (!secp521r1_xonly_pubkey_serialize(ctx, out[i], pk[i])) {
            memset(out[i], 0, 66);
        }
    }
    return memcmp(out[0], out[1], 66);
}

int secp521r1_xonly_pubkey_from_pubkey(const secp521r1_context *ctx, secp521r1_xonly_pubkey *xonly_pubkey, int *pk_parity, const secp521r1_pubkey *pubkey) {
    secp521r1_ge pk;
    int tmp;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(xonly_pubkey != NULL);
    ARG_CHECK(pubkey != NULL);

    if (!secp521r1_pubkey_load(ctx, &pk, pubkey)) {
        return 0;
    }
    tmp = secp521r1_extrakeys_ge_even_y(&pk);
    if (pk_parity != NULL) {
        *pk_parity = tmp;
    }
    secp521r1_xonly_pubkey_save(xonly_pubkey, &pk);
    return 1;
}

int secp521r1_xonly_pubkey_tweak_add(const secp521r1_context *ctx, secp521r1_pubkey *output_pubkey, const secp521r1_xonly_pubkey *internal_pubkey, const unsigned char *tweak66) {
    secp521r1_ge pk;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output_pubkey != NULL);
    memset(output_pubkey, 0, sizeof(*output_pubkey));
    ARG_CHECK(internal_pubkey != NULL);
    ARG_CHECK(tweak66 != NULL);

    if (!secp521r1_xonly_pubkey_load(ctx, &pk, internal_pubkey) ||
        !secp521r1_ec_pubkey_tweak_add_helper(&pk, tweak66)) {
        return 0;
    }
    secp521r1_pubkey_save(output_pubkey, &pk);
    return 1;
}

int secp521r1_xonly_pubkey_tweak_add_check(const secp521r1_context *ctx, const unsigned char *tweaked_pubkey66, int tweaked_pk_parity, const secp521r1_xonly_pubkey *internal_pubkey, const unsigned char *tweak66) {
    secp521r1_ge pk;
    unsigned char pk_expected66[66];

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(internal_pubkey != NULL);
    ARG_CHECK(tweaked_pubkey66 != NULL);
    ARG_CHECK(tweak66 != NULL);

    if (tweaked_pk_parity != 0 && tweaked_pk_parity != 1) {
        return 0;
    }
    if (!secp521r1_xonly_pubkey_load(ctx, &pk, internal_pubkey)) {
        return 0;
    }
    if (!secp521r1_ec_pubkey_tweak_add_helper(&pk, tweak66)) {
        return 0;
    }
    secp521r1_fe_normalize(&pk.x);
    secp521r1_fe_normalize(&pk.y);
    secp521r1_fe_get_b66(pk_expected66, &pk.x);

    return (secp521r1_memcmp_ct(pk_expected66, tweaked_pubkey66, 66) == 1) &&
           (secp521r1_fe_is_odd(&pk.y) == tweaked_pk_parity);
}

static void secp521r1_keypair_save(secp521r1_keypair *keypair, const secp521r1_scalar *sk, secp521r1_ge *pk) {
    secp521r1_scalar_get_b66(keypair->data, sk);
    secp521r1_pubkey_save((secp521r1_pubkey *)(keypair->data + 66), pk);
}

static int secp521r1_keypair_load(const secp521r1_context *ctx, secp521r1_scalar *sk, secp521r1_ge *pk, const secp521r1_keypair *keypair) {
    int ret;
    const secp521r1_pubkey *pub = (const secp521r1_pubkey *)(keypair->data + 66);

    ret = secp521r1_pubkey_load(ctx, pk, pub);
    if (sk != NULL) {
        ret &= secp521r1_scalar_set_b66_seckey(sk, keypair->data);
    }
    SECP521R1_DECLASSIFY(ctx, &ret, sizeof(ret));
    if (!ret) {
        if (sk != NULL) secp521r1_scalar_clear(sk);
        secp521r1_ge_clear(pk);
    }
    return ret;
}

int secp521r1_keypair_create(const secp521r1_context *ctx, secp521r1_keypair *keypair, const unsigned char *seckey66) {
    secp521r1_scalar sk;
    secp521r1_ge pk;
    int ret = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(keypair != NULL);
    memset(keypair, 0, sizeof(*keypair));
    ARG_CHECK(seckey66 != NULL);

    ret = secp521r1_ec_pubkey_create_helper(&ctx->ecmult_gen_ctx, &sk, &pk, seckey66);
    SECP521R1_DECLASSIFY(ctx, &ret, sizeof(ret));
    if (ret) {
        SECP521R1_DECLASSIFY(ctx, &pk, sizeof(pk));
        secp521r1_keypair_save(keypair, &sk, &pk);
    }
    secp521r1_scalar_clear(&sk);
    secp521r1_ge_clear(&pk);
    return ret;
}

int secp521r1_keypair_sec(const secp521r1_context *ctx, unsigned char *seckey66, const secp521r1_keypair *keypair) {
    secp521r1_scalar sk;
    secp521r1_ge pk;
    int ret;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(seckey66 != NULL);
    memset(seckey66, 0, 66);
    ARG_CHECK(keypair != NULL);

    ret = secp521r1_keypair_load(ctx, &sk, &pk, keypair);
    if (ret) {
        secp521r1_scalar_get_b66(seckey66, &sk);
    }
    secp521r1_scalar_clear(&sk);
    return ret;
}

int secp521r1_keypair_pub(const secp521r1_context *ctx, secp521r1_pubkey *pubkey, const secp521r1_keypair *keypair) {
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    memset(pubkey, 0, sizeof(*pubkey));
    ARG_CHECK(keypair != NULL);

    memcpy(pubkey->data, keypair->data + 66, sizeof(pubkey->data));
    return 1;
}

int secp521r1_keypair_xonly_pub(const secp521r1_context *ctx, secp521r1_xonly_pubkey *pubkey, int *pk_parity, const secp521r1_keypair *keypair) {
    secp521r1_ge pk;
    int tmp;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    memset(pubkey, 0, sizeof(*pubkey));
    ARG_CHECK(keypair != NULL);

    if (!secp521r1_keypair_load(ctx, NULL, &pk, keypair)) {
        return 0;
    }
    tmp = secp521r1_extrakeys_ge_even_y(&pk);
    if (pk_parity != NULL) {
        *pk_parity = tmp;
    }
    secp521r1_xonly_pubkey_save(pubkey, &pk);
    return 1;
}

int secp521r1_keypair_xonly_tweak_add(const secp521r1_context *ctx, secp521r1_keypair *keypair, const unsigned char *tweak66) {
    secp521r1_ge pk;
    secp521r1_scalar sk;
    int y_parity;
    int ret;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(keypair != NULL);
    ARG_CHECK(tweak66 != NULL);

    ret = secp521r1_keypair_load(ctx, &sk, &pk, keypair);
    if (!ret) {
        return 0;
    }
    y_parity = secp521r1_extrakeys_ge_even_y(&pk);
    secp521r1_scalar_cond_negate(&sk, y_parity);

    ret = secp521r1_ec_seckey_tweak_add_helper(&sk, tweak66);
    if (ret) {
        ret = secp521r1_ec_pubkey_tweak_add_helper(&pk, tweak66);
    }
    if (ret) {
        secp521r1_keypair_save(keypair, &sk, &pk);
    } else {
        secp521r1_memclear_explicit(keypair, sizeof(*keypair));
    }
    secp521r1_scalar_clear(&sk);
    secp521r1_ge_clear(&pk);
    return ret;
}

#endif /* SECP521R1_MODULE_EXTRAKEYS_MAIN_H */
