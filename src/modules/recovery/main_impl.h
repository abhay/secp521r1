#ifndef SECP521R1_MODULE_RECOVERY_MAIN_H
#define SECP521R1_MODULE_RECOVERY_MAIN_H

#include "../../../include/secp521r1_recovery.h"

static void secp521r1_ecdsa_recoverable_signature_load(const secp521r1_context *ctx, secp521r1_scalar *r, secp521r1_scalar *s, int *recid, const secp521r1_ecdsa_recoverable_signature *sig) {
    (void)ctx;
    secp521r1_scalar_set_b66(r, sig->data, NULL);
    secp521r1_scalar_set_b66(s, sig->data + 66, NULL);
    *recid = sig->data[132];
}

static void secp521r1_ecdsa_recoverable_signature_save(secp521r1_ecdsa_recoverable_signature *sig, const secp521r1_scalar *r, const secp521r1_scalar *s, int recid) {
    secp521r1_scalar_get_b66(sig->data, r);
    secp521r1_scalar_get_b66(sig->data + 66, s);
    sig->data[132] = (unsigned char)recid;
}

int secp521r1_ecdsa_recoverable_signature_parse_compact(const secp521r1_context *ctx, secp521r1_ecdsa_recoverable_signature *sig, const unsigned char *input132, int recid) {
    secp521r1_scalar r, s;
    int ret = 1;
    int overflow = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig != NULL);
    ARG_CHECK(input132 != NULL);
    ARG_CHECK(recid >= 0 && recid <= 3);

    secp521r1_scalar_set_b66(&r, input132, &overflow);
    ret &= !overflow;
    secp521r1_scalar_set_b66(&s, input132 + 66, &overflow);
    ret &= !overflow;
    if (ret) {
        secp521r1_ecdsa_recoverable_signature_save(sig, &r, &s, recid);
    } else {
        memset(sig, 0, sizeof(*sig));
    }
    return ret;
}

int secp521r1_ecdsa_recoverable_signature_serialize_compact(const secp521r1_context *ctx, unsigned char *output132, int *recid, const secp521r1_ecdsa_recoverable_signature *sig) {
    secp521r1_scalar r, s;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output132 != NULL);
    ARG_CHECK(sig != NULL);
    ARG_CHECK(recid != NULL);

    secp521r1_ecdsa_recoverable_signature_load(ctx, &r, &s, recid, sig);
    secp521r1_scalar_get_b66(output132, &r);
    secp521r1_scalar_get_b66(output132 + 66, &s);
    return 1;
}

int secp521r1_ecdsa_recoverable_signature_convert(const secp521r1_context *ctx, secp521r1_ecdsa_signature *sig, const secp521r1_ecdsa_recoverable_signature *sigin) {
    secp521r1_scalar r, s;
    int recid;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig != NULL);
    ARG_CHECK(sigin != NULL);

    secp521r1_ecdsa_recoverable_signature_load(ctx, &r, &s, &recid, sigin);
    secp521r1_ecdsa_signature_save(sig, &r, &s);
    return 1;
}

static int secp521r1_ecdsa_sig_recover(const secp521r1_scalar *sigr, const secp521r1_scalar *sigs, secp521r1_ge *pubkey, const secp521r1_scalar *message, int recid) {
    unsigned char brx[66];
    secp521r1_fe fx;
    secp521r1_ge x;
    secp521r1_gep xj, qj;
    secp521r1_scalar u1, u2, rn;

    if (secp521r1_scalar_is_zero(sigr) || secp521r1_scalar_is_zero(sigs)) {
        return 0;
    }

    secp521r1_scalar_get_b66(brx, sigr);
    if (!secp521r1_fe_set_b66_limit(&fx, brx)) {
        return 0;
    }

    if (recid & 2) {
        /* Check if rx + n < p (i.e., rx < p - n). Compute via byte addition to detect overflow >= p. */
        secp521r1_fe p_minus_n, n_fe;
        unsigned char n_bytes[66];
        secp521r1_scalar n_minus_1;
        secp521r1_scalar_negate(&n_minus_1, &secp521r1_scalar_one);
        secp521r1_scalar_get_b66(n_bytes, &n_minus_1);
        secp521r1_fe_set_b66_limit(&n_fe, n_bytes);
        secp521r1_fe_add(&n_fe, &secp521r1_fe_one);
        secp521r1_fe_negate(&p_minus_n, &n_fe);
        secp521r1_fe_normalize(&p_minus_n);
        if (secp521r1_fe_cmp_var(&fx, &p_minus_n) >= 0) {
            return 0;
        }
        secp521r1_fe_add(&fx, &n_fe);
        secp521r1_fe_normalize(&fx);
    }

    if (!secp521r1_ge_set_xo_var(&x, &fx, recid & 1)) {
        return 0;
    }
    secp521r1_gep_set_ge(&xj, &x);
    secp521r1_scalar_inverse_var(&rn, sigr);
    secp521r1_scalar_mul(&u1, &rn, message);
    secp521r1_scalar_negate(&u1, &u1);
    secp521r1_scalar_mul(&u2, &rn, sigs);
    secp521r1_ecmult(&qj, &xj, &u2, &u1);
    if (secp521r1_gep_is_infinity(&qj)) {
        return 0;
    }
    secp521r1_ge_set_gep(pubkey, &qj);
    return 1;
}

int secp521r1_ecdsa_sign_recoverable(const secp521r1_context *ctx, secp521r1_ecdsa_recoverable_signature *signature, const unsigned char *msghash64, const unsigned char *seckey66, secp521r1_nonce_function noncefp, const void *noncedata) {
    secp521r1_scalar r, s;
    int ret, recid = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(signature != NULL);
    ARG_CHECK(msghash64 != NULL);
    ARG_CHECK(seckey66 != NULL);

    ret = secp521r1_ecdsa_sign_inner(ctx, &r, &s, &recid, msghash64, seckey66, noncefp, noncedata);
    secp521r1_ecdsa_recoverable_signature_save(signature, &r, &s, recid);
    return ret;
}

int secp521r1_ecdsa_recover(const secp521r1_context *ctx, secp521r1_pubkey *pubkey, const secp521r1_ecdsa_recoverable_signature *signature, const unsigned char *msghash64) {
    secp521r1_ge q;
    secp521r1_scalar r, s, m;
    int recid;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    ARG_CHECK(signature != NULL);
    ARG_CHECK(msghash64 != NULL);

    secp521r1_ecdsa_recoverable_signature_load(ctx, &r, &s, &recid, signature);
    ARG_CHECK(recid >= 0 && recid < 4);
    secp521r1_scalar_set_b64(&m, msghash64);
    if (secp521r1_ecdsa_sig_recover(&r, &s, &q, &m, recid)) {
        secp521r1_pubkey_save(pubkey, &q);
        return 1;
    } else {
        memset(pubkey, 0, sizeof(*pubkey));
        return 0;
    }
}

#endif /* SECP521R1_MODULE_RECOVERY_MAIN_H */
