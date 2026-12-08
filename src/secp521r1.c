#define SECP521R1_BUILD

#include "../include/secp521r1.h"

#include "util.h"
#include "modinv64_impl.h"
#include "hash_impl.h"
#include "field_impl.h"
#include "scalar_impl.h"
#include "group_impl.h"
#include "ecmult_impl.h"
#include "eckey_impl.h"
#include "ecdsa_impl.h"

#include <stdio.h>
#include <stdlib.h>

static const secp521r1_fe secp521r1_fe_one = SECP521R1_FE_CONST(0, 0, 0, 0, 0, 0, 0, 0, 1);
static const secp521r1_scalar secp521r1_scalar_one = {{ 1, 0, 0, 0, 0, 0, 0, 0, 0 }};

static void secp521r1_default_illegal_callback_fn(const char *str, void *data) {
    (void)data;
    fprintf(stderr, "[libsecp521r1] illegal argument: %s\n", str);
    abort();
}

static void secp521r1_default_error_callback_fn(const char *str, void *data) {
    (void)data;
    fprintf(stderr, "[libsecp521r1] internal consistency check failed: %s\n", str);
    abort();
}

static const secp521r1_callback default_illegal_callback = {
    secp521r1_default_illegal_callback_fn,
    NULL
};

static const secp521r1_callback default_error_callback = {
    secp521r1_default_error_callback_fn,
    NULL
};

struct secp521r1_context_struct {
    secp521r1_ecmult_gen_context ecmult_gen_ctx;
    secp521r1_callback illegal_callback;
    secp521r1_callback error_callback;
    int declassify;
};

static const secp521r1_context secp521r1_context_static_ = {
    { {{ 0, 0, 0, 0, 0, 0, 0, 0, 0 }},
      { SECP521R1_FE_CONST(0,0,0,0,0,0,0,0,0),
        SECP521R1_FE_CONST(0,0,0,0,0,0,0,0,1),
        SECP521R1_FE_CONST(0,0,0,0,0,0,0,0,0) },
      0,
      1 },
    { secp521r1_default_illegal_callback_fn, NULL },
    { secp521r1_default_error_callback_fn, NULL },
#ifdef VALGRIND
    1
#else
    0
#endif
};

const secp521r1_context *const secp521r1_context_static = &secp521r1_context_static_;

secp521r1_context *secp521r1_context_create(unsigned int flags) {
    secp521r1_context *ret;

    if ((flags & SECP521R1_FLAGS_TYPE_MASK) != SECP521R1_FLAGS_TYPE_CONTEXT) {
        secp521r1_callback_call(&default_illegal_callback, "Invalid flags");
        return NULL;
    }

    ret = (secp521r1_context *)malloc(sizeof(secp521r1_context));
    if (ret == NULL) {
        secp521r1_callback_call(&default_error_callback, "Out of memory");
        return NULL;
    }

    ret->illegal_callback = default_illegal_callback;
    ret->error_callback = default_error_callback;
#ifdef VALGRIND
    ret->declassify = 1;
#else
    ret->declassify = 0;
#endif
    secp521r1_ecmult_gen_context_init(&ret->ecmult_gen_ctx);
    secp521r1_ecmult_gen_context_build(&ret->ecmult_gen_ctx);
    return ret;
}

secp521r1_context *secp521r1_context_clone(const secp521r1_context *ctx) {
    secp521r1_context *ret;
    VERIFY_CHECK(ctx != NULL);

    ret = (secp521r1_context *)malloc(sizeof(secp521r1_context));
    if (ret == NULL) {
        secp521r1_callback_call(&ctx->error_callback, "Out of memory");
        return NULL;
    }
    *ret = *ctx;
    return ret;
}

void secp521r1_context_destroy(secp521r1_context *ctx) {
    if (ctx == NULL) {
        return;
    }
    ARG_CHECK_VOID(ctx != secp521r1_context_static);
    secp521r1_ecmult_gen_context_clear(&ctx->ecmult_gen_ctx);
    secp521r1_memclear_explicit(ctx, sizeof(*ctx));
    free(ctx);
}

void secp521r1_context_set_illegal_callback(secp521r1_context *ctx, void (*fun)(const char *message, void *data), const void *data) {
    ARG_CHECK_VOID(ctx != secp521r1_context_static);
    if (fun == NULL) {
        fun = secp521r1_default_illegal_callback_fn;
    }
    ctx->illegal_callback.fn = fun;
    ctx->illegal_callback.data = data;
}

void secp521r1_context_set_error_callback(secp521r1_context *ctx, void (*fun)(const char *message, void *data), const void *data) {
    ARG_CHECK_VOID(ctx != secp521r1_context_static);
    if (fun == NULL) {
        fun = secp521r1_default_error_callback_fn;
    }
    ctx->error_callback.fn = fun;
    ctx->error_callback.data = data;
}

int secp521r1_context_randomize(secp521r1_context *ctx, const unsigned char *seed64) {
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(ctx != secp521r1_context_static);
    secp521r1_ecmult_gen_blind(&ctx->ecmult_gen_ctx, seed64);
    return 1;
}

static int secp521r1_pubkey_load(const secp521r1_context *ctx, secp521r1_ge *ge, const secp521r1_pubkey *pubkey) {
    secp521r1_fe x, y;
    int ok = secp521r1_fe_set_b66_limit(&x, pubkey->data) &&
             secp521r1_fe_set_b66_limit(&y, pubkey->data + 66);
    if (!ok) {
        secp521r1_callback_call(&ctx->illegal_callback, "Invalid pubkey");
        return 0;
    }
    secp521r1_ge_set_xy(ge, &x, &y);
    ARG_CHECK(!secp521r1_fe_is_zero(&ge->x) || !secp521r1_fe_is_zero(&ge->y));
    return 1;
}

static void secp521r1_pubkey_save(secp521r1_pubkey *pubkey, secp521r1_ge *ge) {
    VERIFY_CHECK(!secp521r1_ge_is_infinity(ge));
    secp521r1_fe_normalize(&ge->x);
    secp521r1_fe_normalize(&ge->y);
    secp521r1_fe_get_b66(pubkey->data, &ge->x);
    secp521r1_fe_get_b66(pubkey->data + 66, &ge->y);
}

int secp521r1_ec_pubkey_parse(const secp521r1_context *ctx, secp521r1_pubkey *pubkey, const unsigned char *input, size_t inputlen) {
    secp521r1_ge Q;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    memset(pubkey, 0, sizeof(*pubkey));
    ARG_CHECK(input != NULL);

    if (!secp521r1_eckey_pubkey_parse(&Q, input, inputlen)) {
        return 0;
    }
    secp521r1_pubkey_save(pubkey, &Q);
    secp521r1_ge_clear(&Q);
    return 1;
}

int secp521r1_ec_pubkey_serialize(const secp521r1_context *ctx, unsigned char *output, size_t *outputlen, const secp521r1_pubkey *pubkey, unsigned int flags) {
    secp521r1_ge Q;
    size_t len;
    int ret = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(outputlen != NULL);
    ARG_CHECK(*outputlen >= ((flags & SECP521R1_FLAGS_BIT_COMPRESSION) ? 67U : 133U));
    len = *outputlen;
    *outputlen = 0;
    ARG_CHECK(output != NULL);
    memset(output, 0, len);
    ARG_CHECK(pubkey != NULL);
    ARG_CHECK((flags & SECP521R1_FLAGS_TYPE_MASK) == SECP521R1_FLAGS_TYPE_COMPRESSION);

    if (secp521r1_pubkey_load(ctx, &Q, pubkey)) {
        ret = secp521r1_eckey_pubkey_serialize(&Q, output, &len, (flags & SECP521R1_FLAGS_BIT_COMPRESSION) != 0);
        if (ret) {
            *outputlen = len;
        }
    }
    return ret;
}

int secp521r1_ec_pubkey_cmp(const secp521r1_context *ctx, const secp521r1_pubkey *pubkey0, const secp521r1_pubkey *pubkey1) {
    unsigned char out[2][67];
    const secp521r1_pubkey *pk[2];
    int i;

    VERIFY_CHECK(ctx != NULL);
    pk[0] = pubkey0;
    pk[1] = pubkey1;
    for (i = 0; i < 2; i++) {
        size_t out_size = 67;
        if (!secp521r1_ec_pubkey_serialize(ctx, out[i], &out_size, pk[i], SECP521R1_EC_COMPRESSED)) {
            memset(out[i], 0, sizeof(out[i]));
        }
    }
    return memcmp(out[0], out[1], 67);
}

static void secp521r1_ecdsa_signature_load(const secp521r1_context *ctx, secp521r1_scalar *r, secp521r1_scalar *s, const secp521r1_ecdsa_signature *sig) {
    (void)ctx;
    secp521r1_scalar_set_b66(r, sig->data, NULL);
    secp521r1_scalar_set_b66(s, sig->data + 66, NULL);
}

static void secp521r1_ecdsa_signature_save(secp521r1_ecdsa_signature *sig, const secp521r1_scalar *r, const secp521r1_scalar *s) {
    secp521r1_scalar_get_b66(sig->data, r);
    secp521r1_scalar_get_b66(sig->data + 66, s);
}

int secp521r1_ecdsa_signature_parse_der(const secp521r1_context *ctx, secp521r1_ecdsa_signature *sig, const unsigned char *input, size_t inputlen) {
    secp521r1_scalar r, s;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig != NULL);
    ARG_CHECK(input != NULL);

    if (secp521r1_ecdsa_sig_parse(&r, &s, input, inputlen)) {
        secp521r1_ecdsa_signature_save(sig, &r, &s);
        return 1;
    } else {
        memset(sig, 0, sizeof(*sig));
        return 0;
    }
}

int secp521r1_ecdsa_signature_parse_compact(const secp521r1_context *ctx, secp521r1_ecdsa_signature *sig, const unsigned char *input132) {
    secp521r1_scalar r, s;
    int ret = 1;
    int overflow = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sig != NULL);
    ARG_CHECK(input132 != NULL);

    secp521r1_scalar_set_b66(&r, input132, &overflow);
    ret &= !overflow;
    secp521r1_scalar_set_b66(&s, input132 + 66, &overflow);
    ret &= !overflow;
    if (ret) {
        secp521r1_ecdsa_signature_save(sig, &r, &s);
    } else {
        memset(sig, 0, sizeof(*sig));
    }
    return ret;
}

int secp521r1_ecdsa_signature_serialize_der(const secp521r1_context *ctx, unsigned char *output, size_t *outputlen, const secp521r1_ecdsa_signature *sig) {
    secp521r1_scalar r, s;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output != NULL);
    ARG_CHECK(outputlen != NULL);
    ARG_CHECK(sig != NULL);

    secp521r1_ecdsa_signature_load(ctx, &r, &s, sig);
    return secp521r1_ecdsa_sig_serialize(output, outputlen, &r, &s);
}

int secp521r1_ecdsa_signature_serialize_compact(const secp521r1_context *ctx, unsigned char *output132, const secp521r1_ecdsa_signature *sig) {
    secp521r1_scalar r, s;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output132 != NULL);
    ARG_CHECK(sig != NULL);

    secp521r1_ecdsa_signature_load(ctx, &r, &s, sig);
    secp521r1_scalar_get_b66(output132, &r);
    secp521r1_scalar_get_b66(output132 + 66, &s);
    return 1;
}

int secp521r1_ecdsa_signature_normalize(const secp521r1_context *ctx, secp521r1_ecdsa_signature *sigout, const secp521r1_ecdsa_signature *sigin) {
    secp521r1_scalar r, s;
    int ret = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(sigin != NULL);

    secp521r1_ecdsa_signature_load(ctx, &r, &s, sigin);
    ret = secp521r1_scalar_is_high(&s);
    if (sigout != NULL) {
        if (ret) {
            secp521r1_scalar_negate(&s, &s);
        }
        secp521r1_ecdsa_signature_save(sigout, &r, &s);
    }
    return ret;
}

int secp521r1_ecdsa_verify(const secp521r1_context *ctx, const secp521r1_ecdsa_signature *sig, const unsigned char *msghash64, const secp521r1_pubkey *pubkey) {
    secp521r1_ge q;
    secp521r1_scalar r, s, m;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(msghash64 != NULL);
    ARG_CHECK(sig != NULL);
    ARG_CHECK(pubkey != NULL);

    secp521r1_scalar_set_b64(&m, msghash64);
    secp521r1_ecdsa_signature_load(ctx, &r, &s, sig);
    return (!secp521r1_scalar_is_high(&s) &&
            secp521r1_pubkey_load(ctx, &q, pubkey) &&
            secp521r1_ecdsa_sig_verify(&r, &s, &q, &m));
}

/* RFC 6979 HMAC-SHA-512 deterministic nonce function for NIST P-521 (qlen = 521, rlen = 66, hlen = 64).
 * Matches RFC 6979 Section 3.2 and Appendix A.2.7 bit-for-bit when data == NULL and algo16 == NULL. */
static int nonce_function_rfc6979(unsigned char *nonce66, const unsigned char *msg64, const unsigned char *key66, const unsigned char *algo16, void *data, unsigned int counter) {
    unsigned char keydata[66 + 66 + 64 + 16];
    unsigned char raw[128];
    secp521r1_rfc6979_hmac_sha512 rng;
    unsigned int i;
    size_t keylen = 132;
    size_t j;

    /* int2octets(x): 66 bytes */
    memcpy(keydata, key66, 66);
    /* bits2octets(h1): h1 is 512 bits < qlen = 521 bits, so left-pad with 2 zero bytes to 66 bytes. */
    keydata[66] = 0x00;
    keydata[67] = 0x00;
    memcpy(keydata + 68, msg64, 64);

    if (data != NULL) {
        memcpy(keydata + keylen, data, 64);
        keylen += 64;
    }
    if (algo16 != NULL) {
        memcpy(keydata + keylen, algo16, 16);
        keylen += 16;
    }

    secp521r1_rfc6979_hmac_sha512_initialize(&rng, keydata, keylen);
    secp521r1_memclear_explicit(keydata, sizeof(keydata));

    for (i = 0; i <= counter; i++) {
        /* Generate 128 bytes (2 HMAC-SHA-512 blocks, tlen = 1024 >= qlen = 521). */
        secp521r1_rfc6979_hmac_sha512_generate(&rng, raw, 128);
    }
    secp521r1_rfc6979_hmac_sha512_finalize(&rng);

    /* RFC 6979 Section 2.3.2 bits2int(T): extract leftmost 521 bits of raw[0..127] = raw[0..65] >> 7. */
    nonce66[0] = (unsigned char)(raw[0] >> 7);
    for (j = 1; j < 66; j++) {
        nonce66[j] = (unsigned char)((raw[j - 1] << 1) | (raw[j] >> 7));
    }
    secp521r1_memclear_explicit(raw, sizeof(raw));
    return 1;
}

const secp521r1_nonce_function secp521r1_nonce_function_rfc6979 = nonce_function_rfc6979;
const secp521r1_nonce_function secp521r1_nonce_function_default = nonce_function_rfc6979;

static int secp521r1_ecdsa_sign_inner(const secp521r1_context *ctx, secp521r1_scalar *r, secp521r1_scalar *s, int *recid, const unsigned char *msg64, const unsigned char *seckey66, secp521r1_nonce_function noncefp, const void *noncedata) {
    secp521r1_scalar sec, non, msg;
    int ret = 0;
    int is_sec_valid;
    unsigned char nonce66[66];
    unsigned int count = 0;

    secp521r1_scalar_set_int(r, 0);
    secp521r1_scalar_set_int(s, 0);
    if (recid != NULL) {
        *recid = 0;
    }

    if (noncefp == NULL) {
        noncefp = secp521r1_nonce_function_default;
    }

    is_sec_valid = secp521r1_scalar_set_b66_seckey(&sec, seckey66);
    secp521r1_scalar_cmov(&sec, &secp521r1_scalar_one, !is_sec_valid);
    secp521r1_scalar_set_b64(&msg, msg64);

    for (;;) {
        int overflow = 0;
        int non_ok;
        ret = !!noncefp(nonce66, msg64, seckey66, NULL, (void *)(uintptr_t)noncedata, count);
        SECP521R1_DECLASSIFY(ctx, &ret, sizeof(ret));
        if (!ret) {
            break;
        }
        secp521r1_scalar_set_b66(&non, nonce66, &overflow);
        non_ok = (!overflow) & (!secp521r1_scalar_is_zero(&non));
        /* Rejection sampling probability is ~2^-521; declassifying non_ok leaks nothing. */
        SECP521R1_DECLASSIFY(ctx, &non_ok, sizeof(non_ok));
        if (non_ok) {
            int sig_ok = secp521r1_ecdsa_sig_sign(&ctx->ecmult_gen_ctx, r, s, &sec, &msg, &non, recid);
            SECP521R1_DECLASSIFY(ctx, &sig_ok, sizeof(sig_ok));
            if (sig_ok) {
                break;
            }
        }
        count++;
    }

    secp521r1_memclear_explicit(nonce66, sizeof(nonce66));
    secp521r1_scalar_clear(&msg);
    secp521r1_scalar_clear(&non);
    secp521r1_scalar_clear(&sec);

    ret &= is_sec_valid;
    SECP521R1_DECLASSIFY(ctx, &ret, sizeof(ret));
    if (!ret) {
        secp521r1_scalar_set_int(r, 0);
        secp521r1_scalar_set_int(s, 0);
        if (recid != NULL) {
            *recid = 0;
        }
    }
    return ret;
}

int secp521r1_ecdsa_sign(const secp521r1_context *ctx, secp521r1_ecdsa_signature *signature, const unsigned char *msghash64, const unsigned char *seckey66, secp521r1_nonce_function noncefp, const void *noncedata) {
    secp521r1_scalar r, s;
    int ret;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(signature != NULL);
    ARG_CHECK(msghash64 != NULL);
    ARG_CHECK(seckey66 != NULL);

    ret = secp521r1_ecdsa_sign_inner(ctx, &r, &s, NULL, msghash64, seckey66, noncefp, noncedata);
    secp521r1_ecdsa_signature_save(signature, &r, &s);
    return ret;
}

int secp521r1_ec_seckey_verify(const secp521r1_context *ctx, const unsigned char *seckey66) {
    secp521r1_scalar sec;
    int ret;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(seckey66 != NULL);

    ret = secp521r1_scalar_set_b66_seckey(&sec, seckey66);
    secp521r1_scalar_clear(&sec);
    return ret;
}

static int secp521r1_ec_pubkey_create_helper(const secp521r1_ecmult_gen_context *ecmult_gen_ctx, secp521r1_scalar *seckey_scalar, secp521r1_ge *p, const unsigned char *seckey66) {
    secp521r1_gep pj;
    int ret;

    ret = secp521r1_scalar_set_b66_seckey(seckey_scalar, seckey66);
    secp521r1_scalar_cmov(seckey_scalar, &secp521r1_scalar_one, !ret);
    secp521r1_ecmult_gen(ecmult_gen_ctx, &pj, seckey_scalar);
    secp521r1_ge_set_gep(p, &pj);
    secp521r1_gep_clear(&pj);
    return ret;
}

int secp521r1_ec_pubkey_create(const secp521r1_context *ctx, secp521r1_pubkey *pubkey, const unsigned char *seckey66) {
    secp521r1_ge p;
    secp521r1_scalar seckey;
    int ret = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    memset(pubkey, 0, sizeof(*pubkey));
    ARG_CHECK(seckey66 != NULL);

    ret = secp521r1_ec_pubkey_create_helper(&ctx->ecmult_gen_ctx, &seckey, &p, seckey66);
    SECP521R1_DECLASSIFY(ctx, &ret, sizeof(ret));
    if (ret) {
        SECP521R1_DECLASSIFY(ctx, &p, sizeof(p));
        secp521r1_pubkey_save(pubkey, &p);
    }
    secp521r1_scalar_clear(&seckey);
    secp521r1_ge_clear(&p);
    return ret;
}

int secp521r1_ec_seckey_negate(const secp521r1_context *ctx, unsigned char *seckey66) {
    secp521r1_scalar sec;
    int ret = 0;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(seckey66 != NULL);

    ret = secp521r1_scalar_set_b66_seckey(&sec, seckey66);
    secp521r1_scalar_cmov(&sec, &secp521r1_scalar_one, !ret);
    secp521r1_scalar_negate(&sec, &sec);
    secp521r1_scalar_get_b66(seckey66, &sec);
    secp521r1_scalar_clear(&sec);
    return ret;
}

int secp521r1_ec_pubkey_negate(const secp521r1_context *ctx, secp521r1_pubkey *pubkey) {
    int ret = 0;
    secp521r1_ge p;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);

    ret = secp521r1_pubkey_load(ctx, &p, pubkey);
    memset(pubkey, 0, sizeof(*pubkey));
    if (ret) {
        secp521r1_ge_neg(&p, &p);
        secp521r1_pubkey_save(pubkey, &p);
    }
    return ret;
}

static int secp521r1_ec_seckey_tweak_add_helper(secp521r1_scalar *sec, const unsigned char *tweak66) {
    secp521r1_scalar term;
    int overflow = 0;
    int ret = 0;

    secp521r1_scalar_set_b66(&term, tweak66, &overflow);
    ret = (!overflow) & secp521r1_eckey_privkey_tweak_add(sec, &term);
    secp521r1_scalar_clear(&term);
    return ret;
}

int secp521r1_ec_seckey_tweak_add(const secp521r1_context *ctx, unsigned char *seckey66, const unsigned char *tweak66) {
    secp521r1_scalar sec, zero;
    int ret = 0;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(seckey66 != NULL);
    ARG_CHECK(tweak66 != NULL);

    secp521r1_scalar_set_int(&zero, 0);
    ret = secp521r1_scalar_set_b66_seckey(&sec, seckey66);
    ret &= secp521r1_ec_seckey_tweak_add_helper(&sec, tweak66);
    secp521r1_scalar_cmov(&sec, &zero, !ret);
    secp521r1_scalar_get_b66(seckey66, &sec);
    secp521r1_scalar_clear(&sec);
    return ret;
}

static int secp521r1_ec_pubkey_tweak_add_helper(secp521r1_ge *p, const unsigned char *tweak66) {
    secp521r1_scalar term;
    int overflow = 0;
    secp521r1_scalar_set_b66(&term, tweak66, &overflow);
    return !overflow && secp521r1_eckey_pubkey_tweak_add(p, &term);
}

int secp521r1_ec_pubkey_tweak_add(const secp521r1_context *ctx, secp521r1_pubkey *pubkey, const unsigned char *tweak66) {
    secp521r1_ge p;
    int ret = 0;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    ARG_CHECK(tweak66 != NULL);

    ret = secp521r1_pubkey_load(ctx, &p, pubkey);
    memset(pubkey, 0, sizeof(*pubkey));
    ret = ret && secp521r1_ec_pubkey_tweak_add_helper(&p, tweak66);
    if (ret) {
        secp521r1_pubkey_save(pubkey, &p);
    }
    return ret;
}

int secp521r1_ec_seckey_tweak_mul(const secp521r1_context *ctx, unsigned char *seckey66, const unsigned char *tweak66) {
    secp521r1_scalar factor, sec, zero;
    int ret = 0;
    int overflow = 0;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(seckey66 != NULL);
    ARG_CHECK(tweak66 != NULL);

    secp521r1_scalar_set_int(&zero, 0);
    secp521r1_scalar_set_b66(&factor, tweak66, &overflow);
    ret = secp521r1_scalar_set_b66_seckey(&sec, seckey66);
    ret &= (!overflow) & secp521r1_eckey_privkey_tweak_mul(&sec, &factor);
    secp521r1_scalar_cmov(&sec, &zero, !ret);
    secp521r1_scalar_get_b66(seckey66, &sec);
    secp521r1_scalar_clear(&sec);
    secp521r1_scalar_clear(&factor);
    return ret;
}

int secp521r1_ec_pubkey_tweak_mul(const secp521r1_context *ctx, secp521r1_pubkey *pubkey, const unsigned char *tweak66) {
    secp521r1_ge p;
    secp521r1_scalar factor;
    int ret = 0;
    int overflow = 0;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubkey != NULL);
    ARG_CHECK(tweak66 != NULL);

    secp521r1_scalar_set_b66(&factor, tweak66, &overflow);
    ret = !overflow && secp521r1_pubkey_load(ctx, &p, pubkey);
    memset(pubkey, 0, sizeof(*pubkey));
    if (ret) {
        if (secp521r1_eckey_pubkey_tweak_mul(&p, &factor)) {
            secp521r1_pubkey_save(pubkey, &p);
        } else {
            ret = 0;
        }
    }
    return ret;
}

int secp521r1_ec_pubkey_combine(const secp521r1_context *ctx, secp521r1_pubkey *pubnonce, const secp521r1_pubkey *const *pubnonces, size_t n) {
    size_t i;
    secp521r1_gep Qj;
    secp521r1_ge Q;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(pubnonce != NULL);
    memset(pubnonce, 0, sizeof(*pubnonce));
    ARG_CHECK(n >= 1);
    ARG_CHECK(pubnonces != NULL);

    secp521r1_gep_set_infinity(&Qj);
    for (i = 0; i < n; i++) {
        ARG_CHECK(pubnonces[i] != NULL);
        if (!secp521r1_pubkey_load(ctx, &Q, pubnonces[i])) {
            return 0;
        }
        secp521r1_gep_add_ge(&Qj, &Qj, &Q);
    }
    if (secp521r1_gep_is_infinity(&Qj)) {
        return 0;
    }
    secp521r1_ge_set_gep(&Q, &Qj);
    secp521r1_pubkey_save(pubnonce, &Q);
    return 1;
}

int secp521r1_tagged_sha512(const secp521r1_context *ctx, unsigned char *hash64, const unsigned char *tag, size_t taglen, const unsigned char *msg, size_t msglen) {
    secp521r1_sha512 sha;
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(hash64 != NULL);
    ARG_CHECK(tag != NULL);
    ARG_CHECK(msg != NULL || msglen == 0);

    secp521r1_sha512_initialize_tagged(&sha, tag, taglen);
    if (msglen > 0) {
        secp521r1_sha512_write(&sha, msg, msglen);
    }
    secp521r1_sha512_finalize(&sha, hash64);
    secp521r1_sha512_clear(&sha);
    return 1;
}

#ifdef ENABLE_MODULE_ECDH
# include "modules/ecdh/main_impl.h"
#endif

#ifdef ENABLE_MODULE_RECOVERY
# include "modules/recovery/main_impl.h"
#endif

#ifdef ENABLE_MODULE_EXTRAKEYS
# include "modules/extrakeys/main_impl.h"
#endif

#ifdef ENABLE_MODULE_SCHNORRSIG
# ifndef ENABLE_MODULE_EXTRAKEYS
#  error "ENABLE_MODULE_SCHNORRSIG requires ENABLE_MODULE_EXTRAKEYS"
# endif
# include "modules/schnorrsig/main_impl.h"
#endif

#ifdef ENABLE_MODULE_MUSIG
# ifndef ENABLE_MODULE_SCHNORRSIG
#  error "ENABLE_MODULE_MUSIG requires ENABLE_MODULE_SCHNORRSIG"
# endif
# include "modules/musig/main_impl.h"
#endif

#ifdef ENABLE_MODULE_SILENTPAYMENTS
# ifndef ENABLE_MODULE_EXTRAKEYS
#  error "ENABLE_MODULE_SILENTPAYMENTS requires ENABLE_MODULE_EXTRAKEYS"
# endif
# include "modules/silentpayments/main_impl.h"
#endif

#ifdef ENABLE_MODULE_ELLSWIFT
# include "modules/ellswift/main_impl.h"
#endif

#ifdef ENABLE_MODULE_BIP32
# include "modules/bip32/main_impl.h"
#endif

#ifdef ENABLE_MODULE_P2MR
# include "modules/p2mr/main_impl.h"
#endif

#ifdef ENABLE_MODULE_SHRINCS
# ifndef ENABLE_MODULE_EXTRAKEYS
#  error "ENABLE_MODULE_SHRINCS requires ENABLE_MODULE_EXTRAKEYS"
# endif
# include "modules/shrincs/main_impl.h"
#endif
