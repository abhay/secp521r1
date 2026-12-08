#ifndef SECP521R1_MODULE_ECDH_MAIN_H
#define SECP521R1_MODULE_ECDH_MAIN_H

#include "../../../include/secp521r1_ecdh.h"
#include "../../ecmult.h"
#include "../../hash.h"

static int ecdh_hash_function_sha512(unsigned char *output, const unsigned char *x66, const unsigned char *y66, void *data) {
    unsigned char version = (unsigned char)((y66[65] & 0x01) | 0x02);
    secp521r1_sha512 sha;
    (void)data;
    secp521r1_sha512_initialize(&sha);
    secp521r1_sha512_write(&sha, &version, 1);
    secp521r1_sha512_write(&sha, x66, 66);
    secp521r1_sha512_finalize(&sha, output);
    secp521r1_sha512_clear(&sha);
    return 1;
}

const secp521r1_ecdh_hash_function secp521r1_ecdh_hash_function_sha512 = ecdh_hash_function_sha512;
const secp521r1_ecdh_hash_function secp521r1_ecdh_hash_function_default = ecdh_hash_function_sha512;

int secp521r1_ecdh(const secp521r1_context *ctx, unsigned char *output, const secp521r1_pubkey *point, const unsigned char *scalar, secp521r1_ecdh_hash_function hashfp, void *data) {
    int ret = 0;
    int overflow = 0;
    secp521r1_gep res;
    secp521r1_ge pt, res_aff;
    secp521r1_scalar s;
    unsigned char x[66];
    unsigned char y[66];

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(output != NULL);
    ARG_CHECK(point != NULL);
    ARG_CHECK(scalar != NULL);

    if (hashfp == NULL) {
        hashfp = secp521r1_ecdh_hash_function_default;
    }

    if (!secp521r1_pubkey_load(ctx, &pt, point)) {
        return 0;
    }
    secp521r1_scalar_set_b66(&s, scalar, &overflow);

    overflow |= secp521r1_scalar_is_zero(&s);
    secp521r1_scalar_cmov(&s, &secp521r1_scalar_one, overflow);

    secp521r1_ecmult_const(&res, &pt, &s);
    secp521r1_ge_set_gep(&res_aff, &res);

    secp521r1_fe_get_b66(x, &res_aff.x);
    secp521r1_fe_get_b66(y, &res_aff.y);

    ret = hashfp(output, x, y, data);

    secp521r1_memclear_explicit(x, sizeof(x));
    secp521r1_memclear_explicit(y, sizeof(y));
    secp521r1_scalar_clear(&s);
    secp521r1_gep_clear(&res);
    secp521r1_ge_clear(&res_aff);

    return (ret & (!overflow));
}

#endif /* SECP521R1_MODULE_ECDH_MAIN_H */
