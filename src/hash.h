#ifndef SECP521R1_HASH_H
#define SECP521R1_HASH_H

#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint64_t s[8];
    unsigned char buf[128];
    uint64_t bytes_lo;
    uint64_t bytes_hi;
} secp521r1_sha512;

static void secp521r1_sha512_initialize(secp521r1_sha512 *hash);
static void secp521r1_sha512_write(secp521r1_sha512 *hash, const unsigned char *data, size_t size);
static void secp521r1_sha512_finalize(secp521r1_sha512 *hash, unsigned char *out64);
static void secp521r1_sha512_clear(secp521r1_sha512 *hash);
static void secp521r1_sha512_initialize_tagged(secp521r1_sha512 *hash, const unsigned char *tag, size_t taglen);

typedef struct {
    secp521r1_sha512 inner;
    secp521r1_sha512 outer;
} secp521r1_hmac_sha512;

static void secp521r1_hmac_sha512_initialize(secp521r1_hmac_sha512 *hash, const unsigned char *key, size_t size);
static void secp521r1_hmac_sha512_write(secp521r1_hmac_sha512 *hash, const unsigned char *data, size_t size);
static void secp521r1_hmac_sha512_finalize(secp521r1_hmac_sha512 *hash, unsigned char *out64);

typedef struct {
    unsigned char v[64];
    unsigned char k[64];
    int retry;
} secp521r1_rfc6979_hmac_sha512;

static void secp521r1_rfc6979_hmac_sha512_initialize(secp521r1_rfc6979_hmac_sha512 *rng, const unsigned char *key, size_t keylen);
static void secp521r1_rfc6979_hmac_sha512_generate(secp521r1_rfc6979_hmac_sha512 *rng, unsigned char *out, size_t outlen);
static void secp521r1_rfc6979_hmac_sha512_finalize(secp521r1_rfc6979_hmac_sha512 *rng);

#endif /* SECP521R1_HASH_H */
