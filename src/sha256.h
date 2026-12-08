#ifndef SECP521R1_SHA256_H
#define SECP521R1_SHA256_H

#include <stddef.h>
#include <stdint.h>

typedef struct {
    uint32_t s[8];
    unsigned char buf[64];
    uint64_t bytes;
} secp521r1_sha256;

static void secp521r1_sha256_initialize(secp521r1_sha256 *hash);
static void secp521r1_sha256_write(secp521r1_sha256 *hash, const unsigned char *data, size_t size);
static void secp521r1_sha256_finalize(secp521r1_sha256 *hash, unsigned char *out32);
static void secp521r1_sha256_clear(secp521r1_sha256 *hash);

typedef struct {
    secp521r1_sha256 inner;
    secp521r1_sha256 outer;
} secp521r1_hmac_sha256;

static void secp521r1_hmac_sha256_initialize(secp521r1_hmac_sha256 *hash, const unsigned char *key, size_t size);
static void secp521r1_hmac_sha256_write(secp521r1_hmac_sha256 *hash, const unsigned char *data, size_t size);
static void secp521r1_hmac_sha256_finalize(secp521r1_hmac_sha256 *hash, unsigned char *out32);

#endif /* SECP521R1_SHA256_H */
