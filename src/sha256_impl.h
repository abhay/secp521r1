#ifndef SECP521R1_SHA256_IMPL_H
#define SECP521R1_SHA256_IMPL_H

#include "sha256.h"
#include "util.h"

static const uint32_t secp521r1_sha256_k[64] = {
    UINT32_C(0x428a2f98), UINT32_C(0x71374491), UINT32_C(0xb5c0fbcf), UINT32_C(0xe9b5dba5),
    UINT32_C(0x3956c25b), UINT32_C(0x59f111f1), UINT32_C(0x923f82a4), UINT32_C(0xab1c5ed5),
    UINT32_C(0xd807aa98), UINT32_C(0x12835b01), UINT32_C(0x243185be), UINT32_C(0x550c7dc3),
    UINT32_C(0x72be5d74), UINT32_C(0x80deb1fe), UINT32_C(0x9bdc06a7), UINT32_C(0xc19bf174),
    UINT32_C(0xe49b69c1), UINT32_C(0xefbe4786), UINT32_C(0x0fc19dc6), UINT32_C(0x240ca1cc),
    UINT32_C(0x2de92c6f), UINT32_C(0x4a7484aa), UINT32_C(0x5cb0a9dc), UINT32_C(0x76f988da),
    UINT32_C(0x983e5152), UINT32_C(0xa831c66d), UINT32_C(0xb00327c8), UINT32_C(0xbf597fc7),
    UINT32_C(0xc6e00bf3), UINT32_C(0xd5a79147), UINT32_C(0x06ca6351), UINT32_C(0x14292967),
    UINT32_C(0x27b70a85), UINT32_C(0x2e1b2138), UINT32_C(0x4d2c6dfc), UINT32_C(0x53380d13),
    UINT32_C(0x650a7354), UINT32_C(0x766a0abb), UINT32_C(0x81c2c92e), UINT32_C(0x92722c85),
    UINT32_C(0xa2bfe8a1), UINT32_C(0xa81a664b), UINT32_C(0xc24b8b70), UINT32_C(0xc76c51a3),
    UINT32_C(0xd192e819), UINT32_C(0xd6990624), UINT32_C(0xf40e3585), UINT32_C(0x106aa070),
    UINT32_C(0x19a4c116), UINT32_C(0x1e376c08), UINT32_C(0x2748774c), UINT32_C(0x34b0bcb5),
    UINT32_C(0x391c0cb3), UINT32_C(0x4ed8aa4a), UINT32_C(0x5b9cca4f), UINT32_C(0x682e6ff3),
    UINT32_C(0x748f82ee), UINT32_C(0x78a5636f), UINT32_C(0x84c87814), UINT32_C(0x8cc70208),
    UINT32_C(0x90befffa), UINT32_C(0xa4506ceb), UINT32_C(0xbef9a3f7), UINT32_C(0xc67178f2)
};

#define SECP521R1_ROTR32(x, n) (((x) >> (n)) | ((x) << (32 - (n))))
#define SECP521R1_CH32(x, y, z) (((x) & (y)) ^ (~(x) & (z)))
#define SECP521R1_MAJ32(x, y, z) (((x) & (y)) ^ ((x) & (z)) ^ ((y) & (z)))
#define SECP521R1_SIG0_32(x) (SECP521R1_ROTR32((x), 2)  ^ SECP521R1_ROTR32((x), 13) ^ SECP521R1_ROTR32((x), 22))
#define SECP521R1_SIG1_32(x) (SECP521R1_ROTR32((x), 6)  ^ SECP521R1_ROTR32((x), 11) ^ SECP521R1_ROTR32((x), 25))
#define SECP521R1_sig0_32(x) (SECP521R1_ROTR32((x), 7)  ^ SECP521R1_ROTR32((x), 18) ^ ((x) >> 3))
#define SECP521R1_sig1_32(x) (SECP521R1_ROTR32((x), 17) ^ SECP521R1_ROTR32((x), 19) ^ ((x) >> 10))

static void secp521r1_sha256_transform(uint32_t *s, const unsigned char *chunk) {
    uint32_t w[64];
    uint32_t a = s[0], b = s[1], c = s[2], d = s[3];
    uint32_t e = s[4], f = s[5], g = s[6], h = s[7];
    int i;

    for (i = 0; i < 16; i++) {
        w[i] = secp521r1_read_be32(chunk + (size_t)i * 4);
    }
    for (i = 16; i < 64; i++) {
        w[i] = SECP521R1_sig1_32(w[i - 2]) + w[i - 7] + SECP521R1_sig0_32(w[i - 15]) + w[i - 16];
    }
    for (i = 0; i < 64; i++) {
        uint32_t t1 = h + SECP521R1_SIG1_32(e) + SECP521R1_CH32(e, f, g) + secp521r1_sha256_k[i] + w[i];
        uint32_t t2 = SECP521R1_SIG0_32(a) + SECP521R1_MAJ32(a, b, c);
        h = g;
        g = f;
        f = e;
        e = d + t1;
        d = c;
        c = b;
        b = a;
        a = t1 + t2;
    }

    s[0] += a;
    s[1] += b;
    s[2] += c;
    s[3] += d;
    s[4] += e;
    s[5] += f;
    s[6] += g;
    s[7] += h;
}

static void secp521r1_sha256_initialize(secp521r1_sha256 *hash) {
    hash->s[0] = UINT32_C(0x6a09e667);
    hash->s[1] = UINT32_C(0xbb67ae85);
    hash->s[2] = UINT32_C(0x3c6ef372);
    hash->s[3] = UINT32_C(0xa54ff53a);
    hash->s[4] = UINT32_C(0x510e527f);
    hash->s[5] = UINT32_C(0x9b05688c);
    hash->s[6] = UINT32_C(0x1f83d9ab);
    hash->s[7] = UINT32_C(0x5be0cd19);
    hash->bytes = 0;
}

static void secp521r1_sha256_write(secp521r1_sha256 *hash, const unsigned char *data, size_t size) {
    size_t bufsize = (size_t)(hash->bytes & 63ULL);

    if (size == 0) {
        return;
    }

    hash->bytes += (uint64_t)size;

    if (bufsize > 0 && bufsize + size >= 64) {
        size_t fill = 64 - bufsize;
        memcpy(hash->buf + bufsize, data, fill);
        secp521r1_sha256_transform(hash->s, hash->buf);
        data += fill;
        size -= fill;
        bufsize = 0;
    }

    while (size >= 64) {
        secp521r1_sha256_transform(hash->s, data);
        data += 64;
        size -= 64;
    }

    if (size > 0) {
        memcpy(hash->buf + bufsize, data, size);
    }
}

static void secp521r1_sha256_finalize(secp521r1_sha256 *hash, unsigned char *out32) {
    static const unsigned char pad[64] = { 0x80 };
    unsigned char sizedesc[8];
    size_t padlen;
    int i;

    secp521r1_write_be64(sizedesc, hash->bytes << 3);

    padlen = (120U - (size_t)(hash->bytes & 63ULL)) & 63U;
    if (padlen == 0) {
        padlen = 64;
    }
    secp521r1_sha256_write(hash, pad, padlen);
    secp521r1_sha256_write(hash, sizedesc, 8);

    for (i = 0; i < 8; i++) {
        secp521r1_write_be32(out32 + (size_t)i * 4, hash->s[i]);
    }
}

static void secp521r1_sha256_clear(secp521r1_sha256 *hash) {
    secp521r1_memclear_explicit(hash, sizeof(*hash));
}

static void secp521r1_hmac_sha256_initialize(secp521r1_hmac_sha256 *hash, const unsigned char *key, size_t size) {
    unsigned char rkey[64];
    size_t i;

    if (size <= 64) {
        if (size > 0) {
            memcpy(rkey, key, size);
        }
        memset(rkey + size, 0, 64 - size);
    } else {
        secp521r1_sha256 sha;
        secp521r1_sha256_initialize(&sha);
        secp521r1_sha256_write(&sha, key, size);
        secp521r1_sha256_finalize(&sha, rkey);
        memset(rkey + 32, 0, 32);
        secp521r1_sha256_clear(&sha);
    }

    secp521r1_sha256_initialize(&hash->outer);
    for (i = 0; i < 64; i++) {
        rkey[i] ^= 0x5c;
    }
    secp521r1_sha256_write(&hash->outer, rkey, 64);

    secp521r1_sha256_initialize(&hash->inner);
    for (i = 0; i < 64; i++) {
        rkey[i] ^= 0x5c ^ 0x36;
    }
    secp521r1_sha256_write(&hash->inner, rkey, 64);

    secp521r1_memclear_explicit(rkey, sizeof(rkey));
}

static void secp521r1_hmac_sha256_write(secp521r1_hmac_sha256 *hash, const unsigned char *data, size_t size) {
    secp521r1_sha256_write(&hash->inner, data, size);
}

static void secp521r1_hmac_sha256_finalize(secp521r1_hmac_sha256 *hash, unsigned char *out32) {
    unsigned char temp[32];
    secp521r1_sha256_finalize(&hash->inner, temp);
    secp521r1_sha256_write(&hash->outer, temp, 32);
    secp521r1_sha256_finalize(&hash->outer, out32);
    secp521r1_memclear_explicit(temp, sizeof(temp));
    secp521r1_sha256_clear(&hash->inner);
    secp521r1_sha256_clear(&hash->outer);
}

#endif /* SECP521R1_SHA256_IMPL_H */
