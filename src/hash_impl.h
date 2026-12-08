#ifndef SECP521R1_HASH_IMPL_H
#define SECP521R1_HASH_IMPL_H

#include "hash.h"
#include "util.h"

#if !defined(SECP521R1_DISABLE_HW_SHA) && defined(__aarch64__) && defined(__ARM_FEATURE_SHA512)
#define SECP521R1_SHA512_ARM_CE 1
#include <arm_neon.h>
#endif

static const uint64_t secp521r1_sha512_k[80] = {
    0x428a2f98d728ae22ULL, 0x7137449123ef65cdULL, 0xb5c0fbcfec4d3b2fULL, 0xe9b5dba58189dbbcULL,
    0x3956c25bf348b538ULL, 0x59f111f1b605d019ULL, 0x923f82a4af194f9bULL, 0xab1c5ed5da6d8118ULL,
    0xd807aa98a3030242ULL, 0x12835b0145706fbeULL, 0x243185be4ee4b28cULL, 0x550c7dc3d5ffb4e2ULL,
    0x72be5d74f27b896fULL, 0x80deb1fe3b1696b1ULL, 0x9bdc06a725c71235ULL, 0xc19bf174cf692694ULL,
    0xe49b69c19ef14ad2ULL, 0xefbe4786384f25e3ULL, 0x0fc19dc68b8cd5b5ULL, 0x240ca1cc77ac9c65ULL,
    0x2de92c6f592b0275ULL, 0x4a7484aa6ea6e483ULL, 0x5cb0a9dcbd41fbd4ULL, 0x76f988da831153b5ULL,
    0x983e5152ee66dfabULL, 0xa831c66d2db43210ULL, 0xb00327c898fb213fULL, 0xbf597fc7beef0ee4ULL,
    0xc6e00bf33da88fc2ULL, 0xd5a79147930aa725ULL, 0x06ca6351e003826fULL, 0x142929670a0e6e70ULL,
    0x27b70a8546d22ffcULL, 0x2e1b21385c26c926ULL, 0x4d2c6dfc5ac42aedULL, 0x53380d139d95b3dfULL,
    0x650a73548baf63deULL, 0x766a0abb3c77b2a8ULL, 0x81c2c92e47edaee6ULL, 0x92722c851482353bULL,
    0xa2bfe8a14cf10364ULL, 0xa81a664bbc423001ULL, 0xc24b8b70d0f89791ULL, 0xc76c51a30654be30ULL,
    0xd192e819d6ef5218ULL, 0xd69906245565a910ULL, 0xf40e35855771202aULL, 0x106aa07032bbd1b8ULL,
    0x19a4c116b8d2d0c8ULL, 0x1e376c085141ab53ULL, 0x2748774cdf8eeb99ULL, 0x34b0bcb5e19b48a8ULL,
    0x391c0cb3c5c95a63ULL, 0x4ed8aa4ae3418acbULL, 0x5b9cca4f7763e373ULL, 0x682e6ff3d6b2b8a3ULL,
    0x748f82ee5defb2fcULL, 0x78a5636f43172f60ULL, 0x84c87814a1f0ab72ULL, 0x8cc702081a6439ecULL,
    0x90befffa23631e28ULL, 0xa4506cebde82bde9ULL, 0xbef9a3f7b2c67915ULL, 0xc67178f2e372532bULL,
    0xca273eceea26619cULL, 0xd186b8c721c0c207ULL, 0xeada7dd6cde0eb1eULL, 0xf57d4f7fee6ed178ULL,
    0x06f067aa72176fbaULL, 0x0a637dc5a2c898a6ULL, 0x113f9804bef90daeULL, 0x1b710b35131c471bULL,
    0x28db77f523047d84ULL, 0x32caab7b40c72493ULL, 0x3c9ebe0a15c9bebcULL, 0x431d67c49c100d4cULL,
    0x4cc5d4becb3e42b6ULL, 0x597f299cfc657e2aULL, 0x5fcb6fab3ad6faecULL, 0x6c44198c4a475817ULL
};

#define SECP521R1_ROTR64(x, n) (((x) >> (n)) | ((x) << (64 - (n))))
#define SECP521R1_CH64(x, y, z) (((x) & (y)) ^ (~(x) & (z)))
#define SECP521R1_MAJ64(x, y, z) (((x) & (y)) ^ ((x) & (z)) ^ ((y) & (z)))
#define SECP521R1_SIG0_64(x) (SECP521R1_ROTR64((x), 28) ^ SECP521R1_ROTR64((x), 34) ^ SECP521R1_ROTR64((x), 39))
#define SECP521R1_SIG1_64(x) (SECP521R1_ROTR64((x), 14) ^ SECP521R1_ROTR64((x), 18) ^ SECP521R1_ROTR64((x), 41))
#define SECP521R1_sig0_64(x) (SECP521R1_ROTR64((x), 1)  ^ SECP521R1_ROTR64((x), 8)  ^ ((x) >> 7))
#define SECP521R1_sig1_64(x) (SECP521R1_ROTR64((x), 19) ^ SECP521R1_ROTR64((x), 61) ^ ((x) >> 6))

static SECP521R1_INLINE void secp521r1_sha512_transform_c99(uint64_t *s, const unsigned char *chunk) {
    uint64_t w[80];
    uint64_t a = s[0], b = s[1], c = s[2], d = s[3];
    uint64_t e = s[4], f = s[5], g = s[6], h = s[7];
    int i;

    for (i = 0; i < 16; i++) {
        w[i] = secp521r1_read_be64(chunk + (size_t)i * 8);
    }
    for (i = 16; i < 80; i++) {
        w[i] = SECP521R1_sig1_64(w[i - 2]) + w[i - 7] + SECP521R1_sig0_64(w[i - 15]) + w[i - 16];
    }
    for (i = 0; i < 80; i++) {
        uint64_t t1 = h + SECP521R1_SIG1_64(e) + SECP521R1_CH64(e, f, g) + secp521r1_sha512_k[i] + w[i];
        uint64_t t2 = SECP521R1_SIG0_64(a) + SECP521R1_MAJ64(a, b, c);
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

#if defined(SECP521R1_SHA512_ARM_CE)
static void secp521r1_sha512_transform_arm_ce(uint64_t *s, const unsigned char *chunk) {
    uint64x2_t ab = vld1q_u64(s + 0);
    uint64x2_t cd = vld1q_u64(s + 2);
    uint64x2_t ef = vld1q_u64(s + 4);
    uint64x2_t gh = vld1q_u64(s + 6);
    uint64x2_t ab_orig = ab;
    uint64x2_t cd_orig = cd;
    uint64x2_t ef_orig = ef;
    uint64x2_t gh_orig = gh;
    uint64x2_t w0, w1, w2, w3, w4, w5, w6, w7;
    size_t r;

#if defined(__AARCH64EB__)
#define SECP521R1_SHA512_ARM_LOAD(p_) vreinterpretq_u64_u8(vld1q_u8((const uint8_t *)(p_)))
#else
#define SECP521R1_SHA512_ARM_LOAD(p_) vreinterpretq_u64_u8(vrev64q_u8(vld1q_u8((const uint8_t *)(p_))))
#endif

#define SECP521R1_SHA512_ARM_ROUND(w_, k_off_) do { \
    uint64x2_t wk_ = vaddq_u64((w_), vld1q_u64(secp521r1_sha512_k + (k_off_))); \
    uint64x2_t sum_ = vaddq_u64(gh, vextq_u64(wk_, wk_, 1)); \
    uint64x2_t t1_ = vsha512hq_u64(sum_, vextq_u64(ef, gh, 1), vextq_u64(cd, ef, 1)); \
    uint64x2_t ab_new_ = vsha512h2q_u64(t1_, cd, ab); \
    uint64x2_t ef_new_ = vaddq_u64(cd, t1_); \
    gh = ef; \
    ef = ef_new_; \
    cd = ab; \
    ab = ab_new_; \
} while (0)

#define SECP521R1_SHA512_ARM_SCHED(m0_, m1_, m4_, m5_, m7_) do { \
    (m0_) = vsha512su1q_u64(vsha512su0q_u64((m0_), (m1_)), (m7_), vextq_u64((m4_), (m5_), 1)); \
} while (0)

    w0 = SECP521R1_SHA512_ARM_LOAD(chunk + 0);
    w1 = SECP521R1_SHA512_ARM_LOAD(chunk + 16);
    w2 = SECP521R1_SHA512_ARM_LOAD(chunk + 32);
    w3 = SECP521R1_SHA512_ARM_LOAD(chunk + 48);
    w4 = SECP521R1_SHA512_ARM_LOAD(chunk + 64);
    w5 = SECP521R1_SHA512_ARM_LOAD(chunk + 80);
    w6 = SECP521R1_SHA512_ARM_LOAD(chunk + 96);
    w7 = SECP521R1_SHA512_ARM_LOAD(chunk + 112);

    for (r = 0; r < 64; r += 16) {
        SECP521R1_SHA512_ARM_ROUND(w0, r + 0);  SECP521R1_SHA512_ARM_SCHED(w0, w1, w4, w5, w7);
        SECP521R1_SHA512_ARM_ROUND(w1, r + 2);  SECP521R1_SHA512_ARM_SCHED(w1, w2, w5, w6, w0);
        SECP521R1_SHA512_ARM_ROUND(w2, r + 4);  SECP521R1_SHA512_ARM_SCHED(w2, w3, w6, w7, w1);
        SECP521R1_SHA512_ARM_ROUND(w3, r + 6);  SECP521R1_SHA512_ARM_SCHED(w3, w4, w7, w0, w2);
        SECP521R1_SHA512_ARM_ROUND(w4, r + 8);  SECP521R1_SHA512_ARM_SCHED(w4, w5, w0, w1, w3);
        SECP521R1_SHA512_ARM_ROUND(w5, r + 10); SECP521R1_SHA512_ARM_SCHED(w5, w6, w1, w2, w4);
        SECP521R1_SHA512_ARM_ROUND(w6, r + 12); SECP521R1_SHA512_ARM_SCHED(w6, w7, w2, w3, w5);
        SECP521R1_SHA512_ARM_ROUND(w7, r + 14); SECP521R1_SHA512_ARM_SCHED(w7, w0, w3, w4, w6);
    }

    SECP521R1_SHA512_ARM_ROUND(w0, 64);
    SECP521R1_SHA512_ARM_ROUND(w1, 66);
    SECP521R1_SHA512_ARM_ROUND(w2, 68);
    SECP521R1_SHA512_ARM_ROUND(w3, 70);
    SECP521R1_SHA512_ARM_ROUND(w4, 72);
    SECP521R1_SHA512_ARM_ROUND(w5, 74);
    SECP521R1_SHA512_ARM_ROUND(w6, 76);
    SECP521R1_SHA512_ARM_ROUND(w7, 78);

#undef SECP521R1_SHA512_ARM_LOAD
#undef SECP521R1_SHA512_ARM_ROUND
#undef SECP521R1_SHA512_ARM_SCHED

    vst1q_u64(s + 0, vaddq_u64(ab, ab_orig));
    vst1q_u64(s + 2, vaddq_u64(cd, cd_orig));
    vst1q_u64(s + 4, vaddq_u64(ef, ef_orig));
    vst1q_u64(s + 6, vaddq_u64(gh, gh_orig));
}
#endif

static void secp521r1_sha512_transform(uint64_t *s, const unsigned char *chunk) {
#if defined(SECP521R1_SHA512_ARM_CE)
    secp521r1_sha512_transform_arm_ce(s, chunk);
#else
    secp521r1_sha512_transform_c99(s, chunk);
#endif
}

static void secp521r1_sha512_initialize(secp521r1_sha512 *hash) {
    hash->s[0] = 0x6a09e667f3bcc908ULL;
    hash->s[1] = 0xbb67ae8584caa73bULL;
    hash->s[2] = 0x3c6ef372fe94f82bULL;
    hash->s[3] = 0xa54ff53a5f1d36f1ULL;
    hash->s[4] = 0x510e527fade682d1ULL;
    hash->s[5] = 0x9b05688c2b3e6c1fULL;
    hash->s[6] = 0x1f83d9abfb41bd6bULL;
    hash->s[7] = 0x5be0cd19137e2179ULL;
    hash->bytes_lo = 0;
    hash->bytes_hi = 0;
}

static void secp521r1_sha512_write(secp521r1_sha512 *hash, const unsigned char *data, size_t size) {
    size_t bufsize = (size_t)(hash->bytes_lo & 127ULL);
    uint64_t old_lo = hash->bytes_lo;

    hash->bytes_lo += (uint64_t)size;
    if (hash->bytes_lo < old_lo) {
        hash->bytes_hi++;
    }

    if (bufsize > 0 && bufsize + size >= 128) {
        size_t fill = 128 - bufsize;
        memcpy(hash->buf + bufsize, data, fill);
        secp521r1_sha512_transform(hash->s, hash->buf);
        data += fill;
        size -= fill;
        bufsize = 0;
    }

    while (size >= 128) {
        secp521r1_sha512_transform(hash->s, data);
        data += 128;
        size -= 128;
    }

    if (size > 0) {
        memcpy(hash->buf + bufsize, data, size);
    }
}

static void secp521r1_sha512_finalize(secp521r1_sha512 *hash, unsigned char *out64) {
    static const unsigned char pad[128] = { 0x80 };
    unsigned char sizedesc[16];
    uint64_t bits_lo = hash->bytes_lo << 3;
    uint64_t bits_hi = (hash->bytes_hi << 3) | (hash->bytes_lo >> 61);
    size_t padlen;
    int i;

    secp521r1_write_be64(sizedesc, bits_hi);
    secp521r1_write_be64(sizedesc + 8, bits_lo);

    padlen = (112 - (size_t)(hash->bytes_lo & 127ULL)) & 127;
    if (padlen == 0) {
        padlen = 128;
    }
    secp521r1_sha512_write(hash, pad, padlen);
    secp521r1_sha512_write(hash, sizedesc, 16);

    for (i = 0; i < 8; i++) {
        secp521r1_write_be64(out64 + (size_t)i * 8, hash->s[i]);
    }
}

static void secp521r1_sha512_clear(secp521r1_sha512 *hash) {
    secp521r1_memclear_explicit(hash, sizeof(*hash));
}

/* BIP-340-style tagged hash with SHA-512: SHA512(SHA512(tag) || SHA512(tag) || msg).
 * Because SHA512(tag) || SHA512(tag) is 128 bytes, it fills exactly one SHA-512 block. */
static void secp521r1_sha512_initialize_tagged(secp521r1_sha512 *hash, const unsigned char *tag, size_t taglen) {
    unsigned char buf[64];
    secp521r1_sha512_initialize(hash);
    secp521r1_sha512_write(hash, tag, taglen);
    secp521r1_sha512_finalize(hash, buf);

    secp521r1_sha512_initialize(hash);
    secp521r1_sha512_write(hash, buf, 64);
    secp521r1_sha512_write(hash, buf, 64);
}

static void secp521r1_hmac_sha512_initialize(secp521r1_hmac_sha512 *hash, const unsigned char *key, size_t size) {
    unsigned char rkey[128];
    size_t i;

    if (size <= 128) {
        if (size > 0) {
            memcpy(rkey, key, size);
        }
        memset(rkey + size, 0, 128 - size);
    } else {
        secp521r1_sha512 sha;
        secp521r1_sha512_initialize(&sha);
        secp521r1_sha512_write(&sha, key, size);
        secp521r1_sha512_finalize(&sha, rkey);
        memset(rkey + 64, 0, 64);
        secp521r1_sha512_clear(&sha);
    }

    secp521r1_sha512_initialize(&hash->outer);
    for (i = 0; i < 128; i++) {
        rkey[i] ^= 0x5c;
    }
    secp521r1_sha512_write(&hash->outer, rkey, 128);

    secp521r1_sha512_initialize(&hash->inner);
    for (i = 0; i < 128; i++) {
        rkey[i] ^= 0x5c ^ 0x36;
    }
    secp521r1_sha512_write(&hash->inner, rkey, 128);

    secp521r1_memclear_explicit(rkey, sizeof(rkey));
}

static void secp521r1_hmac_sha512_write(secp521r1_hmac_sha512 *hash, const unsigned char *data, size_t size) {
    secp521r1_sha512_write(&hash->inner, data, size);
}

static void secp521r1_hmac_sha512_finalize(secp521r1_hmac_sha512 *hash, unsigned char *out64) {
    unsigned char temp[64];
    secp521r1_sha512_finalize(&hash->inner, temp);
    secp521r1_sha512_write(&hash->outer, temp, 64);
    secp521r1_sha512_finalize(&hash->outer, out64);
    secp521r1_memclear_explicit(temp, sizeof(temp));
}

static void secp521r1_rfc6979_hmac_sha512_initialize(secp521r1_rfc6979_hmac_sha512 *rng, const unsigned char *key, size_t keylen) {
    secp521r1_hmac_sha512 hmac;
    static const unsigned char zero[1] = { 0x00 };
    static const unsigned char one[1]  = { 0x01 };

    memset(rng->v, 0x01, 64);
    memset(rng->k, 0x00, 64);

    /* Step 3.2.d: K = HMAC_K(V || 0x00 || seed) */
    secp521r1_hmac_sha512_initialize(&hmac, rng->k, 64);
    secp521r1_hmac_sha512_write(&hmac, rng->v, 64);
    secp521r1_hmac_sha512_write(&hmac, zero, 1);
    secp521r1_hmac_sha512_write(&hmac, key, keylen);
    secp521r1_hmac_sha512_finalize(&hmac, rng->k);

    /* Step 3.2.e: V = HMAC_K(V) */
    secp521r1_hmac_sha512_initialize(&hmac, rng->k, 64);
    secp521r1_hmac_sha512_write(&hmac, rng->v, 64);
    secp521r1_hmac_sha512_finalize(&hmac, rng->v);

    /* Step 3.2.f: K = HMAC_K(V || 0x01 || seed) */
    secp521r1_hmac_sha512_initialize(&hmac, rng->k, 64);
    secp521r1_hmac_sha512_write(&hmac, rng->v, 64);
    secp521r1_hmac_sha512_write(&hmac, one, 1);
    secp521r1_hmac_sha512_write(&hmac, key, keylen);
    secp521r1_hmac_sha512_finalize(&hmac, rng->k);

    /* Step 3.2.g: V = HMAC_K(V) */
    secp521r1_hmac_sha512_initialize(&hmac, rng->k, 64);
    secp521r1_hmac_sha512_write(&hmac, rng->v, 64);
    secp521r1_hmac_sha512_finalize(&hmac, rng->v);

    rng->retry = 0;
    secp521r1_memclear_explicit(&hmac, sizeof(hmac));
}

static void secp521r1_rfc6979_hmac_sha512_generate(secp521r1_rfc6979_hmac_sha512 *rng, unsigned char *out, size_t outlen) {
    secp521r1_hmac_sha512 hmac;
    static const unsigned char zero[1] = { 0x00 };

    if (rng->retry) {
        secp521r1_hmac_sha512_initialize(&hmac, rng->k, 64);
        secp521r1_hmac_sha512_write(&hmac, rng->v, 64);
        secp521r1_hmac_sha512_write(&hmac, zero, 1);
        secp521r1_hmac_sha512_finalize(&hmac, rng->k);

        secp521r1_hmac_sha512_initialize(&hmac, rng->k, 64);
        secp521r1_hmac_sha512_write(&hmac, rng->v, 64);
        secp521r1_hmac_sha512_finalize(&hmac, rng->v);
    }

    while (outlen > 0) {
        size_t now = outlen < 64 ? outlen : 64;
        secp521r1_hmac_sha512_initialize(&hmac, rng->k, 64);
        secp521r1_hmac_sha512_write(&hmac, rng->v, 64);
        secp521r1_hmac_sha512_finalize(&hmac, rng->v);
        memcpy(out, rng->v, now);
        out += now;
        outlen -= now;
    }

    rng->retry = 1;
    secp521r1_memclear_explicit(&hmac, sizeof(hmac));
}

static void secp521r1_rfc6979_hmac_sha512_finalize(secp521r1_rfc6979_hmac_sha512 *rng) {
    secp521r1_memclear_explicit(rng, sizeof(*rng));
}

#endif /* SECP521R1_HASH_IMPL_H */
