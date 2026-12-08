#ifndef SECP521R1_SHA256_IMPL_H
#define SECP521R1_SHA256_IMPL_H

#include "sha256.h"
#include "util.h"

#if !defined(SECP521R1_DISABLE_HW_SHA) && defined(__aarch64__) && \
    (defined(__ARM_FEATURE_SHA2) || defined(__ARM_FEATURE_CRYPTO))
#define SECP521R1_SHA256_ARM_CE 1
#include <arm_neon.h>
#elif !defined(SECP521R1_DISABLE_HW_SHA) && (defined(__x86_64__) || defined(_M_X64))
#if defined(__SHA__) && defined(__SSE4_1__)
#define SECP521R1_SHA256_X86_SHANI 1
#define SECP521R1_SHA256_X86_SHANI_STATIC 1
#include <immintrin.h>
#elif defined(__clang__) || (defined(__GNUC__) && (__GNUC__ > 4 || (__GNUC__ == 4 && __GNUC_MINOR__ >= 9)))
#define SECP521R1_SHA256_X86_SHANI 1
#define SECP521R1_SHA256_X86_SHANI_RUNTIME 1
#include <cpuid.h>
#include <immintrin.h>
#endif
#endif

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

static SECP521R1_INLINE void secp521r1_sha256_transform_c99(uint32_t *s, const unsigned char *chunk) {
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

#if defined(SECP521R1_SHA256_ARM_CE)
static void secp521r1_sha256_transform_arm_ce(uint32_t *s, const unsigned char *chunk) {
    uint32x4_t abcd = vld1q_u32(s);
    uint32x4_t efgh = vld1q_u32(s + 4);
    uint32x4_t abcd_orig = abcd;
    uint32x4_t efgh_orig = efgh;
    uint32x4_t m0, m1, m2, m3;

#if defined(__AARCH64EB__)
#define SECP521R1_SHA256_ARM_LOAD(p_) vreinterpretq_u32_u8(vld1q_u8((const uint8_t *)(p_)))
#else
#define SECP521R1_SHA256_ARM_LOAD(p_) vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8((const uint8_t *)(p_))))
#endif

#define SECP521R1_SHA256_ARM_ROUND(m_, k_off_) do { \
    uint32x4_t wk_ = vaddq_u32((m_), vld1q_u32(secp521r1_sha256_k + (k_off_))); \
    uint32x4_t tmp_ = abcd; \
    abcd = vsha256hq_u32(abcd, efgh, wk_); \
    efgh = vsha256h2q_u32(efgh, tmp_, wk_); \
} while (0)

#define SECP521R1_SHA256_ARM_SCHED(a_, b_, c_, d_) do { \
    (a_) = vsha256su1q_u32(vsha256su0q_u32((a_), (b_)), (c_), (d_)); \
} while (0)

    m0 = SECP521R1_SHA256_ARM_LOAD(chunk + 0);
    m1 = SECP521R1_SHA256_ARM_LOAD(chunk + 16);
    m2 = SECP521R1_SHA256_ARM_LOAD(chunk + 32);
    m3 = SECP521R1_SHA256_ARM_LOAD(chunk + 48);

    SECP521R1_SHA256_ARM_ROUND(m0, 0);  SECP521R1_SHA256_ARM_SCHED(m0, m1, m2, m3);
    SECP521R1_SHA256_ARM_ROUND(m1, 4);  SECP521R1_SHA256_ARM_SCHED(m1, m2, m3, m0);
    SECP521R1_SHA256_ARM_ROUND(m2, 8);  SECP521R1_SHA256_ARM_SCHED(m2, m3, m0, m1);
    SECP521R1_SHA256_ARM_ROUND(m3, 12); SECP521R1_SHA256_ARM_SCHED(m3, m0, m1, m2);

    SECP521R1_SHA256_ARM_ROUND(m0, 16); SECP521R1_SHA256_ARM_SCHED(m0, m1, m2, m3);
    SECP521R1_SHA256_ARM_ROUND(m1, 20); SECP521R1_SHA256_ARM_SCHED(m1, m2, m3, m0);
    SECP521R1_SHA256_ARM_ROUND(m2, 24); SECP521R1_SHA256_ARM_SCHED(m2, m3, m0, m1);
    SECP521R1_SHA256_ARM_ROUND(m3, 28); SECP521R1_SHA256_ARM_SCHED(m3, m0, m1, m2);

    SECP521R1_SHA256_ARM_ROUND(m0, 32); SECP521R1_SHA256_ARM_SCHED(m0, m1, m2, m3);
    SECP521R1_SHA256_ARM_ROUND(m1, 36); SECP521R1_SHA256_ARM_SCHED(m1, m2, m3, m0);
    SECP521R1_SHA256_ARM_ROUND(m2, 40); SECP521R1_SHA256_ARM_SCHED(m2, m3, m0, m1);
    SECP521R1_SHA256_ARM_ROUND(m3, 44); SECP521R1_SHA256_ARM_SCHED(m3, m0, m1, m2);

    SECP521R1_SHA256_ARM_ROUND(m0, 48);
    SECP521R1_SHA256_ARM_ROUND(m1, 52);
    SECP521R1_SHA256_ARM_ROUND(m2, 56);
    SECP521R1_SHA256_ARM_ROUND(m3, 60);

#undef SECP521R1_SHA256_ARM_LOAD
#undef SECP521R1_SHA256_ARM_ROUND
#undef SECP521R1_SHA256_ARM_SCHED

    abcd = vaddq_u32(abcd, abcd_orig);
    efgh = vaddq_u32(efgh, efgh_orig);
    vst1q_u32(s, abcd);
    vst1q_u32(s + 4, efgh);
}

/* 2-way interleaved ARMv8 CE compression: keeps all 16 live NEON registers inside
 * the 24 caller-saved AAPCS64 vectors (v0..v7, v16..v31) with zero stack spills.
 * Marked noinline so 4x (2x2) does not merge into a single frame and spill d8..d15. */
#if defined(__GNUC__) || defined(__clang__)
__attribute__((noinline))
#endif
static void secp521r1_sha256_transform_arm_ce_2x(
    uint32_t *s0,
    uint32_t *s1,
    const unsigned char *b0,
    const unsigned char *b1
) {
    uint32x4_t a0 = vld1q_u32(s0);
    uint32x4_t e0 = vld1q_u32(s0 + 4);
    uint32x4_t a1 = vld1q_u32(s1);
    uint32x4_t e1 = vld1q_u32(s1 + 4);
    uint32x4_t a0_orig = a0;
    uint32x4_t e0_orig = e0;
    uint32x4_t a1_orig = a1;
    uint32x4_t e1_orig = e1;
    uint32x4_t m0_0, m1_0, m2_0, m3_0;
    uint32x4_t m0_1, m1_1, m2_1, m3_1;

#if defined(__AARCH64EB__)
#define SECP521R1_SHA256_ARM_LOAD2(p_) vreinterpretq_u32_u8(vld1q_u8((const uint8_t *)(p_)))
#else
#define SECP521R1_SHA256_ARM_LOAD2(p_) vreinterpretq_u32_u8(vrev32q_u8(vld1q_u8((const uint8_t *)(p_))))
#endif

#define SECP521R1_SHA256_ARM_ROUND2(x0_, x1_, k_off_) do { \
    uint32x4_t kv_ = vld1q_u32(secp521r1_sha256_k + (k_off_)); \
    uint32x4_t w0_ = vaddq_u32((x0_), kv_); \
    uint32x4_t w1_ = vaddq_u32((x1_), kv_); \
    uint32x4_t t0_ = a0; \
    uint32x4_t t1_ = a1; \
    a0 = vsha256hq_u32(a0, e0, w0_); \
    e0 = vsha256h2q_u32(e0, t0_, w0_); \
    a1 = vsha256hq_u32(a1, e1, w1_); \
    e1 = vsha256h2q_u32(e1, t1_, w1_); \
} while (0)

#define SECP521R1_SHA256_ARM_SCHED2(u0_, v0_, w0_, z0_, u1_, v1_, w1_, z1_) do { \
    (u0_) = vsha256su1q_u32(vsha256su0q_u32((u0_), (v0_)), (w0_), (z0_)); \
    (u1_) = vsha256su1q_u32(vsha256su0q_u32((u1_), (v1_)), (w1_), (z1_)); \
} while (0)

    m0_0 = SECP521R1_SHA256_ARM_LOAD2(b0 + 0);
    m1_0 = SECP521R1_SHA256_ARM_LOAD2(b0 + 16);
    m2_0 = SECP521R1_SHA256_ARM_LOAD2(b0 + 32);
    m3_0 = SECP521R1_SHA256_ARM_LOAD2(b0 + 48);

    m0_1 = SECP521R1_SHA256_ARM_LOAD2(b1 + 0);
    m1_1 = SECP521R1_SHA256_ARM_LOAD2(b1 + 16);
    m2_1 = SECP521R1_SHA256_ARM_LOAD2(b1 + 32);
    m3_1 = SECP521R1_SHA256_ARM_LOAD2(b1 + 48);

    SECP521R1_SHA256_ARM_ROUND2(m0_0, m0_1, 0);
    SECP521R1_SHA256_ARM_SCHED2(m0_0, m1_0, m2_0, m3_0, m0_1, m1_1, m2_1, m3_1);
    SECP521R1_SHA256_ARM_ROUND2(m1_0, m1_1, 4);
    SECP521R1_SHA256_ARM_SCHED2(m1_0, m2_0, m3_0, m0_0, m1_1, m2_1, m3_1, m0_1);
    SECP521R1_SHA256_ARM_ROUND2(m2_0, m2_1, 8);
    SECP521R1_SHA256_ARM_SCHED2(m2_0, m3_0, m0_0, m1_0, m2_1, m3_1, m0_1, m1_1);
    SECP521R1_SHA256_ARM_ROUND2(m3_0, m3_1, 12);
    SECP521R1_SHA256_ARM_SCHED2(m3_0, m0_0, m1_0, m2_0, m3_1, m0_1, m1_1, m2_1);

    SECP521R1_SHA256_ARM_ROUND2(m0_0, m0_1, 16);
    SECP521R1_SHA256_ARM_SCHED2(m0_0, m1_0, m2_0, m3_0, m0_1, m1_1, m2_1, m3_1);
    SECP521R1_SHA256_ARM_ROUND2(m1_0, m1_1, 20);
    SECP521R1_SHA256_ARM_SCHED2(m1_0, m2_0, m3_0, m0_0, m1_1, m2_1, m3_1, m0_1);
    SECP521R1_SHA256_ARM_ROUND2(m2_0, m2_1, 24);
    SECP521R1_SHA256_ARM_SCHED2(m2_0, m3_0, m0_0, m1_0, m2_1, m3_1, m0_1, m1_1);
    SECP521R1_SHA256_ARM_ROUND2(m3_0, m3_1, 28);
    SECP521R1_SHA256_ARM_SCHED2(m3_0, m0_0, m1_0, m2_0, m3_1, m0_1, m1_1, m2_1);

    SECP521R1_SHA256_ARM_ROUND2(m0_0, m0_1, 32);
    SECP521R1_SHA256_ARM_SCHED2(m0_0, m1_0, m2_0, m3_0, m0_1, m1_1, m2_1, m3_1);
    SECP521R1_SHA256_ARM_ROUND2(m1_0, m1_1, 36);
    SECP521R1_SHA256_ARM_SCHED2(m1_0, m2_0, m3_0, m0_0, m1_1, m2_1, m3_1, m0_1);
    SECP521R1_SHA256_ARM_ROUND2(m2_0, m2_1, 40);
    SECP521R1_SHA256_ARM_SCHED2(m2_0, m3_0, m0_0, m1_0, m2_1, m3_1, m0_1, m1_1);
    SECP521R1_SHA256_ARM_ROUND2(m3_0, m3_1, 44);
    SECP521R1_SHA256_ARM_SCHED2(m3_0, m0_0, m1_0, m2_0, m3_1, m0_1, m1_1, m2_1);

    SECP521R1_SHA256_ARM_ROUND2(m0_0, m0_1, 48);
    SECP521R1_SHA256_ARM_ROUND2(m1_0, m1_1, 52);
    SECP521R1_SHA256_ARM_ROUND2(m2_0, m2_1, 56);
    SECP521R1_SHA256_ARM_ROUND2(m3_0, m3_1, 60);

#undef SECP521R1_SHA256_ARM_LOAD2
#undef SECP521R1_SHA256_ARM_ROUND2
#undef SECP521R1_SHA256_ARM_SCHED2

    vst1q_u32(s0, vaddq_u32(a0, a0_orig));
    vst1q_u32(s0 + 4, vaddq_u32(e0, e0_orig));
    vst1q_u32(s1, vaddq_u32(a1, a1_orig));
    vst1q_u32(s1 + 4, vaddq_u32(e1, e1_orig));
}
#endif

#if defined(SECP521R1_SHA256_X86_SHANI)
#if defined(SECP521R1_SHA256_X86_SHANI_RUNTIME)
__attribute__((target("sha,sse4.1")))
#endif
static void secp521r1_sha256_transform_x86_shani(uint32_t *s, const unsigned char *chunk) {
    __m128i tmp0 = _mm_loadu_si128((const __m128i *)(const void *)s);
    __m128i tmp1 = _mm_loadu_si128((const __m128i *)(const void *)(s + 4));
    __m128i shuf_mask = _mm_set_epi64x(0x0c0d0e0f08090a0bLL, 0x0405060700010203LL);
    __m128i abef, cdgh, abef_save, cdgh_save;
    __m128i msg0, msg1, msg2, msg3;

    /* Arrange state lanes for SHA256RNDS2: abef = [A, B, E, F], cdgh = [C, D, G, H] (MSB to LSB). */
    tmp0 = _mm_shuffle_epi32(tmp0, 0x1B);
    tmp1 = _mm_shuffle_epi32(tmp1, 0x1B);
    abef = _mm_unpackhi_epi64(tmp1, tmp0);
    cdgh = _mm_unpacklo_epi64(tmp1, tmp0);
    abef_save = abef;
    cdgh_save = cdgh;

    msg0 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(const void *)(chunk + 0)), shuf_mask);
    msg1 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(const void *)(chunk + 16)), shuf_mask);
    msg2 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(const void *)(chunk + 32)), shuf_mask);
    msg3 = _mm_shuffle_epi8(_mm_loadu_si128((const __m128i *)(const void *)(chunk + 48)), shuf_mask);

#define SECP521R1_SHA256_SHANI_ROUND(m_, k_off_) do { \
    __m128i wk_ = _mm_add_epi32((m_), _mm_loadu_si128((const __m128i *)(const void *)(secp521r1_sha256_k + (k_off_)))); \
    cdgh = _mm_sha256rnds2_epu32(cdgh, abef, wk_); \
    wk_ = _mm_shuffle_epi32(wk_, 0x0E); \
    abef = _mm_sha256rnds2_epu32(abef, cdgh, wk_); \
} while (0)

#define SECP521R1_SHA256_SHANI_SCHED(a_, b_, c_, d_) do { \
    __m128i t_ = _mm_sha256msg1_epu32((a_), (b_)); \
    t_ = _mm_add_epi32(t_, _mm_alignr_epi8((d_), (c_), 4)); \
    (a_) = _mm_sha256msg2_epu32(t_, (d_)); \
} while (0)

    SECP521R1_SHA256_SHANI_ROUND(msg0, 0);  SECP521R1_SHA256_SHANI_SCHED(msg0, msg1, msg2, msg3);
    SECP521R1_SHA256_SHANI_ROUND(msg1, 4);  SECP521R1_SHA256_SHANI_SCHED(msg1, msg2, msg3, msg0);
    SECP521R1_SHA256_SHANI_ROUND(msg2, 8);  SECP521R1_SHA256_SHANI_SCHED(msg2, msg3, msg0, msg1);
    SECP521R1_SHA256_SHANI_ROUND(msg3, 12); SECP521R1_SHA256_SHANI_SCHED(msg3, msg0, msg1, msg2);

    SECP521R1_SHA256_SHANI_ROUND(msg0, 16); SECP521R1_SHA256_SHANI_SCHED(msg0, msg1, msg2, msg3);
    SECP521R1_SHA256_SHANI_ROUND(msg1, 20); SECP521R1_SHA256_SHANI_SCHED(msg1, msg2, msg3, msg0);
    SECP521R1_SHA256_SHANI_ROUND(msg2, 24); SECP521R1_SHA256_SHANI_SCHED(msg2, msg3, msg0, msg1);
    SECP521R1_SHA256_SHANI_ROUND(msg3, 28); SECP521R1_SHA256_SHANI_SCHED(msg3, msg0, msg1, msg2);

    SECP521R1_SHA256_SHANI_ROUND(msg0, 32); SECP521R1_SHA256_SHANI_SCHED(msg0, msg1, msg2, msg3);
    SECP521R1_SHA256_SHANI_ROUND(msg1, 36); SECP521R1_SHA256_SHANI_SCHED(msg1, msg2, msg3, msg0);
    SECP521R1_SHA256_SHANI_ROUND(msg2, 40); SECP521R1_SHA256_SHANI_SCHED(msg2, msg3, msg0, msg1);
    SECP521R1_SHA256_SHANI_ROUND(msg3, 44); SECP521R1_SHA256_SHANI_SCHED(msg3, msg0, msg1, msg2);

    SECP521R1_SHA256_SHANI_ROUND(msg0, 48);
    SECP521R1_SHA256_SHANI_ROUND(msg1, 52);
    SECP521R1_SHA256_SHANI_ROUND(msg2, 56);
    SECP521R1_SHA256_SHANI_ROUND(msg3, 60);

#undef SECP521R1_SHA256_SHANI_ROUND
#undef SECP521R1_SHA256_SHANI_SCHED

    abef = _mm_add_epi32(abef, abef_save);
    cdgh = _mm_add_epi32(cdgh, cdgh_save);
    tmp0 = _mm_shuffle_epi32(_mm_unpackhi_epi64(cdgh, abef), 0x1B);
    tmp1 = _mm_shuffle_epi32(_mm_unpacklo_epi64(cdgh, abef), 0x1B);
    _mm_storeu_si128((__m128i *)(void *)s, tmp0);
    _mm_storeu_si128((__m128i *)(void *)(s + 4), tmp1);
}

#if defined(SECP521R1_SHA256_X86_SHANI_RUNTIME)
static int secp521r1_sha256_x86_has_shani(void) {
    static int cached = 0;
#if defined(__ATOMIC_RELAXED)
    int flag = __atomic_load_n(&cached, __ATOMIC_RELAXED);
#else
    int flag = cached;
#endif
    if (SECP521R1_EXPECT(flag == 0, 0)) {
        unsigned int eax = 0, ebx = 0, ecx = 0, edx = 0;
        int supported = 0;
        if (__get_cpuid_max(0, NULL) >= 7U) {
            __cpuid(1, eax, ebx, ecx, edx);
            if ((ecx & (1U << 9)) != 0 && (ecx & (1U << 19)) != 0) {
                __cpuid_count(7, 0, eax, ebx, ecx, edx);
                if ((ebx & (1U << 29)) != 0) {
                    supported = 1;
                }
            }
        }
        flag = supported ? 1 : -1;
#if defined(__ATOMIC_RELAXED)
        __atomic_store_n(&cached, flag, __ATOMIC_RELAXED);
#else
        cached = flag;
#endif
    }
    return flag > 0;
}
#endif
#endif

static void secp521r1_sha256_transform(uint32_t *s, const unsigned char *chunk) {
#if defined(SECP521R1_SHA256_ARM_CE)
    secp521r1_sha256_transform_arm_ce(s, chunk);
#elif defined(SECP521R1_SHA256_X86_SHANI_STATIC)
    secp521r1_sha256_transform_x86_shani(s, chunk);
#elif defined(SECP521R1_SHA256_X86_SHANI_RUNTIME)
    if (secp521r1_sha256_x86_has_shani()) {
        secp521r1_sha256_transform_x86_shani(s, chunk);
    } else {
        secp521r1_sha256_transform_c99(s, chunk);
    }
#else
    secp521r1_sha256_transform_c99(s, chunk);
#endif
}

static SECP521R1_INLINE void secp521r1_sha256_transform_2x(uint32_t s[2][8], unsigned char blk[2][64]) {
#if defined(SECP521R1_SHA256_ARM_CE)
    secp521r1_sha256_transform_arm_ce_2x(s[0], s[1], blk[0], blk[1]);
#elif defined(SECP521R1_SHA256_X86_SHANI_STATIC)
    secp521r1_sha256_transform_x86_shani(s[0], blk[0]);
    secp521r1_sha256_transform_x86_shani(s[1], blk[1]);
#elif defined(SECP521R1_SHA256_X86_SHANI_RUNTIME)
    if (secp521r1_sha256_x86_has_shani()) {
        secp521r1_sha256_transform_x86_shani(s[0], blk[0]);
        secp521r1_sha256_transform_x86_shani(s[1], blk[1]);
    } else {
        secp521r1_sha256_transform_c99(s[0], blk[0]);
        secp521r1_sha256_transform_c99(s[1], blk[1]);
    }
#else
    secp521r1_sha256_transform_c99(s[0], blk[0]);
    secp521r1_sha256_transform_c99(s[1], blk[1]);
#endif
}

static SECP521R1_INLINE void secp521r1_sha256_transform_4x(uint32_t s[4][8], unsigned char blk[4][64]) {
#if defined(SECP521R1_SHA256_ARM_CE)
    secp521r1_sha256_transform_arm_ce_2x(s[0], s[1], blk[0], blk[1]);
    secp521r1_sha256_transform_arm_ce_2x(s[2], s[3], blk[2], blk[3]);
#elif defined(SECP521R1_SHA256_X86_SHANI_STATIC)
    int k;
    for (k = 0; k < 4; k++) {
        secp521r1_sha256_transform_x86_shani(s[k], blk[k]);
    }
#elif defined(SECP521R1_SHA256_X86_SHANI_RUNTIME)
    int k;
    if (secp521r1_sha256_x86_has_shani()) {
        for (k = 0; k < 4; k++) {
            secp521r1_sha256_transform_x86_shani(s[k], blk[k]);
        }
    } else {
        for (k = 0; k < 4; k++) {
            secp521r1_sha256_transform_c99(s[k], blk[k]);
        }
    }
#else
    int k;
    for (k = 0; k < 4; k++) {
        secp521r1_sha256_transform_c99(s[k], blk[k]);
    }
#endif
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
