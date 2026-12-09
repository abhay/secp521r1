#ifndef SECP521R1_UTIL_H
#define SECP521R1_UTIL_H

#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) && (__GNUC__ >= 3)
#define SECP521R1_GNUC_EXT __extension__
#else
#define SECP521R1_GNUC_EXT
#endif

#if defined(__STDC_VERSION__) && __STDC_VERSION__ >= 199901L
#define SECP521R1_INLINE inline
#elif defined(_MSC_VER)
#define SECP521R1_INLINE __inline
#elif defined(__GNUC__)
#define SECP521R1_INLINE __inline__
#else
#define SECP521R1_INLINE
#endif

#if defined(__GNUC__) || defined(__clang__)
#define SECP521R1_EXPECT(x, c) __builtin_expect((x), (c))
#else
#define SECP521R1_EXPECT(x, c) (x)
#endif

#ifdef VALGRIND
#include <valgrind/memcheck.h>
#define SECP521R1_VALGRIND_DECLASSIFY(p, len) ((void)(SECP521R1_GNUC_EXT VALGRIND_MAKE_MEM_DEFINED((p), (len))))
#define SECP521R1_DECLASSIFY(ctx, p, len) do { \
    if ((ctx)->declassify) { \
        SECP521R1_VALGRIND_DECLASSIFY((p), (len)); \
    } \
} while (0)
#else
#define SECP521R1_VALGRIND_DECLASSIFY(p, len) ((void)(p), (void)(len))
#define SECP521R1_DECLASSIFY(ctx, p, len) ((void)(ctx), (void)(p), (void)(len))
#endif

typedef struct {
    void (*fn)(const char *text, void *data);
    const void *data;
} secp521r1_callback;

static SECP521R1_INLINE void secp521r1_callback_call(const secp521r1_callback *const cb, const char *const text) {
    cb->fn(text, (void *)(uintptr_t)cb->data);
}

#define ARG_CHECK(cond) do { \
    if (SECP521R1_EXPECT(!(cond), 0)) { \
        secp521r1_callback_call(&ctx->illegal_callback, #cond); \
        return 0; \
    } \
} while (0)

#define ARG_CHECK_VOID(cond) do { \
    if (SECP521R1_EXPECT(!(cond), 0)) { \
        secp521r1_callback_call(&ctx->illegal_callback, #cond); \
        return; \
    } \
} while (0)

#define ARG_CHECK_NO_RETURN(cond) do { \
    if (SECP521R1_EXPECT(!(cond), 0)) { \
        secp521r1_callback_call(&ctx->illegal_callback, #cond); \
    } \
} while (0)

#ifdef VERIFY
#include <stdio.h>
#define VERIFY_CHECK(cond) do { \
    if (SECP521R1_EXPECT(!(cond), 0)) { \
        fprintf(stderr, "%s:%d: verification failed: %s\n", __FILE__, __LINE__, #cond); \
        abort(); \
    } \
} while (0)
#else
#define VERIFY_CHECK(cond) do { (void)(cond); } while (0)
#endif

/* Constant-time memory zeroization immune to dead-store elimination. */
static SECP521R1_INLINE void secp521r1_memclear_explicit(void *ptr, size_t len) {
    volatile unsigned char *p = (volatile unsigned char *)ptr;
    while (len--) {
        *p++ = 0;
    }
}

/* Constant-time byte comparison: returns 1 if equal, 0 otherwise. */
static SECP521R1_INLINE int secp521r1_memcmp_ct(const void *s1, const void *s2, size_t n) {
    const unsigned char *p1 = (const unsigned char *)s1;
    const unsigned char *p2 = (const unsigned char *)s2;
    unsigned char diff = 0;
    size_t i;
    for (i = 0; i < n; i++) {
        diff |= (unsigned char)(p1[i] ^ p2[i]);
    }
    return (int)(((unsigned int)diff - 1U) >> 31);
}

/* Constant-time buffer zero check: returns 1 if all bytes are zero, 0 otherwise. */
static SECP521R1_INLINE int secp521r1_is_zero_ct(const unsigned char *buf, size_t n) {
    unsigned char acc = 0;
    size_t i;
    for (i = 0; i < n; i++) {
        acc |= buf[i];
    }
    return (int)(((unsigned int)acc - 1U) >> 31);
}

/* Compiler optimization barrier preventing constant-time masks from being
 * lowered into secret-dependent branches or cmovs. */
static SECP521R1_INLINE uint64_t secp521r1_ct_barrier_u64(uint64_t a) {
#if defined(__GNUC__) || defined(__clang__)
    __asm__("" : "+r"(a));
#endif
    return a;
}

/* Constant-time unsigned less-than: returns 1ULL if a < b, else 0ULL (zero comparisons/branches). */
static SECP521R1_INLINE uint64_t secp521r1_ct_lt_u64(uint64_t a, uint64_t b) {
    return (a ^ ((a ^ b) | ((a - b) ^ b))) >> 63;
}

/* Constant-time equality mask for uint64_t: returns ~0ULL if a == b, else 0ULL. */
static SECP521R1_INLINE uint64_t secp521r1_ct_eq_mask_u64(uint64_t a, uint64_t b) {
    uint64_t d = a ^ b;
    /* Collapse d into bit 63: 0 iff d == 0. */
    uint64_t nz = (d | (uint64_t)(0ULL - d)) >> 63;
    return secp521r1_ct_barrier_u64((uint64_t)(nz - 1ULL));
}

/* Constant-time mask from boolean flag (0 or nonzero): returns ~0ULL if flag != 0, else 0ULL. */
static SECP521R1_INLINE uint64_t secp521r1_ct_mask_u64(int flag) {
    uint64_t v = (uint64_t)(unsigned int)flag;
    uint64_t nz = (v | (uint64_t)(0ULL - v)) >> 63;
    return secp521r1_ct_barrier_u64((uint64_t)(0ULL - nz));
}

/* Constant-time conditional byte copy: if flag != 0, dst[0..n-1] = src[0..n-1]. */
static SECP521R1_INLINE void secp521r1_cmov_bytes(unsigned char *dst, const unsigned char *src, size_t n, int flag) {
    unsigned char mask = (unsigned char)secp521r1_ct_mask_u64(flag);
    size_t i;
    for (i = 0; i < n; i++) {
        dst[i] = (unsigned char)((dst[i] & (unsigned char)(~mask)) | (src[i] & mask));
    }
}

/* Big-endian read/write helpers. */
static SECP521R1_INLINE uint32_t secp521r1_read_be32(const unsigned char *p) {
    return ((uint32_t)p[0] << 24) |
           ((uint32_t)p[1] << 16) |
           ((uint32_t)p[2] << 8)  |
           ((uint32_t)p[3]);
}

static SECP521R1_INLINE void secp521r1_write_be32(unsigned char *p, uint32_t x) {
    p[0] = (unsigned char)(x >> 24);
    p[1] = (unsigned char)(x >> 16);
    p[2] = (unsigned char)(x >> 8);
    p[3] = (unsigned char)(x);
}

static SECP521R1_INLINE uint64_t secp521r1_read_be64(const unsigned char *p) {
    return ((uint64_t)p[0] << 56) |
           ((uint64_t)p[1] << 48) |
           ((uint64_t)p[2] << 40) |
           ((uint64_t)p[3] << 32) |
           ((uint64_t)p[4] << 24) |
           ((uint64_t)p[5] << 16) |
           ((uint64_t)p[6] << 8)  |
           ((uint64_t)p[7]);
}

static SECP521R1_INLINE void secp521r1_write_be64(unsigned char *p, uint64_t x) {
    p[0] = (unsigned char)(x >> 56);
    p[1] = (unsigned char)(x >> 48);
    p[2] = (unsigned char)(x >> 40);
    p[3] = (unsigned char)(x >> 32);
    p[4] = (unsigned char)(x >> 24);
    p[5] = (unsigned char)(x >> 16);
    p[6] = (unsigned char)(x >> 8);
    p[7] = (unsigned char)(x);
}

/* Portable 128-bit unsigned integer arithmetic for field and scalar operations. */
#if defined(__SIZEOF_INT128__) && !defined(SECP521R1_NO_INT128)
SECP521R1_GNUC_EXT typedef unsigned __int128 secp521r1_uint128;

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_from_u64(uint64_t x) {
    return (secp521r1_uint128)x;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_mul(uint64_t a, uint64_t b) {
    return (secp521r1_uint128)a * (secp521r1_uint128)b;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_add(secp521r1_uint128 a, secp521r1_uint128 b) {
    return a + b;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_add_u64(secp521r1_uint128 a, uint64_t b) {
    return a + (secp521r1_uint128)b;
}

static SECP521R1_INLINE uint64_t secp521r1_u128_lo(secp521r1_uint128 a) {
    return (uint64_t)a;
}

static SECP521R1_INLINE uint64_t secp521r1_u128_hi(secp521r1_uint128 a) {
    return (uint64_t)(a >> 64);
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_rshift(secp521r1_uint128 a, unsigned int shift) {
    return a >> shift;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_lshift1(secp521r1_uint128 a) {
    return a << 1;
}
#else
typedef struct {
    uint64_t lo;
    uint64_t hi;
} secp521r1_uint128;

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_from_u64(uint64_t x) {
    secp521r1_uint128 r;
    r.lo = x;
    r.hi = 0;
    return r;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_mul(uint64_t a, uint64_t b) {
    uint64_t a0 = a & 0xffffffffULL;
    uint64_t a1 = a >> 32;
    uint64_t b0 = b & 0xffffffffULL;
    uint64_t b1 = b >> 32;
    uint64_t p00 = a0 * b0;
    uint64_t p01 = a0 * b1;
    uint64_t p10 = a1 * b0;
    uint64_t p11 = a1 * b1;
    uint64_t mid = (p00 >> 32) + (p01 & 0xffffffffULL) + (p10 & 0xffffffffULL);
    secp521r1_uint128 r;
    r.lo = (p00 & 0xffffffffULL) | (mid << 32);
    r.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
    return r;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_add(secp521r1_uint128 a, secp521r1_uint128 b) {
    secp521r1_uint128 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + secp521r1_ct_lt_u64(r.lo, a.lo);
    return r;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_add_u64(secp521r1_uint128 a, uint64_t b) {
    secp521r1_uint128 r;
    r.lo = a.lo + b;
    r.hi = a.hi + secp521r1_ct_lt_u64(r.lo, a.lo);
    return r;
}

static SECP521R1_INLINE uint64_t secp521r1_u128_lo(secp521r1_uint128 a) {
    return a.lo;
}

static SECP521R1_INLINE uint64_t secp521r1_u128_hi(secp521r1_uint128 a) {
    return a.hi;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_rshift(secp521r1_uint128 a, unsigned int shift) {
    secp521r1_uint128 r;
    if (shift == 0) {
        return a;
    } else if (shift < 64) {
        r.lo = (a.lo >> shift) | (a.hi << (64 - shift));
        r.hi = a.hi >> shift;
    } else if (shift < 128) {
        r.lo = a.hi >> (shift - 64);
        r.hi = 0;
    } else {
        r.lo = 0;
        r.hi = 0;
    }
    return r;
}

static SECP521R1_INLINE secp521r1_uint128 secp521r1_u128_lshift1(secp521r1_uint128 a) {
    secp521r1_uint128 r;
    r.hi = (a.hi << 1) | (a.lo >> 63);
    r.lo = a.lo << 1;
    return r;
}
#endif

/* Constant-time 64-bit add-with-carry: *out = (a + b + carry) mod 2^64, returns new carry in {0, 1}. */
static SECP521R1_INLINE uint64_t secp521r1_add_carry_u64(uint64_t a, uint64_t b, uint64_t carry, uint64_t *out) {
#if defined(__SIZEOF_INT128__) && !defined(SECP521R1_NO_INT128)
    secp521r1_uint128 sum = (secp521r1_uint128)a + (secp521r1_uint128)b + (secp521r1_uint128)carry;
    *out = (uint64_t)sum;
    return secp521r1_ct_barrier_u64((uint64_t)(sum >> 64));
#else
    uint64_t t1 = a + b;
    uint64_t c1 = secp521r1_ct_lt_u64(t1, a);
    uint64_t t2 = t1 + carry;
    uint64_t c2 = secp521r1_ct_lt_u64(t2, t1);
    *out = t2;
    return secp521r1_ct_barrier_u64(c1 + c2);
#endif
}

/* Constant-time 64-bit sub-with-borrow: *out = (a - b - borrow) mod 2^64, returns new borrow in {0, 1}. */
static SECP521R1_INLINE uint64_t secp521r1_sub_borrow_u64(uint64_t a, uint64_t b, uint64_t borrow, uint64_t *out) {
#if defined(__SIZEOF_INT128__) && !defined(SECP521R1_NO_INT128)
    secp521r1_uint128 diff = (secp521r1_uint128)a - (secp521r1_uint128)b - (secp521r1_uint128)borrow;
    *out = (uint64_t)diff;
    return secp521r1_ct_barrier_u64((uint64_t)(0ULL - (uint64_t)(diff >> 64)));
#else
    uint64_t t1 = a - b;
    uint64_t b1 = secp521r1_ct_lt_u64(a, b);
    uint64_t t2 = t1 - borrow;
    uint64_t b2 = secp521r1_ct_lt_u64(t1, borrow);
    *out = t2;
    return secp521r1_ct_barrier_u64(b1 + b2);
#endif
}

#endif /* SECP521R1_UTIL_H */
