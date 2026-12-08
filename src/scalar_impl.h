#ifndef SECP521R1_SCALAR_IMPL_H
#define SECP521R1_SCALAR_IMPL_H

#include "modinv64_impl.h"
#include "scalar.h"
#include "spec_generated.h"
#include "util.h"

static const uint64_t SECP521R1_N[9] = { SECP521R1_SPEC_N_LIMBS };
static const uint64_t SECP521R1_N_C[5] = { SECP521R1_SPEC_NC_LIMBS };
static const uint64_t SECP521R1_N_HALF[9] = { SECP521R1_SPEC_NHALF_LIMBS };

/* Constant-time: returns 1 if d[0..8] >= SECP521R1_N[0..8], else 0. */
static int secp521r1_scalar_check_overflow_limbs(const uint64_t d[9]) {
    uint64_t borrow = 0;
    int i;
    for (i = 0; i < 9; i++) {
        uint64_t di = d[i];
        uint64_t ni = SECP521R1_N[i];
        uint64_t diff1 = di - ni;
        uint64_t b1 = (di < ni) ? 1ULL : 0ULL;
        uint64_t diff2 = diff1 - borrow;
        uint64_t b2 = (diff1 < borrow) ? 1ULL : 0ULL;
        (void)diff2;
        borrow = b1 + b2;
    }
    return (int)(1ULL - borrow);
}

/* Constant-time conditional subtraction: if flag != 0, d -= N (assumes d >= N when flag != 0). */
static void secp521r1_scalar_csub_n(uint64_t d[9], int flag) {
    uint64_t mask = secp521r1_ct_mask_u64(flag);
    uint64_t nmask = ~mask;
    uint64_t sub[9];
    uint64_t borrow = 0;
    int i;
    for (i = 0; i < 9; i++) {
        uint64_t di = d[i];
        uint64_t ni = SECP521R1_N[i];
        uint64_t diff1 = di - ni;
        uint64_t b1 = (di < ni) ? 1ULL : 0ULL;
        uint64_t diff2 = diff1 - borrow;
        uint64_t b2 = (diff1 < borrow) ? 1ULL : 0ULL;
        sub[i] = diff2;
        borrow = b1 + b2;
    }
    for (i = 0; i < 9; i++) {
        d[i] = (d[i] & nmask) | (sub[i] & mask);
    }
}

static void secp521r1_scalar_clear(secp521r1_scalar *r) {
    secp521r1_memclear_explicit(r, sizeof(*r));
}

static void secp521r1_scalar_set_int(secp521r1_scalar *r, unsigned int v) {
    int i;
    r->d[0] = (uint64_t)v;
    for (i = 1; i < 9; i++) {
        r->d[i] = 0;
    }
}

static unsigned int secp521r1_scalar_get_bits(const secp521r1_scalar *a, unsigned int offset, unsigned int count) {
    unsigned int limb = offset >> 6;
    unsigned int shift = offset & 63U;
    uint64_t val = 0;
    VERIFY_CHECK(count > 0 && count <= 32);
    if (limb < 9) {
        val = a->d[limb] >> shift;
        if (shift + count > 64 && limb + 1 < 9) {
            val |= a->d[limb + 1] << (64U - shift);
        }
    }
    return (unsigned int)(val & ((1ULL << count) - 1ULL));
}

static unsigned int secp521r1_scalar_get_bits_var(const secp521r1_scalar *a, unsigned int offset, unsigned int count) {
    return secp521r1_scalar_get_bits(a, offset, count);
}

/* Lean-extracted 9x64 scalar reduction, multiplication, and symmetric squaring. */
#define SECP521R1_ARITH_IMPL_SCALAR
#include "arith_generated.h"
#undef SECP521R1_ARITH_IMPL_SCALAR

static void secp521r1_scalar_set_b66(secp521r1_scalar *r, const unsigned char *bin, int *overflow) {
    uint64_t w[9];
    uint64_t hi;
    int ov, i;

    for (i = 0; i < 8; i++) {
        w[i] = secp521r1_read_be64(bin + 2 + (size_t)(7 - i) * 8);
    }
    w[8] = ((uint64_t)bin[0] << 8) | (uint64_t)bin[1];

    hi = w[8] >> 9; /* top 7 bits */
    w[8] &= 0x1ffULL;

    /* Overflow if hi != 0 OR low 521 bits >= N. */
    ov = (hi != 0) | secp521r1_scalar_check_overflow_limbs(w);
    if (overflow != NULL) {
        *overflow = ov;
    }

    /* Reduce: w_lo + hi * c (hi <= 127, so hi * c < 2^266 << n). */
    {
        uint64_t carry = 0;
        for (i = 0; i < 5; i++) {
            secp521r1_uint128 acc = secp521r1_u128_mul(hi, SECP521R1_N_C[i]);
            acc = secp521r1_u128_add_u64(acc, w[i]);
            acc = secp521r1_u128_add_u64(acc, carry);
            w[i] = secp521r1_u128_lo(acc);
            carry = secp521r1_u128_hi(acc);
        }
        for (i = 5; i < 9; i++) {
            uint64_t sum = w[i] + carry;
            carry = (sum < w[i]) ? 1ULL : 0ULL;
            w[i] = sum;
        }
        /* w < 2^521 + 127*c < 2*n. */
        secp521r1_scalar_csub_n(w, secp521r1_scalar_check_overflow_limbs(w));
        secp521r1_scalar_csub_n(w, secp521r1_scalar_check_overflow_limbs(w));
    }

    for (i = 0; i < 9; i++) {
        r->d[i] = w[i];
    }
}

static void secp521r1_scalar_set_b64(secp521r1_scalar *r, const unsigned char *bin) {
    int i;
    for (i = 0; i < 8; i++) {
        r->d[i] = secp521r1_read_be64(bin + (size_t)(7 - i) * 8);
    }
    r->d[8] = 0;
}

static void secp521r1_scalar_set_b128_mod(secp521r1_scalar *r, const unsigned char *bin) {
    uint64_t p[17];
    int i;
    for (i = 0; i < 16; i++) {
        p[i] = secp521r1_read_be64(bin + (size_t)(15 - i) * 8);
    }
    p[16] = 0;
    secp521r1_scalar_reduce_1042(r, p);
}

static int secp521r1_scalar_set_b66_seckey(secp521r1_scalar *r, const unsigned char *bin) {
    secp521r1_scalar zero;
    int overflow = 0;
    int valid;
    secp521r1_scalar_set_int(&zero, 0);
    secp521r1_scalar_set_b66(r, bin, &overflow);
    valid = (!overflow) & (!secp521r1_scalar_is_zero(r));
    secp521r1_scalar_cmov(r, &zero, !valid);
    return valid;
}

static void secp521r1_scalar_get_b66(unsigned char *bin, const secp521r1_scalar *a) {
    int i;
    bin[0] = (unsigned char)(a->d[8] >> 8);
    bin[1] = (unsigned char)(a->d[8] & 0xffU);
    for (i = 0; i < 8; i++) {
        secp521r1_write_be64(bin + 2 + (size_t)(7 - i) * 8, a->d[i]);
    }
}

static int secp521r1_scalar_add(secp521r1_scalar *r, const secp521r1_scalar *a, const secp521r1_scalar *b) {
    uint64_t sum[9];
    uint64_t carry = 0;
    int ov, i;
    for (i = 0; i < 9; i++) {
        uint64_t s1 = a->d[i] + b->d[i];
        uint64_t c1 = (s1 < a->d[i]) ? 1ULL : 0ULL;
        uint64_t s2 = s1 + carry;
        uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
        sum[i] = s2;
        carry = c1 + c2;
    }
    /* Since a, b < n < 2^521, a + b < 2*n < 2^522, so sum fits in 9 limbs (d[8] < 1024). */
    ov = secp521r1_scalar_check_overflow_limbs(sum);
    secp521r1_scalar_csub_n(sum, ov);
    for (i = 0; i < 9; i++) {
        r->d[i] = sum[i];
    }
    return ov;
}

#ifdef SECP521R1_MODINV64_AVAILABLE
/* Exact mirror of Secp521r1.SafeGCD.scalar_to_signed62_exact. */
static void secp521r1_scalar_to_signed62(secp521r1_modinv64_signed62 *r, const secp521r1_scalar *a) {
    const uint64_t M62 = SECP521R1_MODINV64_M62_U;
    r->v[0] = (int64_t)(a->d[0] & M62);
    r->v[1] = (int64_t)(((a->d[0] >> 62) | (a->d[1] << 2))  & M62);
    r->v[2] = (int64_t)(((a->d[1] >> 60) | (a->d[2] << 4))  & M62);
    r->v[3] = (int64_t)(((a->d[2] >> 58) | (a->d[3] << 6))  & M62);
    r->v[4] = (int64_t)(((a->d[3] >> 56) | (a->d[4] << 8))  & M62);
    r->v[5] = (int64_t)(((a->d[4] >> 54) | (a->d[5] << 10)) & M62);
    r->v[6] = (int64_t)(((a->d[5] >> 52) | (a->d[6] << 12)) & M62);
    r->v[7] = (int64_t)(((a->d[6] >> 50) | (a->d[7] << 14)) & M62);
    r->v[8] = (int64_t)((a->d[7] >> 48)  | (a->d[8] << 16));
}

/* Exact mirror of Secp521r1.SafeGCD.signed62_to_scalar_exact. */
static void secp521r1_scalar_from_signed62(secp521r1_scalar *r, const secp521r1_modinv64_signed62 *a) {
    uint64_t v0 = (uint64_t)a->v[0], v1 = (uint64_t)a->v[1], v2 = (uint64_t)a->v[2];
    uint64_t v3 = (uint64_t)a->v[3], v4 = (uint64_t)a->v[4], v5 = (uint64_t)a->v[5];
    uint64_t v6 = (uint64_t)a->v[6], v7 = (uint64_t)a->v[7], v8 = (uint64_t)a->v[8];
    r->d[0] = v0 | (v1 << 62);
    r->d[1] = (v1 >> 2)  | (v2 << 60);
    r->d[2] = (v2 >> 4)  | (v3 << 58);
    r->d[3] = (v3 >> 6)  | (v4 << 56);
    r->d[4] = (v4 >> 8)  | (v5 << 54);
    r->d[5] = (v5 >> 10) | (v6 << 52);
    r->d[6] = (v6 >> 12) | (v7 << 50);
    r->d[7] = (v7 >> 14) | (v8 << 48);
    r->d[8] = v8 >> 16;
}

/* Constant-time inversion mod n via Bernstein-Yang safegcd (modinv64). */
static void secp521r1_scalar_inverse(secp521r1_scalar *r, const secp521r1_scalar *a) {
    secp521r1_modinv64_signed62 s;
    (void)secp521r1_scalar_sqr;
    secp521r1_scalar_to_signed62(&s, a);
    secp521r1_modinv64(&s, &secp521r1_const_modinfo_scalar);
    secp521r1_scalar_from_signed62(r, &s);
    secp521r1_memclear_explicit(&s, sizeof(s));
}

/* Variable-time inversion mod n via Bernstein-Yang safegcd (modinv64_var). */
static void secp521r1_scalar_inverse_var(secp521r1_scalar *r, const secp521r1_scalar *a) {
    secp521r1_modinv64_signed62 s;
    secp521r1_scalar_to_signed62(&s, a);
    secp521r1_modinv64_var(&s, &secp521r1_const_modinfo_scalar);
    secp521r1_scalar_from_signed62(r, &s);
}
#else
/* Constant-time inversion fallback mod n: a^(n - 2) mod n via 4-bit fixed-window exponentiation.
 * n - 2 has 260 leading 1-bits, so we compute a^(2^260 - 1) in 260 squarings + 11 muls,
 * then process the remaining 261 bits (bits 260..0) in 4-bit windows with constant-time table lookup. */
static void secp521r1_scalar_inverse(secp521r1_scalar *r, const secp521r1_scalar *a) {
    static const uint64_t exp_lo[5] = {
        0xbb6fb71e91386407ULL, /* n[0] - 2 */
        0x3bb5c9b8899c47aeULL,
        0x7fcc0148f709a5d0ULL,
        0x51868783bf2f966bULL,
        0x000000000000001aULL  /* bits 260..256 of n-2: 0xfa & 0x1f = 0x1a = 11010b */
    };
    secp521r1_scalar tbl[16];
    secp521r1_scalar x2, x4, x8, x16, x32, x64, x128, x256, acc, t;
    int i, w;

    /* Precompute tbl[k] = a^k for k = 0..15 */
    secp521r1_scalar_set_int(&tbl[0], 1);
    tbl[1] = *a;
    for (i = 2; i < 16; i++) {
        secp521r1_scalar_mul(&tbl[i], &tbl[i - 1], a);
    }

    /* Compute a^(2^260 - 1) (top 260 bits of n-2, bits 520..261 are all 1) */
    secp521r1_scalar_sqr(&t, a);          secp521r1_scalar_mul(&x2, &t, a);        /* 2 ones */
    secp521r1_scalar_sqr(&t, &x2);        secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&x4, &t, &x2);                                            /* 4 ones */
    t = x4; for (i = 0; i < 4; i++) secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&x8, &t, &x4);                                            /* 8 ones */
    t = x8; for (i = 0; i < 8; i++) secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&x16, &t, &x8);                                           /* 16 ones */
    t = x16; for (i = 0; i < 16; i++) secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&x32, &t, &x16);                                          /* 32 ones */
    t = x32; for (i = 0; i < 32; i++) secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&x64, &t, &x32);                                          /* 64 ones */
    t = x64; for (i = 0; i < 64; i++) secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&x128, &t, &x64);                                         /* 128 ones */
    t = x128; for (i = 0; i < 128; i++) secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&x256, &t, &x128);                                        /* 256 ones */
    t = x256; for (i = 0; i < 4; i++) secp521r1_scalar_sqr(&t, &t);
    secp521r1_scalar_mul(&acc, &t, &x4);                                           /* 260 ones */

    /* Bit 260 of n - 2 is 1 (since exp_lo[4] = 0x1a = 11010b -> bit 4 is 1) */
    secp521r1_scalar_sqr(&acc, &acc);
    secp521r1_scalar_mul(&acc, &acc, a);

    /* Remaining 260 bits: bits 259..256 (nibble 64 = 0xa), then nibbles 63..0 */
    {
        unsigned int nib = (unsigned int)(exp_lo[4] & 0xfULL);
        for (i = 0; i < 4; i++) secp521r1_scalar_sqr(&acc, &acc);
        secp521r1_scalar_mul(&acc, &acc, &tbl[nib]);
    }
    for (w = 3; w >= 0; w--) {
        int shift;
        for (shift = 60; shift >= 0; shift -= 4) {
            unsigned int nib = (unsigned int)((exp_lo[w] >> shift) & 0xfULL);
            secp521r1_scalar_sqr(&acc, &acc);
            secp521r1_scalar_sqr(&acc, &acc);
            secp521r1_scalar_sqr(&acc, &acc);
            secp521r1_scalar_sqr(&acc, &acc);
            /* Exponent n-2 is public constant, so direct indexing by nib is constant-time in secret a. */
            secp521r1_scalar_mul(&acc, &acc, &tbl[nib]);
        }
    }

    *r = acc;
    secp521r1_memclear_explicit(tbl, sizeof(tbl));
}

static int secp521r1_scalar_limbs_is_zero(const uint64_t a[9]) {
    return (a[0] | a[1] | a[2] | a[3] | a[4] | a[5] | a[6] | a[7] | a[8]) == 0ULL;
}

static int secp521r1_scalar_limbs_is_one(const uint64_t a[9]) {
    return a[0] == 1ULL && (a[1] | a[2] | a[3] | a[4] | a[5] | a[6] | a[7] | a[8]) == 0ULL;
}

static int secp521r1_scalar_limbs_gte(const uint64_t a[9], const uint64_t b[9]) {
    int i;
    for (i = 8; i >= 0; i--) {
        if (a[i] != b[i]) {
            return a[i] > b[i];
        }
    }
    return 1;
}

static void secp521r1_scalar_limbs_rshift1(uint64_t a[9]) {
    int i;
    for (i = 0; i < 8; i++) {
        a[i] = (a[i] >> 1) | (a[i + 1] << 63);
    }
    a[8] >>= 1;
}

static void secp521r1_scalar_limbs_sub_assign(uint64_t a[9], const uint64_t b[9]) {
    uint64_t borrow = 0;
    int i;
    for (i = 0; i < 9; i++) {
        uint64_t ai = a[i];
        uint64_t bi = b[i];
        uint64_t d1 = ai - bi;
        uint64_t b1 = (ai < bi) ? 1ULL : 0ULL;
        uint64_t d2 = d1 - borrow;
        uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
        a[i] = d2;
        borrow = b1 + b2;
    }
}

/* Exact mirror of Secp521r1.ScalarInvVar.modHalfN: x / 2 mod n (n odd, x < n). */
static void secp521r1_scalar_mod_half_n(uint64_t x[9]) {
    if ((x[0] & 1ULL) != 0ULL) {
        uint64_t carry = 0;
        int i;
        for (i = 0; i < 9; i++) {
            uint64_t s1 = x[i] + SECP521R1_N[i];
            uint64_t c1 = (s1 < x[i]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            x[i] = s2;
            carry = c1 + c2;
        }
    }
    secp521r1_scalar_limbs_rshift1(x);
}

/* Exact mirror of Secp521r1.ScalarInvVar.modSubN: (x - y) mod n (x, y < n). */
static void secp521r1_scalar_mod_sub_n(uint64_t x[9], const uint64_t y[9]) {
    uint64_t borrow = 0;
    int i;
    for (i = 0; i < 9; i++) {
        uint64_t xi = x[i];
        uint64_t yi = y[i];
        uint64_t d1 = xi - yi;
        uint64_t b1 = (xi < yi) ? 1ULL : 0ULL;
        uint64_t d2 = d1 - borrow;
        uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
        x[i] = d2;
        borrow = b1 + b2;
    }
    if (borrow != 0ULL) {
        uint64_t carry = 0;
        for (i = 0; i < 9; i++) {
            uint64_t s1 = x[i] + SECP521R1_N[i];
            uint64_t c1 = (s1 < x[i]) ? 1ULL : 0ULL;
            uint64_t s2 = s1 + carry;
            uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;
            x[i] = s2;
            carry = c1 + c2;
        }
    }
}

/* Variable-time binary extended GCD inversion fallback mod n for public scalars.
 * Exact mirror of kernel-verified Secp521r1.ScalarInvVar.scalarInvVar. */
static void secp521r1_scalar_inverse_var(secp521r1_scalar *r, const secp521r1_scalar *a) {
    uint64_t u[9], v[9], x1[9], x2[9];
    int i;

    if (secp521r1_scalar_is_zero(a)) {
        secp521r1_scalar_set_int(r, 0);
        return;
    }

    for (i = 0; i < 9; i++) {
        u[i] = a->d[i];
        v[i] = SECP521R1_N[i];
        x1[i] = 0;
        x2[i] = 0;
    }
    x1[0] = 1;

    while (!secp521r1_scalar_limbs_is_one(u) && !secp521r1_scalar_limbs_is_one(v)) {
        if (secp521r1_scalar_limbs_is_zero(u) || secp521r1_scalar_limbs_is_zero(v)) {
            secp521r1_scalar_set_int(r, 0);
            return;
        }
        while ((u[0] & 1ULL) == 0ULL) {
            secp521r1_scalar_limbs_rshift1(u);
            secp521r1_scalar_mod_half_n(x1);
        }
        while ((v[0] & 1ULL) == 0ULL) {
            secp521r1_scalar_limbs_rshift1(v);
            secp521r1_scalar_mod_half_n(x2);
        }
        if (secp521r1_scalar_limbs_gte(u, v)) {
            secp521r1_scalar_limbs_sub_assign(u, v);
            secp521r1_scalar_mod_sub_n(x1, x2);
        } else {
            secp521r1_scalar_limbs_sub_assign(v, u);
            secp521r1_scalar_mod_sub_n(x2, x1);
        }
    }

    if (secp521r1_scalar_limbs_is_one(u)) {
        for (i = 0; i < 9; i++) {
            r->d[i] = x1[i];
        }
    } else {
        for (i = 0; i < 9; i++) {
            r->d[i] = x2[i];
        }
    }
}
#endif

static void secp521r1_scalar_negate(secp521r1_scalar *r, const secp521r1_scalar *a) {
    uint64_t nz_mask = ~secp521r1_ct_mask_u64(secp521r1_scalar_is_zero(a));
    uint64_t borrow = 0;
    int i;
    for (i = 0; i < 9; i++) {
        uint64_t ni = SECP521R1_N[i];
        uint64_t ai = a->d[i];
        uint64_t d1 = ni - ai;
        uint64_t b1 = (ni < ai) ? 1ULL : 0ULL;
        uint64_t d2 = d1 - borrow;
        uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
        r->d[i] = d2 & nz_mask;
        borrow = b1 + b2;
    }
}

static int secp521r1_scalar_is_zero(const secp521r1_scalar *a) {
    uint64_t acc = a->d[0] | a->d[1] | a->d[2] | a->d[3] | a->d[4] |
                   a->d[5] | a->d[6] | a->d[7] | a->d[8];
    return (int)(secp521r1_ct_eq_mask_u64(acc, 0) & 1ULL);
}

static int secp521r1_scalar_is_high(const secp521r1_scalar *a) {
    /* High iff a > floor(n/2), i.e., floor(n/2) - a underflows. */
    uint64_t borrow = 0;
    int i;
    for (i = 0; i < 9; i++) {
        uint64_t hi = SECP521R1_N_HALF[i];
        uint64_t ai = a->d[i];
        uint64_t d1 = hi - ai;
        uint64_t b1 = (hi < ai) ? 1ULL : 0ULL;
        uint64_t d2 = d1 - borrow;
        uint64_t b2 = (d1 < borrow) ? 1ULL : 0ULL;
        (void)d2;
        borrow = b1 + b2;
    }
    return (int)borrow;
}

static int secp521r1_scalar_cond_negate(secp521r1_scalar *r, int flag) {
    secp521r1_scalar neg;
    secp521r1_scalar_negate(&neg, r);
    secp521r1_scalar_cmov(r, &neg, flag);
    secp521r1_scalar_clear(&neg);
    return (int)(1LL - (int64_t)(secp521r1_ct_mask_u64(flag) & 2ULL));
}

static SECP521R1_INLINE int secp521r1_scalar_eq(const secp521r1_scalar *a, const secp521r1_scalar *b) {
    uint64_t diff = 0;
    int i;
    for (i = 0; i < 9; i++) {
        diff |= a->d[i] ^ b->d[i];
    }
    return (int)(secp521r1_ct_eq_mask_u64(diff, 0) & 1ULL);
}

static void secp521r1_scalar_cmov(secp521r1_scalar *r, const secp521r1_scalar *a, int flag) {
    uint64_t mask = secp521r1_ct_mask_u64(flag);
    uint64_t nmask = ~mask;
    int i;
    for (i = 0; i < 9; i++) {
        r->d[i] = (r->d[i] & nmask) | (a->d[i] & mask);
    }
}

#endif /* SECP521R1_SCALAR_IMPL_H */
