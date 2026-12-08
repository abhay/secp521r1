#ifndef SECP521R1_FIELD_IMPL_H
#define SECP521R1_FIELD_IMPL_H

#include "field.h"
#include "modinv64_impl.h"
#include "util.h"

#define SECP521R1_FE_MASK58 0x03ffffffffffffffULL
#define SECP521R1_FE_MASK57 0x01ffffffffffffffULL

/* Lean-extracted 9x58 weak normalization, multiplication, and symmetric squaring. */
#define SECP521R1_ARITH_IMPL_FIELD
#include "arith_generated.h"
#undef SECP521R1_ARITH_IMPL_FIELD

static void secp521r1_fe_normalize(secp521r1_fe *r) {
    uint64_t t0, t1, t2, t3, t4, t5, t6, t7, t8;
    uint64_t c, eq_p, mask;

    /* First full carry pass + wrap. */
    secp521r1_fe_normalize_weak(r);

    /* Second full carry pass ensures value is in [0, 2^521 - 1]. */
    t0 = r->n[0]; t1 = r->n[1]; t2 = r->n[2];
    t3 = r->n[3]; t4 = r->n[4]; t5 = r->n[5];
    t6 = r->n[6]; t7 = r->n[7]; t8 = r->n[8];

    t1 += (t0 >> 58); t0 &= SECP521R1_FE_MASK58;
    t2 += (t1 >> 58); t1 &= SECP521R1_FE_MASK58;
    t3 += (t2 >> 58); t2 &= SECP521R1_FE_MASK58;
    t4 += (t3 >> 58); t3 &= SECP521R1_FE_MASK58;
    t5 += (t4 >> 58); t4 &= SECP521R1_FE_MASK58;
    t6 += (t5 >> 58); t5 &= SECP521R1_FE_MASK58;
    t7 += (t6 >> 58); t6 &= SECP521R1_FE_MASK58;
    t8 += (t7 >> 58); t7 &= SECP521R1_FE_MASK58;
    c = t8 >> 57;
    t8 &= SECP521R1_FE_MASK57;
    t0 += c;
    t1 += (t0 >> 58); t0 &= SECP521R1_FE_MASK58;
    t2 += (t1 >> 58); t1 &= SECP521R1_FE_MASK58;
    t3 += (t2 >> 58); t2 &= SECP521R1_FE_MASK58;
    t4 += (t3 >> 58); t3 &= SECP521R1_FE_MASK58;
    t5 += (t4 >> 58); t4 &= SECP521R1_FE_MASK58;
    t6 += (t5 >> 58); t5 &= SECP521R1_FE_MASK58;
    t7 += (t6 >> 58); t6 &= SECP521R1_FE_MASK58;
    t8 += (t7 >> 58); t7 &= SECP521R1_FE_MASK58;

    /* Now value is in [0, 2^521 - 1]. Only value == p (all-ones) needs reduction to 0. */
    eq_p = secp521r1_ct_eq_mask_u64(t0 & t1 & t2 & t3 & t4 & t5 & t6 & t7, SECP521R1_FE_MASK58)
         & secp521r1_ct_eq_mask_u64(t8, SECP521R1_FE_MASK57);
    mask = ~eq_p;

    r->n[0] = t0 & mask;
    r->n[1] = t1 & mask;
    r->n[2] = t2 & mask;
    r->n[3] = t3 & mask;
    r->n[4] = t4 & mask;
    r->n[5] = t5 & mask;
    r->n[6] = t6 & mask;
    r->n[7] = t7 & mask;
    r->n[8] = t8 & mask;
}

static void secp521r1_fe_set_int(secp521r1_fe *r, int a) {
    int i;
    VERIFY_CHECK(a >= 0);
    r->n[0] = (uint64_t)a;
    for (i = 1; i < 9; i++) {
        r->n[i] = 0;
    }
}

static int secp521r1_fe_is_zero(const secp521r1_fe *a) {
    secp521r1_fe t = *a;
    uint64_t acc;
    secp521r1_fe_normalize(&t);
    acc = t.n[0] | t.n[1] | t.n[2] | t.n[3] | t.n[4] | t.n[5] | t.n[6] | t.n[7] | t.n[8];
    return (int)(secp521r1_ct_eq_mask_u64(acc, 0) & 1ULL);
}

static int secp521r1_fe_is_odd(const secp521r1_fe *a) {
    secp521r1_fe t = *a;
    secp521r1_fe_normalize(&t);
    return (int)(t.n[0] & 1ULL);
}

static int secp521r1_fe_equal(const secp521r1_fe *a, const secp521r1_fe *b) {
    secp521r1_fe ta = *a;
    secp521r1_fe tb = *b;
    uint64_t diff = 0;
    int i;
    secp521r1_fe_normalize(&ta);
    secp521r1_fe_normalize(&tb);
    for (i = 0; i < 9; i++) {
        diff |= ta.n[i] ^ tb.n[i];
    }
    return (int)(secp521r1_ct_eq_mask_u64(diff, 0) & 1ULL);
}

static int secp521r1_fe_cmp_var(const secp521r1_fe *a, const secp521r1_fe *b) {
    secp521r1_fe ta = *a;
    secp521r1_fe tb = *b;
    int i;
    secp521r1_fe_normalize(&ta);
    secp521r1_fe_normalize(&tb);
    for (i = 8; i >= 0; i--) {
        if (ta.n[i] > tb.n[i]) return 1;
        if (ta.n[i] < tb.n[i]) return -1;
    }
    return 0;
}

static void secp521r1_fe_unpack_b66(secp521r1_fe *r, const unsigned char *a, uint64_t *hi_out) {
    uint64_t w[9];
    int i;
    for (i = 0; i < 8; i++) {
        w[i] = secp521r1_read_be64(a + 2 + (size_t)(7 - i) * 8);
    }
    w[8] = ((uint64_t)a[0] << 8) | (uint64_t)a[1];

    r->n[0] = w[0] & SECP521R1_FE_MASK58;
    r->n[1] = ((w[0] >> 58) | (w[1] << 6)) & SECP521R1_FE_MASK58;
    r->n[2] = ((w[1] >> 52) | (w[2] << 12)) & SECP521R1_FE_MASK58;
    r->n[3] = ((w[2] >> 46) | (w[3] << 18)) & SECP521R1_FE_MASK58;
    r->n[4] = ((w[3] >> 40) | (w[4] << 24)) & SECP521R1_FE_MASK58;
    r->n[5] = ((w[4] >> 34) | (w[5] << 30)) & SECP521R1_FE_MASK58;
    r->n[6] = ((w[5] >> 28) | (w[6] << 36)) & SECP521R1_FE_MASK58;
    r->n[7] = ((w[6] >> 22) | (w[7] << 42)) & SECP521R1_FE_MASK58;
    r->n[8] = ((w[7] >> 16) | (w[8] << 48)) & SECP521R1_FE_MASK57;

    *hi_out = w[8] >> 9;
}

static int secp521r1_fe_set_b66_limit(secp521r1_fe *r, const unsigned char *a) {
    uint64_t hi = 0;
    uint64_t eq_p, hi_zero;
    secp521r1_fe_unpack_b66(r, a, &hi);
    hi_zero = secp521r1_ct_eq_mask_u64(hi, 0);
    eq_p = secp521r1_ct_eq_mask_u64(
               r->n[0] & r->n[1] & r->n[2] & r->n[3] & r->n[4] & r->n[5] & r->n[6] & r->n[7],
               SECP521R1_FE_MASK58)
         & secp521r1_ct_eq_mask_u64(r->n[8], SECP521R1_FE_MASK57);
    return (int)((hi_zero & (~eq_p)) & 1ULL);
}

static void secp521r1_fe_set_b66_mod(secp521r1_fe *r, const unsigned char *a) {
    uint64_t hi = 0;
    secp521r1_fe_unpack_b66(r, a, &hi);
    /* Top 7 bits have weight 2^521 == 1 (mod p). */
    r->n[0] += hi;
    secp521r1_fe_normalize(r);
}

static void secp521r1_fe_get_b66(unsigned char *r, const secp521r1_fe *a) {
    secp521r1_fe t = *a;
    uint64_t w[9];
    int i;
    secp521r1_fe_normalize(&t);

    w[0] = t.n[0] | (t.n[1] << 58);
    w[1] = (t.n[1] >> 6)  | (t.n[2] << 52);
    w[2] = (t.n[2] >> 12) | (t.n[3] << 46);
    w[3] = (t.n[3] >> 18) | (t.n[4] << 40);
    w[4] = (t.n[4] >> 24) | (t.n[5] << 34);
    w[5] = (t.n[5] >> 30) | (t.n[6] << 28);
    w[6] = (t.n[6] >> 36) | (t.n[7] << 22);
    w[7] = (t.n[7] >> 42) | (t.n[8] << 16);
    w[8] = t.n[8] >> 48;

    r[0] = (unsigned char)(w[8] >> 8);
    r[1] = (unsigned char)(w[8] & 0xffU);
    for (i = 0; i < 8; i++) {
        secp521r1_write_be64(r + 2 + (size_t)(7 - i) * 8, w[i]);
    }
}

static void secp521r1_fe_negate(secp521r1_fe *r, const secp521r1_fe *a) {
    int i;
    /* All field operations maintain WeakNorm/FeMulOut (n[0..7] <= 2^58, n[8] < 2^57),
     * so subtracting from 2*p = (2*MASK58, ..., 2*MASK58, 2*MASK57) never underflows. */
    for (i = 0; i < 8; i++) {
        r->n[i] = (2ULL * SECP521R1_FE_MASK58) - a->n[i];
    }
    r->n[8] = (2ULL * SECP521R1_FE_MASK57) - a->n[8];
    secp521r1_fe_normalize_weak(r);
}

static SECP521R1_INLINE void secp521r1_fe_add_raw(secp521r1_fe *r, const secp521r1_fe *a) {
    int i;
    for (i = 0; i < 9; i++) {
        r->n[i] += a->n[i];
    }
}

static void secp521r1_fe_add(secp521r1_fe *r, const secp521r1_fe *a) {
    secp521r1_fe_add_raw(r, a);
    secp521r1_fe_normalize_weak(r);
}

static SECP521R1_INLINE void secp521r1_fe_sub_raw(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b) {
    int i;
    for (i = 0; i < 8; i++) {
        r->n[i] = a->n[i] + ((2ULL * SECP521R1_FE_MASK58) - b->n[i]);
    }
    r->n[8] = a->n[8] + ((2ULL * SECP521R1_FE_MASK57) - b->n[8]);
}

static void secp521r1_fe_sub(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b) {
    secp521r1_fe_sub_raw(r, a, b);
    secp521r1_fe_normalize_weak(r);
}

static SECP521R1_INLINE void secp521r1_fe_mul_int_raw(secp521r1_fe *r, int a) {
    int i;
    VERIFY_CHECK(a >= 0 && a <= 3);
    for (i = 0; i < 9; i++) {
        r->n[i] *= (uint64_t)a;
    }
}

static void secp521r1_fe_mul_int(secp521r1_fe *r, int a) {
    int i;
    VERIFY_CHECK(a >= 0 && a <= 32);
    for (i = 0; i < 9; i++) {
        r->n[i] *= (uint64_t)a;
    }
    secp521r1_fe_normalize_weak(r);
}

static void secp521r1_fe_half(secp521r1_fe *r) {
    /* In F_{2^521 - 1}, dividing by 2 is a 1-bit cyclic right rotation of the 521-bit integer:
     * if lsb == 1, (x + p) / 2 = (x >> 1) + 2^520. */
    uint64_t lsb;
    int i;
    secp521r1_fe_normalize(r);
    lsb = r->n[0] & 1ULL;
    for (i = 0; i < 8; i++) {
        r->n[i] = (r->n[i] >> 1) | ((r->n[i + 1] & 1ULL) << 57);
    }
    r->n[8] = (r->n[8] >> 1) | (lsb << 56);
}

static void secp521r1_fe_sqr_n(secp521r1_fe *r, const secp521r1_fe *a, int n) {
    int i;
    *r = *a;
    for (i = 0; i < n; i++) {
        secp521r1_fe_sqr(r, r);
    }
}

#ifdef SECP521R1_MODINV64_AVAILABLE
/* Exact mirror of Secp521r1.SafeGCD.fe_to_signed62_exact. */
static void secp521r1_fe_to_signed62(secp521r1_modinv64_signed62 *r, const secp521r1_fe *a) {
    secp521r1_fe t = *a;
    secp521r1_fe_normalize(&t);
    r->v[0] = (int64_t)(t.n[0] | ((t.n[1] & 0xfULL) << 58));
    r->v[1] = (int64_t)((t.n[1] >> 4)  | ((t.n[2] & 0xffULL) << 54));
    r->v[2] = (int64_t)((t.n[2] >> 8)  | ((t.n[3] & 0xfffULL) << 50));
    r->v[3] = (int64_t)((t.n[3] >> 12) | ((t.n[4] & 0xffffULL) << 46));
    r->v[4] = (int64_t)((t.n[4] >> 16) | ((t.n[5] & 0xfffffULL) << 42));
    r->v[5] = (int64_t)((t.n[5] >> 20) | ((t.n[6] & 0xffffffULL) << 38));
    r->v[6] = (int64_t)((t.n[6] >> 24) | ((t.n[7] & 0xfffffffULL) << 34));
    r->v[7] = (int64_t)((t.n[7] >> 28) | ((t.n[8] & 0xffffffffULL) << 30));
    r->v[8] = (int64_t)(t.n[8] >> 32);
    secp521r1_memclear_explicit(&t, sizeof(t));
}

/* Exact mirror of Secp521r1.SafeGCD.signed62_to_fe_exact. */
static void secp521r1_fe_from_signed62(secp521r1_fe *r, const secp521r1_modinv64_signed62 *a) {
    uint64_t v0 = (uint64_t)a->v[0], v1 = (uint64_t)a->v[1], v2 = (uint64_t)a->v[2];
    uint64_t v3 = (uint64_t)a->v[3], v4 = (uint64_t)a->v[4], v5 = (uint64_t)a->v[5];
    uint64_t v6 = (uint64_t)a->v[6], v7 = (uint64_t)a->v[7], v8 = (uint64_t)a->v[8];
    r->n[0] = v0 & SECP521R1_FE_MASK58;
    r->n[1] = ((v0 >> 58) | (v1 << 4))  & SECP521R1_FE_MASK58;
    r->n[2] = ((v1 >> 54) | (v2 << 8))  & SECP521R1_FE_MASK58;
    r->n[3] = ((v2 >> 50) | (v3 << 12)) & SECP521R1_FE_MASK58;
    r->n[4] = ((v3 >> 46) | (v4 << 16)) & SECP521R1_FE_MASK58;
    r->n[5] = ((v4 >> 42) | (v5 << 20)) & SECP521R1_FE_MASK58;
    r->n[6] = ((v5 >> 38) | (v6 << 24)) & SECP521R1_FE_MASK58;
    r->n[7] = ((v6 >> 34) | (v7 << 28)) & SECP521R1_FE_MASK58;
    r->n[8] = (v7 >> 30)  | (v8 << 32);
}

/* Constant-time inversion mod P = 2^521 - 1 via Bernstein-Yang safegcd (modinv64). */
static void secp521r1_fe_inv(secp521r1_fe *r, const secp521r1_fe *a) {
    secp521r1_modinv64_signed62 s;
    secp521r1_fe_to_signed62(&s, a);
    secp521r1_modinv64(&s, &secp521r1_const_modinfo_fe);
    secp521r1_fe_from_signed62(r, &s);
    secp521r1_memclear_explicit(&s, sizeof(s));
}

/* Variable-time inversion mod P = 2^521 - 1 via Bernstein-Yang safegcd (modinv64_var). */
static void secp521r1_fe_inv_var(secp521r1_fe *r, const secp521r1_fe *a) {
    secp521r1_modinv64_signed62 s;
    secp521r1_fe_to_signed62(&s, a);
    secp521r1_modinv64_var(&s, &secp521r1_const_modinfo_fe);
    secp521r1_fe_from_signed62(r, &s);
}
#else
/* Constant-time inversion fallback: a^(p - 2) = a^(2^521 - 3) mod p.
 * Binary of 2^521 - 3 is 519 ones followed by "01" (520 squarings + 12 multiplications). */
static void secp521r1_fe_inv(secp521r1_fe *r, const secp521r1_fe *a) {
    secp521r1_fe x2, x3, x6, x7, x8, x16, x32, x64, x128, x256, x512, x519, t;

    secp521r1_fe_sqr(&t, a);          secp521r1_fe_mul(&x2, &t, a);
    secp521r1_fe_sqr(&t, &x2);        secp521r1_fe_mul(&x3, &t, a);
    secp521r1_fe_sqr_n(&t, &x3, 3);   secp521r1_fe_mul(&x6, &t, &x3);
    secp521r1_fe_sqr(&t, &x6);        secp521r1_fe_mul(&x7, &t, a);
    secp521r1_fe_sqr(&t, &x7);        secp521r1_fe_mul(&x8, &t, a);
    secp521r1_fe_sqr_n(&t, &x8, 8);   secp521r1_fe_mul(&x16, &t, &x8);
    secp521r1_fe_sqr_n(&t, &x16, 16); secp521r1_fe_mul(&x32, &t, &x16);
    secp521r1_fe_sqr_n(&t, &x32, 32); secp521r1_fe_mul(&x64, &t, &x32);
    secp521r1_fe_sqr_n(&t, &x64, 64); secp521r1_fe_mul(&x128, &t, &x64);
    secp521r1_fe_sqr_n(&t, &x128, 128); secp521r1_fe_mul(&x256, &t, &x128);
    secp521r1_fe_sqr_n(&t, &x256, 256); secp521r1_fe_mul(&x512, &t, &x256);
    secp521r1_fe_sqr_n(&t, &x512, 7); secp521r1_fe_mul(&x519, &t, &x7);
    secp521r1_fe_sqr_n(&t, &x519, 2); secp521r1_fe_mul(r, &t, a);
    secp521r1_fe_normalize(r);
}

static void secp521r1_fe_inv_var(secp521r1_fe *r, const secp521r1_fe *a) {
    secp521r1_fe_inv(r, a);
}
#endif

/* Since p = 2^521 - 1 == 3 (mod 4), sqrt(a) = a^((p+1)/4) = a^(2^519) mod p (519 squarings).
 * Returns 1 if a is a quadratic residue (including 0), 0 otherwise. */
static int secp521r1_fe_sqrt(secp521r1_fe *r, const secp521r1_fe *a) {
    secp521r1_fe cand, sq;
    secp521r1_fe_sqr_n(&cand, a, 519);
    secp521r1_fe_sqr(&sq, &cand);
    secp521r1_fe_normalize(&cand);
    *r = cand;
    return secp521r1_fe_equal(&sq, a);
}

static void secp521r1_fe_cmov(secp521r1_fe *r, const secp521r1_fe *a, int flag) {
    uint64_t mask = secp521r1_ct_mask_u64(flag);
    uint64_t nmask = ~mask;
    int i;
    for (i = 0; i < 9; i++) {
        r->n[i] = (r->n[i] & nmask) | (a->n[i] & mask);
    }
}

#endif /* SECP521R1_FIELD_IMPL_H */
