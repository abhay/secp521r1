#ifndef SECP521R1_FIELD_IMPL_H
#define SECP521R1_FIELD_IMPL_H

#include "field.h"
#include "util.h"

#define SECP521R1_FE_MASK58 0x03ffffffffffffffULL
#define SECP521R1_FE_MASK57 0x01ffffffffffffffULL

static void secp521r1_fe_normalize_weak(secp521r1_fe *r) {
    uint64_t t0 = r->n[0], t1 = r->n[1], t2 = r->n[2];
    uint64_t t3 = r->n[3], t4 = r->n[4], t5 = r->n[5];
    uint64_t t6 = r->n[6], t7 = r->n[7], t8 = r->n[8];
    uint64_t c;

    t1 += (t0 >> 58); t0 &= SECP521R1_FE_MASK58;
    t2 += (t1 >> 58); t1 &= SECP521R1_FE_MASK58;
    t3 += (t2 >> 58); t2 &= SECP521R1_FE_MASK58;
    t4 += (t3 >> 58); t3 &= SECP521R1_FE_MASK58;
    t5 += (t4 >> 58); t4 &= SECP521R1_FE_MASK58;
    t6 += (t5 >> 58); t5 &= SECP521R1_FE_MASK58;
    t7 += (t6 >> 58); t6 &= SECP521R1_FE_MASK58;
    t8 += (t7 >> 58); t7 &= SECP521R1_FE_MASK58;

    /* 2^521 == 1 (mod p), so carry out of bit 57 of limb 8 wraps directly to limb 0. */
    c = t8 >> 57;
    t8 &= SECP521R1_FE_MASK57;
    t0 += c;
    t1 += (t0 >> 58); t0 &= SECP521R1_FE_MASK58;

    r->n[0] = t0; r->n[1] = t1; r->n[2] = t2;
    r->n[3] = t3; r->n[4] = t4; r->n[5] = t5;
    r->n[6] = t6; r->n[7] = t7; r->n[8] = t8;
}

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
    secp521r1_fe t = *a;
    int i;
    secp521r1_fe_normalize_weak(&t);
    /* After normalize_weak, t.n[0] < 2^58, t.n[1] <= 2^58, t.n[2..7] < 2^58, t.n[8] < 2^57.
     * Subtracting from 2*p = (2*MASK58, ..., 2*MASK58, 2*MASK57) never underflows. */
    for (i = 0; i < 8; i++) {
        r->n[i] = (2ULL * SECP521R1_FE_MASK58) - t.n[i];
    }
    r->n[8] = (2ULL * SECP521R1_FE_MASK57) - t.n[8];
    secp521r1_fe_normalize_weak(r);
}

static void secp521r1_fe_add(secp521r1_fe *r, const secp521r1_fe *a) {
    int i;
    for (i = 0; i < 9; i++) {
        r->n[i] += a->n[i];
    }
    secp521r1_fe_normalize_weak(r);
}

static void secp521r1_fe_sub(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b) {
    secp521r1_fe tb = *b;
    int i;
    secp521r1_fe_normalize_weak(&tb);
    for (i = 0; i < 8; i++) {
        r->n[i] = a->n[i] + ((2ULL * SECP521R1_FE_MASK58) - tb.n[i]);
    }
    r->n[8] = a->n[8] + ((2ULL * SECP521R1_FE_MASK57) - tb.n[8]);
    secp521r1_fe_normalize_weak(r);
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

static void secp521r1_fe_mul(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b) {
    secp521r1_fe ta = *a;
    secp521r1_fe tb = *b;
    uint64_t a0, a1, a2, a3, a4, a5, a6, a7, a8;
    uint64_t b0, b1, b2, b3, b4, b5, b6, b7, b8;
    uint64_t a1_2, a2_2, a3_2, a4_2, a5_2, a6_2, a7_2, a8_2;
    secp521r1_uint128 t, c0;
    uint64_t out[9];
    uint64_t c1;

    secp521r1_fe_normalize_weak(&ta);
    secp521r1_fe_normalize_weak(&tb);

    a0 = ta.n[0]; a1 = ta.n[1]; a2 = ta.n[2]; a3 = ta.n[3]; a4 = ta.n[4];
    a5 = ta.n[5]; a6 = ta.n[6]; a7 = ta.n[7]; a8 = ta.n[8];
    b0 = tb.n[0]; b1 = tb.n[1]; b2 = tb.n[2]; b3 = tb.n[3]; b4 = tb.n[4];
    b5 = tb.n[5]; b6 = tb.n[6]; b7 = tb.n[7]; b8 = tb.n[8];

    /* Wrapped terms a[i]*b[j] with i+j >= 9 have weight 2^(58*(i+j)) == 2 * 2^(58*(i+j-9)) mod p. */
    a1_2 = a1 << 1; a2_2 = a2 << 1; a3_2 = a3 << 1; a4_2 = a4 << 1;
    a5_2 = a5 << 1; a6_2 = a6 << 1; a7_2 = a7 << 1; a8_2 = a8 << 1;

    /* Column 0 */
    t = secp521r1_u128_mul(a0, b0);
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_2, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_2, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_2, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_2, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_2, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_2, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b1));
    out[0] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 1 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b0));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_2, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_2, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_2, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_2, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_2, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b2));
    out[1] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 2 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, b0));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_2, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_2, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_2, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_2, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b3));
    out[2] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 3 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3, b0));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_2, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_2, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_2, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b4));
    out[3] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 4 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4, b0));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_2, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_2, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b5));
    out[4] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 5 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5, b0));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_2, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b6));
    out[5] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 6 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6, b0));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b7));
    out[6] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 7 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7, b0));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8_2, b8));
    out[7] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 8 (57 bits; carry wraps at 2^521 == 1 mod p) */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0, b8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, b7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, b6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3, b5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4, b4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5, b3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6, b2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7, b1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8, b0));
    out[8] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK57;
    t = secp521r1_u128_rshift(t, 57);

    /* Wrap carry from limb 8 back to limb 0 in 128-bit precision before extracting limb 0. */
    c0 = secp521r1_u128_add_u64(t, out[0]);
    out[0] = secp521r1_u128_lo(c0) & SECP521R1_FE_MASK58;
    c1 = secp521r1_u128_lo(secp521r1_u128_rshift(c0, 58));
    out[1] += c1;
    out[2] += (out[1] >> 58); out[1] &= SECP521R1_FE_MASK58;

    r->n[0] = out[0]; r->n[1] = out[1]; r->n[2] = out[2];
    r->n[3] = out[3]; r->n[4] = out[4]; r->n[5] = out[5];
    r->n[6] = out[6]; r->n[7] = out[7]; r->n[8] = out[8];
    secp521r1_fe_normalize_weak(r);
}

static void secp521r1_fe_sqr(secp521r1_fe *r, const secp521r1_fe *a) {
    secp521r1_fe ta = *a;
    uint64_t a0, a1, a2, a3, a4, a5, a6, a7, a8;
    uint64_t a0_2, a1_2, a2_2, a3_2, a5_2, a6_2, a7_2;
    uint64_t a1_4, a2_4, a3_4, a4_4, a5_4, a6_4, a7_4;
    secp521r1_uint128 t, c0;
    uint64_t out[9];
    uint64_t c1;

    secp521r1_fe_normalize_weak(&ta);
    a0 = ta.n[0]; a1 = ta.n[1]; a2 = ta.n[2]; a3 = ta.n[3]; a4 = ta.n[4];
    a5 = ta.n[5]; a6 = ta.n[6]; a7 = ta.n[7]; a8 = ta.n[8];

    a0_2 = a0 << 1; a1_2 = a1 << 1; a2_2 = a2 << 1; a3_2 = a3 << 1;
    a5_2 = a5 << 1; a6_2 = a6 << 1; a7_2 = a7 << 1;
    a1_4 = a1 << 2; a2_4 = a2 << 2; a3_4 = a3 << 2; a4_4 = a4 << 2;
    a5_4 = a5 << 2; a6_4 = a6 << 2; a7_4 = a7 << 2;

    /* Column 0: a0^2 + 4*(a1*a8 + a2*a7 + a3*a6 + a4*a5) */
    t = secp521r1_u128_mul(a0, a0);
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_4, a8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_4, a7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_4, a6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_4, a5));
    out[0] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 1: 2*a0*a1 + 4*(a2*a8 + a3*a7 + a4*a6) + 2*a5^2 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_4, a8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_4, a7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_4, a6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_2, a5));
    out[1] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 2: 2*a0*a2 + a1^2 + 4*(a3*a8 + a4*a7 + a5*a6) */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1, a1));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_4, a8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_4, a7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_4, a6));
    out[2] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 3: 2*(a0*a3 + a1*a2) + 4*(a4*a8 + a5*a7) + 2*a6^2 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_2, a2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4_4, a8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_4, a7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_2, a6));
    out[3] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 4: 2*(a0*a4 + a1*a3) + a2^2 + 4*(a5*a8 + a6*a7) */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_2, a3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2, a2));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a5_4, a8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_4, a7));
    out[4] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 5: 2*(a0*a5 + a1*a4 + a2*a3) + 4*a6*a8 + 2*a7^2 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_2, a4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_2, a3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a6_4, a8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_2, a7));
    out[5] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 6: 2*(a0*a6 + a1*a5 + a2*a4) + a3^2 + 4*a7*a8 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_2, a5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_2, a4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3, a3));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a7_4, a8));
    out[6] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 7: 2*(a0*a7 + a1*a6 + a2*a5 + a3*a4) + 2*a8^2 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_2, a6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_2, a5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_2, a4));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a8 << 1, a8));
    out[7] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK58;
    t = secp521r1_u128_rshift(t, 58);

    /* Column 8: 2*(a0*a8 + a1*a7 + a2*a6 + a3*a5) + a4^2 */
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a0_2, a8));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a1_2, a7));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a2_2, a6));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a3_2, a5));
    t = secp521r1_u128_add(t, secp521r1_u128_mul(a4, a4));
    out[8] = secp521r1_u128_lo(t) & SECP521R1_FE_MASK57;
    t = secp521r1_u128_rshift(t, 57);

    c0 = secp521r1_u128_add_u64(t, out[0]);
    out[0] = secp521r1_u128_lo(c0) & SECP521R1_FE_MASK58;
    c1 = secp521r1_u128_lo(secp521r1_u128_rshift(c0, 58));
    out[1] += c1;
    out[2] += (out[1] >> 58); out[1] &= SECP521R1_FE_MASK58;

    r->n[0] = out[0]; r->n[1] = out[1]; r->n[2] = out[2];
    r->n[3] = out[3]; r->n[4] = out[4]; r->n[5] = out[5];
    r->n[6] = out[6]; r->n[7] = out[7]; r->n[8] = out[8];
    secp521r1_fe_normalize_weak(r);
}

static void secp521r1_fe_sqr_n(secp521r1_fe *r, const secp521r1_fe *a, int n) {
    int i;
    *r = *a;
    for (i = 0; i < n; i++) {
        secp521r1_fe_sqr(r, r);
    }
}

/* Constant-time inversion: a^(p - 2) = a^(2^521 - 3) mod p.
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
