#ifndef SECP521R1_GROUP_IMPL_H
#define SECP521R1_GROUP_IMPL_H

#include "field.h"
#include "group.h"
#include "spec_generated.h"
#include "util.h"

static const secp521r1_fe secp521r1_curve_b = SECP521R1_SPEC_CURVE_B_INIT;

static const secp521r1_ge secp521r1_ge_const_g = {
    SECP521R1_SPEC_GX_INIT,
    SECP521R1_SPEC_GY_INIT,
    0
};

static void secp521r1_ge_set_xy(secp521r1_ge *r, const secp521r1_fe *x, const secp521r1_fe *y) {
    r->x = *x;
    r->y = *y;
    r->infinity = 0;
}

static int secp521r1_ge_set_xo_var(secp521r1_ge *r, const secp521r1_fe *x, int odd) {
    secp521r1_fe x2, x3, three_x, rhs, y;

    /* rhs = x^3 - 3x + b */
    secp521r1_fe_sqr(&x2, x);
    secp521r1_fe_mul(&x3, &x2, x);
    three_x = *x;
    secp521r1_fe_mul_int(&three_x, 3);
    secp521r1_fe_sub(&rhs, &x3, &three_x);
    secp521r1_fe_add(&rhs, &secp521r1_curve_b);

    if (!secp521r1_fe_sqrt(&y, &rhs)) {
        return 0;
    }
    if (secp521r1_fe_is_odd(&y) != (odd ? 1 : 0)) {
        secp521r1_fe_negate(&y, &y);
        secp521r1_fe_normalize(&y);
    }
    r->x = *x;
    secp521r1_fe_normalize(&r->x);
    r->y = y;
    r->infinity = 0;
    return 1;
}

static int secp521r1_ge_is_infinity(const secp521r1_ge *a) {
    return a->infinity;
}

static int secp521r1_ge_is_valid_var(const secp521r1_ge *a) {
    secp521r1_fe y2, x2, x3, three_x, rhs;
    if (a->infinity) {
        return 0;
    }
    secp521r1_fe_sqr(&y2, &a->y);
    secp521r1_fe_sqr(&x2, &a->x);
    secp521r1_fe_mul(&x3, &x2, &a->x);
    three_x = a->x;
    secp521r1_fe_mul_int(&three_x, 3);
    secp521r1_fe_sub(&rhs, &x3, &three_x);
    secp521r1_fe_add(&rhs, &secp521r1_curve_b);
    return secp521r1_fe_equal(&y2, &rhs);
}

static void secp521r1_ge_neg(secp521r1_ge *r, const secp521r1_ge *a) {
    *r = *a;
    secp521r1_fe_negate(&r->y, &r->y);
}

static void secp521r1_ge_set_infinity(secp521r1_ge *r) {
    secp521r1_fe_set_int(&r->x, 0);
    secp521r1_fe_set_int(&r->y, 0);
    r->infinity = 1;
}

static void secp521r1_ge_clear(secp521r1_ge *r) {
    secp521r1_memclear_explicit(r, sizeof(*r));
}

static void secp521r1_ge_cmov(secp521r1_ge *r, const secp521r1_ge *a, int flag) {
    uint64_t mask = secp521r1_ct_mask_u64(flag);
    secp521r1_fe_cmov(&r->x, &a->x, flag);
    secp521r1_fe_cmov(&r->y, &a->y, flag);
    r->infinity = (int)((((uint64_t)(unsigned int)r->infinity) & (~mask)) |
                        (((uint64_t)(unsigned int)a->infinity) & mask));
}

static void secp521r1_gep_set_infinity(secp521r1_gep *r) {
    secp521r1_fe_set_int(&r->x, 0);
    secp521r1_fe_set_int(&r->y, 1);
    secp521r1_fe_set_int(&r->z, 0);
}

static void secp521r1_gep_set_ge(secp521r1_gep *r, const secp521r1_ge *a) {
    secp521r1_gep inf;
    secp521r1_gep_set_infinity(&inf);
    r->x = a->x;
    r->y = a->y;
    secp521r1_fe_set_int(&r->z, 1);
    secp521r1_gep_cmov(r, &inf, a->infinity);
}

static int secp521r1_gep_is_infinity(const secp521r1_gep *a) {
    return secp521r1_fe_is_zero(&a->z);
}

static void secp521r1_gep_neg(secp521r1_gep *r, const secp521r1_gep *a) {
    r->x = a->x;
    secp521r1_fe_negate(&r->y, &a->y);
    r->z = a->z;
}

static void secp521r1_gep_clear(secp521r1_gep *r) {
    secp521r1_memclear_explicit(r, sizeof(*r));
}

static void secp521r1_gep_cmov(secp521r1_gep *r, const secp521r1_gep *a, int flag) {
    secp521r1_fe_cmov(&r->x, &a->x, flag);
    secp521r1_fe_cmov(&r->y, &a->y, flag);
    secp521r1_fe_cmov(&r->z, &a->z, flag);
}

static void secp521r1_ge_set_gep(secp521r1_ge *r, const secp521r1_gep *a) {
    int is_inf = secp521r1_fe_is_zero(&a->z);
    secp521r1_fe zinv;
    secp521r1_ge inf;

    secp521r1_ge_set_infinity(&inf);
    secp521r1_fe_inv(&zinv, &a->z);
    secp521r1_fe_mul(&r->x, &a->x, &zinv);
    secp521r1_fe_mul(&r->y, &a->y, &zinv);
    secp521r1_fe_normalize(&r->x);
    secp521r1_fe_normalize(&r->y);
    r->infinity = 0;
    secp521r1_ge_cmov(r, &inf, is_inf);
}

/* Complete projective point doubling for a = -3 prime-order curve.
 * Renes-Costello-Batina (2015), ePrint 2015/1060, Algorithm 6. */
static void secp521r1_gep_double(secp521r1_gep *r, const secp521r1_gep *a) {
    secp521r1_fe X = a->x, Y = a->y, Z = a->z;
    secp521r1_fe t0, t1, t2, t3, X3, Y3, Z3;

    secp521r1_fe_sqr(&t0, &X);
    secp521r1_fe_sqr(&t1, &Y);
    secp521r1_fe_sqr(&t2, &Z);
    secp521r1_fe_mul(&t3, &X, &Y);
    secp521r1_fe_add_raw(&t3, &t3);
    secp521r1_fe_mul(&Z3, &X, &Z);
    secp521r1_fe_add(&Z3, &Z3);
    secp521r1_fe_mul(&Y3, &secp521r1_curve_b, &t2);
    secp521r1_fe_sub(&Y3, &Y3, &Z3);
    secp521r1_fe_mul_int(&Y3, 3);
    secp521r1_fe_sub_raw(&X3, &t1, &Y3);
    secp521r1_fe_add_raw(&Y3, &t1);
    secp521r1_fe_mul(&Y3, &X3, &Y3);
    secp521r1_fe_mul(&X3, &X3, &t3);
    secp521r1_fe_mul_int(&t2, 3);
    secp521r1_fe_mul(&Z3, &secp521r1_curve_b, &Z3);
    secp521r1_fe_sub_raw(&Z3, &Z3, &t2);
    secp521r1_fe_sub(&Z3, &Z3, &t0);
    secp521r1_fe_mul_int_raw(&Z3, 3);
    secp521r1_fe_mul_int(&t0, 3);
    secp521r1_fe_sub_raw(&t0, &t0, &t2);
    secp521r1_fe_mul(&t0, &t0, &Z3);
    secp521r1_fe_add(&Y3, &t0);
    secp521r1_fe_mul(&t0, &Y, &Z);
    secp521r1_fe_add_raw(&t0, &t0);
    secp521r1_fe_mul(&Z3, &t0, &Z3);
    secp521r1_fe_sub(&X3, &X3, &Z3);
    secp521r1_fe_mul(&Z3, &t0, &t1);
    secp521r1_fe_mul_int(&Z3, 4);

    r->x = X3;
    r->y = Y3;
    r->z = Z3;
}

/* Complete projective point addition for a = -3 prime-order curve.
 * Renes-Costello-Batina (2015), ePrint 2015/1060, Algorithm 4. */
static void secp521r1_gep_add(secp521r1_gep *r, const secp521r1_gep *a, const secp521r1_gep *b) {
    secp521r1_fe X1 = a->x, Y1 = a->y, Z1 = a->z;
    secp521r1_fe X2 = b->x, Y2 = b->y, Z2 = b->z;
    secp521r1_fe t0, t1, t2, t3, t4, X3, Y3, Z3;

    secp521r1_fe_mul(&t0, &X1, &X2);
    secp521r1_fe_mul(&t1, &Y1, &Y2);
    secp521r1_fe_mul(&t2, &Z1, &Z2);
    t3 = X1; secp521r1_fe_add(&t3, &Y1);
    t4 = X2; secp521r1_fe_add(&t4, &Y2);
    secp521r1_fe_mul(&t3, &t3, &t4);
    t4 = t0; secp521r1_fe_add(&t4, &t1);
    secp521r1_fe_sub(&t3, &t3, &t4);
    t4 = Y1; secp521r1_fe_add(&t4, &Z1);
    X3 = Y2; secp521r1_fe_add(&X3, &Z2);
    secp521r1_fe_mul(&t4, &t4, &X3);
    X3 = t1; secp521r1_fe_add(&X3, &t2);
    secp521r1_fe_sub(&t4, &t4, &X3);
    X3 = X1; secp521r1_fe_add(&X3, &Z1);
    Y3 = X2; secp521r1_fe_add(&Y3, &Z2);
    secp521r1_fe_mul(&X3, &X3, &Y3);
    Y3 = t0; secp521r1_fe_add(&Y3, &t2);
    secp521r1_fe_sub(&Y3, &X3, &Y3);
    secp521r1_fe_mul(&Z3, &secp521r1_curve_b, &t2);
    secp521r1_fe_sub(&X3, &Y3, &Z3);
    Z3 = X3; secp521r1_fe_add(&Z3, &Z3);
    secp521r1_fe_add(&X3, &Z3);
    secp521r1_fe_sub(&Z3, &t1, &X3);
    secp521r1_fe_add(&X3, &t1);
    secp521r1_fe_mul(&Y3, &secp521r1_curve_b, &Y3);
    t1 = t2; secp521r1_fe_add(&t1, &t1);
    secp521r1_fe_add(&t2, &t1);
    secp521r1_fe_sub(&Y3, &Y3, &t2);
    secp521r1_fe_sub(&Y3, &Y3, &t0);
    t1 = Y3; secp521r1_fe_add(&t1, &t1);
    secp521r1_fe_add(&Y3, &t1);
    t1 = t0; secp521r1_fe_add(&t1, &t1);
    secp521r1_fe_add(&t0, &t1);
    secp521r1_fe_sub(&t0, &t0, &t2);
    secp521r1_fe_mul(&t1, &t4, &Y3);
    secp521r1_fe_mul(&t2, &t0, &Y3);
    secp521r1_fe_mul(&Y3, &X3, &Z3);
    secp521r1_fe_add(&Y3, &t2);
    secp521r1_fe_mul(&X3, &t3, &X3);
    secp521r1_fe_sub(&X3, &X3, &t1);
    secp521r1_fe_mul(&Z3, &t4, &Z3);
    secp521r1_fe_mul(&t1, &t3, &t0);
    secp521r1_fe_add(&Z3, &t1);

    r->x = X3;
    r->y = Y3;
    r->z = Z3;
}

/* Complete mixed projective-affine point addition for a = -3 prime-order curve.
 * Renes-Costello-Batina (2015), ePrint 2015/1060, Algorithm 5.
 * Handles b->infinity cleanly via constant-time cmov. */
static void secp521r1_gep_add_ge(secp521r1_gep *r, const secp521r1_gep *a, const secp521r1_ge *b) {
    secp521r1_fe X1 = a->x, Y1 = a->y, Z1 = a->z;
    secp521r1_fe X2 = b->x, Y2 = b->y;
    secp521r1_fe t0, t1, t2, t3, t4, X3, Y3, Z3;
    secp521r1_gep res;

    secp521r1_fe_mul(&t0, &X1, &X2);
    secp521r1_fe_mul(&t1, &Y1, &Y2);
    t3 = X2; secp521r1_fe_add_raw(&t3, &Y2);
    t4 = X1; secp521r1_fe_add_raw(&t4, &Y1);
    secp521r1_fe_mul(&t3, &t3, &t4);
    t4 = t0; secp521r1_fe_add(&t4, &t1);
    secp521r1_fe_sub_raw(&t3, &t3, &t4);
    secp521r1_fe_mul(&t4, &Y2, &Z1);
    secp521r1_fe_add_raw(&t4, &Y1);
    secp521r1_fe_mul(&Y3, &X2, &Z1);
    secp521r1_fe_add(&Y3, &X1);
    secp521r1_fe_mul(&Z3, &secp521r1_curve_b, &Z1);
    secp521r1_fe_sub(&X3, &Y3, &Z3);
    secp521r1_fe_mul_int(&X3, 3);
    secp521r1_fe_sub_raw(&Z3, &t1, &X3);
    secp521r1_fe_add_raw(&X3, &t1);
    secp521r1_fe_mul(&Y3, &secp521r1_curve_b, &Y3);
    t2 = Z1; secp521r1_fe_mul_int(&t2, 3);
    secp521r1_fe_sub_raw(&Y3, &Y3, &t2);
    secp521r1_fe_sub(&Y3, &Y3, &t0);
    secp521r1_fe_mul_int_raw(&Y3, 3);
    secp521r1_fe_mul_int(&t0, 3);
    secp521r1_fe_sub_raw(&t0, &t0, &t2);
    secp521r1_fe_mul(&t1, &t4, &Y3);
    secp521r1_fe_mul(&t2, &t0, &Y3);
    secp521r1_fe_mul(&Y3, &X3, &Z3);
    secp521r1_fe_add(&Y3, &t2);
    secp521r1_fe_mul(&X3, &t3, &X3);
    secp521r1_fe_sub(&X3, &X3, &t1);
    secp521r1_fe_mul(&Z3, &t4, &Z3);
    secp521r1_fe_mul(&t1, &t3, &t0);
    secp521r1_fe_add(&Z3, &t1);

    res.x = X3;
    res.y = Y3;
    res.z = Z3;
    secp521r1_gep_cmov(&res, a, b->infinity);
    *r = res;
}

static void secp521r1_gej_set_infinity(secp521r1_gej *r) {
    secp521r1_fe_set_int(&r->x, 0);
    secp521r1_fe_set_int(&r->y, 1);
    secp521r1_fe_set_int(&r->z, 0);
    r->infinity = 1;
}

static void secp521r1_gej_set_ge(secp521r1_gej *r, const secp521r1_ge *a) {
    if (a->infinity) {
        secp521r1_gej_set_infinity(r);
        return;
    }
    r->x = a->x;
    r->y = a->y;
    secp521r1_fe_set_int(&r->z, 1);
    r->infinity = 0;
}

static void secp521r1_gej_set_gep_var(secp521r1_gej *r, const secp521r1_gep *a) {
    secp521r1_fe z2;
    if (secp521r1_gep_is_infinity(a)) {
        secp521r1_gej_set_infinity(r);
        return;
    }
    secp521r1_fe_sqr(&z2, &a->z);
    secp521r1_fe_mul(&r->x, &a->x, &a->z);
    secp521r1_fe_mul(&r->y, &a->y, &z2);
    r->z = a->z;
    r->infinity = 0;
}

static void secp521r1_gep_set_gej_nonzero(secp521r1_gep *r, const secp521r1_gej *a) {
    secp521r1_fe z2;
    secp521r1_fe_sqr(&z2, &a->z);
    secp521r1_fe_mul(&r->x, &a->x, &a->z);
    r->y = a->y;
    secp521r1_fe_mul(&r->z, &z2, &a->z);
}

static void secp521r1_gep_set_gej_var(secp521r1_gep *r, const secp521r1_gej *a) {
    if (a->infinity) {
        secp521r1_gep_set_infinity(r);
        return;
    }
    secp521r1_gep_set_gej_nonzero(r, a);
}

static void secp521r1_ge_set_gej_var(secp521r1_ge *r, const secp521r1_gej *a) {
    secp521r1_fe zinv, zinv2, zinv3;
    if (a->infinity) {
        secp521r1_ge_set_infinity(r);
        return;
    }
    secp521r1_fe_inv_var(&zinv, &a->z);
    secp521r1_fe_sqr(&zinv2, &zinv);
    secp521r1_fe_mul(&zinv3, &zinv2, &zinv);
    secp521r1_fe_mul(&r->x, &a->x, &zinv2);
    secp521r1_fe_mul(&r->y, &a->y, &zinv3);
    secp521r1_fe_normalize(&r->x);
    secp521r1_fe_normalize(&r->y);
    r->infinity = 0;
}

static int secp521r1_gej_is_infinity(const secp521r1_gej *a) {
    return a->infinity;
}

/* Return 1 iff non-infinity Jacobian point a has affine x == x (mod p),
 * i.e. a->x == x * a->z^2 (mod p). Avoids field inversion. */
static int secp521r1_gej_eq_x_var(const secp521r1_fe *x, const secp521r1_gej *a) {
    secp521r1_fe z2, rhs;
    if (a->infinity) {
        return 0;
    }
    secp521r1_fe_sqr(&z2, &a->z);
    secp521r1_fe_mul(&rhs, x, &z2);
    return secp521r1_fe_equal(&a->x, &rhs);
}

/* Branchless Jacobian doubling for finite P-521 points exploiting a = -3 (EFD dbl-2001-b, 3M + 5S).
 * Safe on all finite P-521 points because Secp521r1.Jacobian.curve_no_2torsion proves y != 0. */
static void secp521r1_gej_double_nonzero(secp521r1_gej *r, const secp521r1_gej *a) {
    secp521r1_fe delta, gamma, beta, alpha, t0, t1, x3, y3, z3;

    secp521r1_fe_sqr(&delta, &a->z);
    secp521r1_fe_sqr(&gamma, &a->y);
    secp521r1_fe_mul(&beta, &a->x, &gamma);

    secp521r1_fe_sub_raw(&t0, &a->x, &delta);
    t1 = a->x;
    secp521r1_fe_add_raw(&t1, &delta);
    secp521r1_fe_mul(&alpha, &t0, &t1);
    secp521r1_fe_mul_int_raw(&alpha, 3);

    secp521r1_fe_sqr(&x3, &alpha);
    t0 = beta;
    secp521r1_fe_mul_int(&t0, 8);
    secp521r1_fe_sub(&x3, &x3, &t0);

    z3 = a->y;
    secp521r1_fe_add_raw(&z3, &a->z);
    secp521r1_fe_sqr(&z3, &z3);
    secp521r1_fe_sub_raw(&z3, &z3, &gamma);
    secp521r1_fe_sub(&z3, &z3, &delta);

    t0 = beta;
    secp521r1_fe_mul_int(&t0, 4);
    secp521r1_fe_sub_raw(&t0, &t0, &x3);
    secp521r1_fe_mul(&y3, &alpha, &t0);
    secp521r1_fe_sqr(&t1, &gamma);
    secp521r1_fe_mul_int(&t1, 8);
    secp521r1_fe_sub(&y3, &y3, &t1);

    r->x = x3;
    r->y = y3;
    r->z = z3;
    r->infinity = 0;
}

/* Variable-time Jacobian doubling exploiting a = -3 (EFD dbl-2001-b, 3M + 5S).
 * Exact mirror of kernel-verified Secp521r1.Jacobian.jacDbl. */
static void secp521r1_gej_double_var(secp521r1_gej *r, const secp521r1_gej *a) {
    if (a->infinity) {
        secp521r1_gej_set_infinity(r);
        return;
    }
    secp521r1_gej_double_nonzero(r, a);
}

/* Branchless Jacobian + Jacobian addition (EFD add-2007-bl, 11M + 5S) for distinct finite
 * points with a != +-b (guaranteed e.g. by Secp521r1.EcmultConst5.ecmultConst5_precomp_no_collision). */
static void secp521r1_gej_add_nonzero(secp521r1_gej *r, const secp521r1_gej *a, const secp521r1_gej *b) {
    secp521r1_fe z1z1, z2z2, u1, u2, s1, s2, h, rr, i_val, j_val, v, t0, x3, y3, z3;

    secp521r1_fe_sqr(&z1z1, &a->z);
    secp521r1_fe_sqr(&z2z2, &b->z);
    secp521r1_fe_mul(&u1, &a->x, &z2z2);
    secp521r1_fe_mul(&u2, &b->x, &z1z1);
    secp521r1_fe_mul(&t0, &b->z, &z2z2);
    secp521r1_fe_mul(&s1, &a->y, &t0);
    secp521r1_fe_mul(&t0, &a->z, &z1z1);
    secp521r1_fe_mul(&s2, &b->y, &t0);

    secp521r1_fe_sub(&h, &u2, &u1);
    secp521r1_fe_sub(&rr, &s2, &s1);
    secp521r1_fe_add_raw(&rr, &rr);

    i_val = h;
    secp521r1_fe_add_raw(&i_val, &i_val);
    secp521r1_fe_sqr(&i_val, &i_val);
    secp521r1_fe_mul(&j_val, &h, &i_val);
    secp521r1_fe_mul(&v, &u1, &i_val);

    secp521r1_fe_sqr(&x3, &rr);
    secp521r1_fe_sub_raw(&x3, &x3, &j_val);
    t0 = v;
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&x3, &x3, &t0);

    secp521r1_fe_sub_raw(&t0, &v, &x3);
    secp521r1_fe_mul(&y3, &rr, &t0);
    secp521r1_fe_mul(&t0, &s1, &j_val);
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&y3, &y3, &t0);

    z3 = a->z;
    secp521r1_fe_add_raw(&z3, &b->z);
    secp521r1_fe_sqr(&z3, &z3);
    secp521r1_fe_sub_raw(&z3, &z3, &z1z1);
    secp521r1_fe_sub(&z3, &z3, &z2z2);
    secp521r1_fe_mul(&z3, &z3, &h);

    r->x = x3;
    r->y = y3;
    r->z = z3;
    r->infinity = 0;
}

/* Variable-time Jacobian + Jacobian addition (EFD add-2007-bl, 11M + 5S).
 * Exact mirror of kernel-verified Secp521r1.Jacobian.jacAdd. */
static void secp521r1_gej_add_var(secp521r1_gej *r, const secp521r1_gej *a, const secp521r1_gej *b) {
    secp521r1_fe z1z1, z2z2, u1, u2, s1, s2, h, rr, i_val, j_val, v, t0, x3, y3, z3;

    if (a->infinity) {
        *r = *b;
        return;
    }
    if (b->infinity) {
        *r = *a;
        return;
    }

    secp521r1_fe_sqr(&z1z1, &a->z);
    secp521r1_fe_sqr(&z2z2, &b->z);
    secp521r1_fe_mul(&u1, &a->x, &z2z2);
    secp521r1_fe_mul(&u2, &b->x, &z1z1);
    secp521r1_fe_mul(&t0, &b->z, &z2z2);
    secp521r1_fe_mul(&s1, &a->y, &t0);
    secp521r1_fe_mul(&t0, &a->z, &z1z1);
    secp521r1_fe_mul(&s2, &b->y, &t0);

    secp521r1_fe_sub(&h, &u2, &u1);
    secp521r1_fe_sub(&rr, &s2, &s1);
    secp521r1_fe_add(&rr, &rr);

    if (secp521r1_fe_is_zero(&h)) {
        if (secp521r1_fe_is_zero(&rr)) {
            secp521r1_gej_double_nonzero(r, a);
        } else {
            secp521r1_gej_set_infinity(r);
        }
        return;
    }

    i_val = h;
    secp521r1_fe_add_raw(&i_val, &i_val);
    secp521r1_fe_sqr(&i_val, &i_val);
    secp521r1_fe_mul(&j_val, &h, &i_val);
    secp521r1_fe_mul(&v, &u1, &i_val);

    secp521r1_fe_sqr(&x3, &rr);
    secp521r1_fe_sub_raw(&x3, &x3, &j_val);
    t0 = v;
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&x3, &x3, &t0);

    secp521r1_fe_sub_raw(&t0, &v, &x3);
    secp521r1_fe_mul(&y3, &rr, &t0);
    secp521r1_fe_mul(&t0, &s1, &j_val);
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&y3, &y3, &t0);

    z3 = a->z;
    secp521r1_fe_add_raw(&z3, &b->z);
    secp521r1_fe_sqr(&z3, &z3);
    secp521r1_fe_sub_raw(&z3, &z3, &z1z1);
    secp521r1_fe_sub(&z3, &z3, &z2z2);
    secp521r1_fe_mul(&z3, &z3, &h);

    r->x = x3;
    r->y = y3;
    r->z = z3;
    r->infinity = 0;
}

/* Branchless Jacobian + affine mixed addition (EFD madd-2007-bl, 7M + 4S) for distinct finite
 * points with a != +-b (guaranteed by Secp521r1.EcmultConst5.ecmultConst5_no_collision). */
static void secp521r1_gej_add_ge_nonzero(secp521r1_gej *r, const secp521r1_gej *a, const secp521r1_ge *b) {
    secp521r1_fe z1z1, u2, s2, h, rr, hh, i_val, j_val, v, t0, x3, y3, z3;

    secp521r1_fe_sqr(&z1z1, &a->z);
    secp521r1_fe_mul(&u2, &b->x, &z1z1);
    secp521r1_fe_mul(&t0, &a->z, &z1z1);
    secp521r1_fe_mul(&s2, &b->y, &t0);

    secp521r1_fe_sub(&h, &u2, &a->x);
    secp521r1_fe_sub(&rr, &s2, &a->y);
    secp521r1_fe_add_raw(&rr, &rr);

    secp521r1_fe_sqr(&hh, &h);
    i_val = hh;
    secp521r1_fe_mul_int(&i_val, 4);
    secp521r1_fe_mul(&j_val, &h, &i_val);
    secp521r1_fe_mul(&v, &a->x, &i_val);

    secp521r1_fe_sqr(&x3, &rr);
    secp521r1_fe_sub_raw(&x3, &x3, &j_val);
    t0 = v;
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&x3, &x3, &t0);

    secp521r1_fe_sub_raw(&t0, &v, &x3);
    secp521r1_fe_mul(&y3, &rr, &t0);
    secp521r1_fe_mul(&t0, &a->y, &j_val);
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&y3, &y3, &t0);

    z3 = a->z;
    secp521r1_fe_add_raw(&z3, &h);
    secp521r1_fe_sqr(&z3, &z3);
    secp521r1_fe_sub_raw(&z3, &z3, &z1z1);
    secp521r1_fe_sub(&z3, &z3, &hh);

    r->x = x3;
    r->y = y3;
    r->z = z3;
    r->infinity = 0;
}

/* Variable-time Jacobian + affine mixed addition (EFD madd-2007-bl, 7M + 4S).
 * Exact mirror of kernel-verified Secp521r1.Jacobian.jacAddMixed. */
static void secp521r1_gej_add_ge_var(secp521r1_gej *r, const secp521r1_gej *a, const secp521r1_ge *b) {
    secp521r1_fe z1z1, u2, s2, h, rr, hh, i_val, j_val, v, t0, x3, y3, z3;

    if (b->infinity) {
        *r = *a;
        return;
    }
    if (a->infinity) {
        secp521r1_gej_set_ge(r, b);
        return;
    }

    secp521r1_fe_sqr(&z1z1, &a->z);
    secp521r1_fe_mul(&u2, &b->x, &z1z1);
    secp521r1_fe_mul(&t0, &a->z, &z1z1);
    secp521r1_fe_mul(&s2, &b->y, &t0);

    secp521r1_fe_sub(&h, &u2, &a->x);
    secp521r1_fe_sub(&rr, &s2, &a->y);
    secp521r1_fe_add(&rr, &rr);

    if (secp521r1_fe_is_zero(&h)) {
        if (secp521r1_fe_is_zero(&rr)) {
            secp521r1_gej_double_nonzero(r, a);
        } else {
            secp521r1_gej_set_infinity(r);
        }
        return;
    }

    secp521r1_fe_sqr(&hh, &h);
    i_val = hh;
    secp521r1_fe_mul_int(&i_val, 4);
    secp521r1_fe_mul(&j_val, &h, &i_val);
    secp521r1_fe_mul(&v, &a->x, &i_val);

    secp521r1_fe_sqr(&x3, &rr);
    secp521r1_fe_sub_raw(&x3, &x3, &j_val);
    t0 = v;
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&x3, &x3, &t0);

    secp521r1_fe_sub_raw(&t0, &v, &x3);
    secp521r1_fe_mul(&y3, &rr, &t0);
    secp521r1_fe_mul(&t0, &a->y, &j_val);
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_sub(&y3, &y3, &t0);

    z3 = a->z;
    secp521r1_fe_add_raw(&z3, &h);
    secp521r1_fe_sqr(&z3, &z3);
    secp521r1_fe_sub_raw(&z3, &z3, &z1z1);
    secp521r1_fe_sub(&z3, &z3, &hh);

    r->x = x3;
    r->y = y3;
    r->z = z3;
    r->infinity = 0;
}

static void secp521r1_ge_to_storage(secp521r1_ge_storage *r, const secp521r1_ge *a) {
    VERIFY_CHECK(!a->infinity);
    secp521r1_fe_get_b66(r->data, &a->x);
    secp521r1_fe_get_b66(r->data + 66, &a->y);
}

static void secp521r1_ge_from_storage(secp521r1_ge *r, const secp521r1_ge_storage *a) {
    int ok1 = secp521r1_fe_set_b66_limit(&r->x, a->data);
    int ok2 = secp521r1_fe_set_b66_limit(&r->y, a->data + 66);
    VERIFY_CHECK(ok1 && ok2);
    (void)ok1;
    (void)ok2;
    r->infinity = 0;
}

#endif /* SECP521R1_GROUP_IMPL_H */
