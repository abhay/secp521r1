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
    secp521r1_fe_normalize(&r->y);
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
    secp521r1_fe_add(&t3, &t3);
    secp521r1_fe_mul(&Z3, &X, &Z);
    secp521r1_fe_add(&Z3, &Z3);
    secp521r1_fe_mul(&Y3, &secp521r1_curve_b, &t2);
    secp521r1_fe_sub(&Y3, &Y3, &Z3);
    X3 = Y3; secp521r1_fe_add(&X3, &X3);
    secp521r1_fe_add(&Y3, &X3);
    secp521r1_fe_sub(&X3, &t1, &Y3);
    secp521r1_fe_add(&Y3, &t1);
    secp521r1_fe_mul(&Y3, &X3, &Y3);
    secp521r1_fe_mul(&X3, &X3, &t3);
    t3 = t2; secp521r1_fe_add(&t3, &t3);
    secp521r1_fe_add(&t2, &t3);
    secp521r1_fe_mul(&Z3, &secp521r1_curve_b, &Z3);
    secp521r1_fe_sub(&Z3, &Z3, &t2);
    secp521r1_fe_sub(&Z3, &Z3, &t0);
    t3 = Z3; secp521r1_fe_add(&t3, &t3);
    secp521r1_fe_add(&Z3, &t3);
    t3 = t0; secp521r1_fe_add(&t3, &t3);
    secp521r1_fe_add(&t0, &t3);
    secp521r1_fe_sub(&t0, &t0, &t2);
    secp521r1_fe_mul(&t0, &t0, &Z3);
    secp521r1_fe_add(&Y3, &t0);
    secp521r1_fe_mul(&t0, &Y, &Z);
    secp521r1_fe_add(&t0, &t0);
    secp521r1_fe_mul(&Z3, &t0, &Z3);
    secp521r1_fe_sub(&X3, &X3, &Z3);
    secp521r1_fe_mul(&Z3, &t0, &t1);
    secp521r1_fe_add(&Z3, &Z3);
    secp521r1_fe_add(&Z3, &Z3);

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
    t3 = X2; secp521r1_fe_add(&t3, &Y2);
    t4 = X1; secp521r1_fe_add(&t4, &Y1);
    secp521r1_fe_mul(&t3, &t3, &t4);
    t4 = t0; secp521r1_fe_add(&t4, &t1);
    secp521r1_fe_sub(&t3, &t3, &t4);
    secp521r1_fe_mul(&t4, &Y2, &Z1);
    secp521r1_fe_add(&t4, &Y1);
    secp521r1_fe_mul(&Y3, &X2, &Z1);
    secp521r1_fe_add(&Y3, &X1);
    secp521r1_fe_mul(&Z3, &secp521r1_curve_b, &Z1);
    secp521r1_fe_sub(&X3, &Y3, &Z3);
    Z3 = X3; secp521r1_fe_add(&Z3, &Z3);
    secp521r1_fe_add(&X3, &Z3);
    secp521r1_fe_sub(&Z3, &t1, &X3);
    secp521r1_fe_add(&X3, &t1);
    secp521r1_fe_mul(&Y3, &secp521r1_curve_b, &Y3);
    t1 = Z1; secp521r1_fe_add(&t1, &t1);
    t2 = t1; secp521r1_fe_add(&t2, &Z1);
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

    res.x = X3;
    res.y = Y3;
    res.z = Z3;
    secp521r1_gep_cmov(&res, a, b->infinity);
    *r = res;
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
