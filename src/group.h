#ifndef SECP521R1_GROUP_H
#define SECP521R1_GROUP_H

#include "field.h"

/* Affine point on NIST P-521 (y^2 = x^3 - 3x + b mod (2^521 - 1)). */
typedef struct {
    secp521r1_fe x;
    secp521r1_fe y;
    int infinity;
} secp521r1_ge;

/* Homogeneous projective point (X : Y : Z) representing (X/Z, Y/Z).
 * Point at infinity is canonically (0 : 1 : 0) (any point with Z == 0).
 * Renes-Costello-Batina (2015) complete formulas handle all edge cases
 * (P + Q, P + P, P + (-P), P + O, O + O) with zero branches. */
typedef struct {
    secp521r1_fe x;
    secp521r1_fe y;
    secp521r1_fe z;
} secp521r1_gep;

/* Compact affine storage (132 bytes = 66B x || 66B y, big-endian). */
typedef struct {
    unsigned char data[132];
} secp521r1_ge_storage;

static const secp521r1_fe secp521r1_curve_b;
static const secp521r1_ge secp521r1_ge_const_g;

static void secp521r1_ge_set_xy(secp521r1_ge *r, const secp521r1_fe *x, const secp521r1_fe *y);
static int secp521r1_ge_set_xo_var(secp521r1_ge *r, const secp521r1_fe *x, int odd);
static int secp521r1_ge_is_infinity(const secp521r1_ge *a);
static int secp521r1_ge_is_valid_var(const secp521r1_ge *a);
static void secp521r1_ge_neg(secp521r1_ge *r, const secp521r1_ge *a);
static void secp521r1_ge_set_infinity(secp521r1_ge *r);
static void secp521r1_ge_clear(secp521r1_ge *r);
static void secp521r1_ge_cmov(secp521r1_ge *r, const secp521r1_ge *a, int flag);

static void secp521r1_gep_set_infinity(secp521r1_gep *r);
static void secp521r1_gep_set_ge(secp521r1_gep *r, const secp521r1_ge *a);
static int secp521r1_gep_is_infinity(const secp521r1_gep *a);
static void secp521r1_gep_neg(secp521r1_gep *r, const secp521r1_gep *a);
static void secp521r1_gep_clear(secp521r1_gep *r);
static void secp521r1_gep_cmov(secp521r1_gep *r, const secp521r1_gep *a, int flag);

static void secp521r1_ge_set_gep(secp521r1_ge *r, const secp521r1_gep *a);
static void secp521r1_gep_double(secp521r1_gep *r, const secp521r1_gep *a);
static void secp521r1_gep_add(secp521r1_gep *r, const secp521r1_gep *a, const secp521r1_gep *b);
static void secp521r1_gep_add_ge(secp521r1_gep *r, const secp521r1_gep *a, const secp521r1_ge *b);

static void secp521r1_ge_to_storage(secp521r1_ge_storage *r, const secp521r1_ge *a);
static void secp521r1_ge_from_storage(secp521r1_ge *r, const secp521r1_ge_storage *a);

#endif /* SECP521R1_GROUP_H */
