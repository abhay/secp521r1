#ifndef SECP521R1_ECMULT_H
#define SECP521R1_ECMULT_H

#include "group.h"
#include "scalar.h"

typedef struct {
    /* Blinding state for constant-time generator multiplication:
     * ecmult_gen computes (s + blind)*G + initial, where initial = -blind*G. */
    secp521r1_scalar blind;
    secp521r1_gep initial;
    int blinded;
    int built;
} secp521r1_ecmult_gen_context;

static void secp521r1_ecmult_gen_context_init(secp521r1_ecmult_gen_context *ctx);
static void secp521r1_ecmult_gen_context_build(secp521r1_ecmult_gen_context *ctx);
static void secp521r1_ecmult_gen_context_clear(secp521r1_ecmult_gen_context *ctx);
static void secp521r1_ecmult_gen_blind(secp521r1_ecmult_gen_context *ctx, const unsigned char *seed64);

/* Constant-time: r = a * G. */
static void secp521r1_ecmult_gen(const secp521r1_ecmult_gen_context *ctx, secp521r1_gep *r, const secp521r1_scalar *a);

/* Constant-time: r = q * a (for secret scalar q and arbitrary point a). */
static void secp521r1_ecmult_const(secp521r1_gep *r, const secp521r1_ge *a, const secp521r1_scalar *q);

/* Variable-time Jacobian: r = na * a + ng * G (used for signature verification). */
static void secp521r1_ecmult_gej_var(secp521r1_gej *r, const secp521r1_gej *a, const secp521r1_scalar *na, const secp521r1_scalar *ng);

/* Variable-time: r = na * a + ng * G (used for signature verification). */
static void secp521r1_ecmult(secp521r1_gep *r, const secp521r1_gep *a, const secp521r1_scalar *na, const secp521r1_scalar *ng);

#endif /* SECP521R1_ECMULT_H */
