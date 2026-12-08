#ifndef SECP521R1_FIELD_H
#define SECP521R1_FIELD_H

#include <stdint.h>

/* Element of F_p where p = 2^521 - 1, represented in radix 2^58:
 *   value = sum_{i=0}^{8} n[i] * 2^(58*i) mod p
 * Normalized invariant: n[0..7] < 2^58, n[8] < 2^57, and value != 2^521 - 1. */
typedef struct {
    uint64_t n[9];
} secp521r1_fe;

#define SECP521R1_FE_CONST(d8, d7, d6, d5, d4, d3, d2, d1, d0) {{ \
    (uint64_t)(d0), (uint64_t)(d1), (uint64_t)(d2), \
    (uint64_t)(d3), (uint64_t)(d4), (uint64_t)(d5), \
    (uint64_t)(d6), (uint64_t)(d7), (uint64_t)(d8) \
}}

static void secp521r1_fe_normalize(secp521r1_fe *r);
static void secp521r1_fe_normalize_weak(secp521r1_fe *r);
static void secp521r1_fe_set_int(secp521r1_fe *r, int a);
static int secp521r1_fe_is_zero(const secp521r1_fe *a);
static int secp521r1_fe_is_odd(const secp521r1_fe *a);
static int secp521r1_fe_equal(const secp521r1_fe *a, const secp521r1_fe *b);
static int secp521r1_fe_cmp_var(const secp521r1_fe *a, const secp521r1_fe *b);

/* Parse 66-byte big-endian field element. Returns 1 if strictly < p, 0 otherwise. */
static int secp521r1_fe_set_b66_limit(secp521r1_fe *r, const unsigned char *a);
/* Parse arbitrary 66-byte big-endian integer and reduce mod p. */
static void secp521r1_fe_set_b66_mod(secp521r1_fe *r, const unsigned char *a);
/* Serialize normalized field element to 66-byte big-endian. */
static void secp521r1_fe_get_b66(unsigned char *r, const secp521r1_fe *a);

static void secp521r1_fe_negate(secp521r1_fe *r, const secp521r1_fe *a);
static void secp521r1_fe_add(secp521r1_fe *r, const secp521r1_fe *a);
static void secp521r1_fe_add_raw(secp521r1_fe *r, const secp521r1_fe *a);
static void secp521r1_fe_sub(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b);
static void secp521r1_fe_sub_raw(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b);
static void secp521r1_fe_mul_int(secp521r1_fe *r, int a);
static void secp521r1_fe_mul_int_raw(secp521r1_fe *r, int a);
static void secp521r1_fe_half(secp521r1_fe *r);
static void secp521r1_fe_mul(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b);
static void secp521r1_fe_sqr(secp521r1_fe *r, const secp521r1_fe *a);
static void secp521r1_fe_inv(secp521r1_fe *r, const secp521r1_fe *a);
static void secp521r1_fe_inv_var(secp521r1_fe *r, const secp521r1_fe *a);
static int secp521r1_fe_sqrt(secp521r1_fe *r, const secp521r1_fe *a);
static void secp521r1_fe_cmov(secp521r1_fe *r, const secp521r1_fe *a, int flag);

#endif /* SECP521R1_FIELD_H */
