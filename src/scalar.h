#ifndef SECP521R1_SCALAR_H
#define SECP521R1_SCALAR_H

#include <stdint.h>

/* Scalar modulo the NIST P-521 group order n (521-bit prime):
 *   d[0..7]: 64-bit limbs, d[8]: 9-bit limb (0..511), canonical value in [0, n - 1]. */
typedef struct {
    uint64_t d[9];
} secp521r1_scalar;

static void secp521r1_scalar_clear(secp521r1_scalar *r);
static void secp521r1_scalar_set_int(secp521r1_scalar *r, unsigned int v);
static unsigned int secp521r1_scalar_get_bits(const secp521r1_scalar *a, unsigned int offset, unsigned int count);
static unsigned int secp521r1_scalar_get_bits_var(const secp521r1_scalar *a, unsigned int offset, unsigned int count);

/* Parse 66-byte big-endian scalar, reducing mod n. Sets *overflow = 1 if input >= n. */
static void secp521r1_scalar_set_b66(secp521r1_scalar *r, const unsigned char *bin, int *overflow);
/* Parse 64-byte big-endian hash (512 bits < n; never overflows). */
static void secp521r1_scalar_set_b64(secp521r1_scalar *r, const unsigned char *bin);
/* Reduce 128-byte big-endian uniform value mod n (for bias-free 521-bit nonces). */
static void secp521r1_scalar_set_b128_mod(secp521r1_scalar *r, const unsigned char *bin);
/* Parse 66-byte seckey: returns 1 iff 1 <= key < n. Clears r on failure. */
static int secp521r1_scalar_set_b66_seckey(secp521r1_scalar *r, const unsigned char *bin);
/* Serialize scalar to 66-byte big-endian. */
static void secp521r1_scalar_get_b66(unsigned char *bin, const secp521r1_scalar *a);

static int secp521r1_scalar_add(secp521r1_scalar *r, const secp521r1_scalar *a, const secp521r1_scalar *b);
static void secp521r1_scalar_mul(secp521r1_scalar *r, const secp521r1_scalar *a, const secp521r1_scalar *b);
static void secp521r1_scalar_sqr(secp521r1_scalar *r, const secp521r1_scalar *a);
static void secp521r1_scalar_inverse(secp521r1_scalar *r, const secp521r1_scalar *a);
static void secp521r1_scalar_inverse_var(secp521r1_scalar *r, const secp521r1_scalar *a);
static void secp521r1_scalar_negate(secp521r1_scalar *r, const secp521r1_scalar *a);
static int secp521r1_scalar_is_zero(const secp521r1_scalar *a);
static int secp521r1_scalar_is_high(const secp521r1_scalar *a);
static int secp521r1_scalar_cond_negate(secp521r1_scalar *r, int flag);
static SECP521R1_INLINE int secp521r1_scalar_eq(const secp521r1_scalar *a, const secp521r1_scalar *b);
static void secp521r1_scalar_cmov(secp521r1_scalar *r, const secp521r1_scalar *a, int flag);

#endif /* SECP521R1_SCALAR_H */
