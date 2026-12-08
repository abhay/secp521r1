#ifndef SECP521R1_ECDH_H
#define SECP521R1_ECDH_H

#include "secp521r1.h"

#ifdef __cplusplus
extern "C" {
#endif

/** Callback to hash the shared point coordinates (x66, y66) into output.
 *  Returns 1 on success, 0 on failure. */
typedef int (*secp521r1_ecdh_hash_function)(
    unsigned char *output,
    const unsigned char *x66,
    const unsigned char *y66,
    void *data
);

/** Default ECDH hash function: SHA-512(prefix_byte || x66) -> 64 bytes,
 *  where prefix_byte is 0x02 if y is even and 0x03 if y is odd. */
SECP521R1_API extern const secp521r1_ecdh_hash_function secp521r1_ecdh_hash_function_sha512;

/** Alias for secp521r1_ecdh_hash_function_sha512. */
SECP521R1_API extern const secp521r1_ecdh_hash_function secp521r1_ecdh_hash_function_default;

/** Compute an EC Diffie-Hellman secret in constant time.
 *  Writes 64 bytes to output when using the default hash function (hashfp == NULL). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ecdh(
    const secp521r1_context *ctx,
    unsigned char *output,
    const secp521r1_pubkey *pubkey,
    const unsigned char *seckey66,
    secp521r1_ecdh_hash_function hashfp,
    void *data
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_ECDH_H */
