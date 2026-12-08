#ifndef SECP521R1_ELLSWIFT_H
#define SECP521R1_ELLSWIFT_H

#include "secp521r1.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SECP521R1_ELLSWIFT_SIZE 132

/** Callback to hash the ElligatorSwift XDH shared x-coordinate and both 132-byte encodings. */
typedef int (*secp521r1_ellswift_xdh_hash_function)(
    unsigned char *output,
    const unsigned char *x66,
    const unsigned char *ell_a132,
    const unsigned char *ell_b132,
    void *data
);

/** Default BIP-324-analog XDH hash function:
 *  tagged_sha512("bip324_ellswift_xonly_ecdh", ell_a132 || ell_b132 || x66) -> 64 bytes. */
SECP521R1_API extern const secp521r1_ellswift_xdh_hash_function secp521r1_ellswift_xdh_hash_function_bip324;

/** Construct a 132-byte uniform ElligatorSwift (SWU-sum) encoding for pubkey.
 *  rnd64 provides 64 bytes of randomness; decode(ell132) recovers pubkey exactly. */
SECP521R1_API int secp521r1_ellswift_encode(
    const secp521r1_context *ctx,
    unsigned char *ell132,
    const secp521r1_pubkey *pubkey,
    const unsigned char *rnd64
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Decode a 132-byte ElligatorSwift encoding into a P-521 public key via SWU(u) + SWU(t).
 *  Returns 0 only if the decoded sum happens to be the point at infinity. */
SECP521R1_API int secp521r1_ellswift_decode(
    const secp521r1_context *ctx,
    secp521r1_pubkey *pubkey,
    const unsigned char *ell132
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Compute a 132-byte uniform ElligatorSwift public key directly from a 66-byte secret key.
 *  auxrnd64 may be NULL. */
SECP521R1_API int secp521r1_ellswift_create(
    const secp521r1_context *ctx,
    unsigned char *ell132,
    const unsigned char *seckey66,
    const unsigned char *auxrnd64
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Perform X-only ECDH over 132-byte ElligatorSwift public keys (party = 0 for A, 1 for B). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ellswift_xdh(
    const secp521r1_context *ctx,
    unsigned char *output,
    const unsigned char *ell_a132,
    const unsigned char *ell_b132,
    const unsigned char *seckey66,
    int party,
    secp521r1_ellswift_xdh_hash_function hashfp,
    void *data
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(5);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_ELLSWIFT_H */
