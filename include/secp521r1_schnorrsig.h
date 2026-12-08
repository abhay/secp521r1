#ifndef SECP521R1_SCHNORRSIG_H
#define SECP521R1_SCHNORRSIG_H

#include "secp521r1.h"
#include "secp521r1_extrakeys.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SECP521R1_SCHNORRSIG_SIZE 132

/** Hardened nonce function for BIP-340-style Schnorr signatures over P-521 / SHA-512.
 *  Writes a full 521-bit (66-byte) uniform nonce to nonce66. */
typedef int (*secp521r1_nonce_function_hardened)(
    unsigned char *nonce66,
    const unsigned char *msg,
    size_t msglen,
    const unsigned char *key66,
    const unsigned char *xonly_pk66,
    const unsigned char *algo,
    size_t algolen,
    void *data
);

/** Default BIP-340-analog hardened nonce function using SHA-512 (expanded to 1024 bits mod n). */
SECP521R1_API extern const secp521r1_nonce_function_hardened secp521r1_nonce_function_bip340;

/** Extra parameters for secp521r1_schnorrsig_sign_custom. */
typedef struct {
    unsigned char magic[4];
    secp521r1_nonce_function_hardened noncefp;
    void *ndata;
} secp521r1_schnorrsig_extraparams;

#define SECP521R1_SCHNORRSIG_EXTRAPARAMS_MAGIC { 0xda, 0x6f, 0xb3, 0x8c }
#define SECP521R1_SCHNORRSIG_EXTRAPARAMS_INIT { \
    SECP521R1_SCHNORRSIG_EXTRAPARAMS_MAGIC, \
    NULL, \
    NULL \
}

/** Create a 132-byte Schnorr signature over a 64-byte message (aux_rand64 may be NULL). */
SECP521R1_API int secp521r1_schnorrsig_sign64(
    const secp521r1_context *ctx,
    unsigned char *sig132,
    const unsigned char *msg64,
    const secp521r1_keypair *keypair,
    const unsigned char *aux_rand64
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Create a 132-byte Schnorr signature over an arbitrary-length message. */
SECP521R1_API int secp521r1_schnorrsig_sign_custom(
    const secp521r1_context *ctx,
    unsigned char *sig132,
    const unsigned char *msg,
    size_t msglen,
    const secp521r1_keypair *keypair,
    secp521r1_schnorrsig_extraparams *extraparams
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(5);

/** Verify a 132-byte Schnorr signature over an arbitrary-length message. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_schnorrsig_verify(
    const secp521r1_context *ctx,
    const unsigned char *sig132,
    const unsigned char *msg,
    size_t msglen,
    const secp521r1_xonly_pubkey *pubkey
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(5);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_SCHNORRSIG_H */
