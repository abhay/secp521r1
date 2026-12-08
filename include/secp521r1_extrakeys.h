#ifndef SECP521R1_EXTRAKEYS_H
#define SECP521R1_EXTRAKEYS_H

#include "secp521r1.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SECP521R1_XONLY_PUBKEY_SIZE 66

/** Opaque x-only public key (66-byte x coordinate with implicit even y). */
typedef struct {
    unsigned char data[132];
} secp521r1_xonly_pubkey;

/** Opaque keypair (66B secret key + 132B public key). */
typedef struct {
    unsigned char data[198];
} secp521r1_keypair;

/** Parse a 66-byte x-only public key (lifts x to point with even y). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_xonly_pubkey_parse(
    const secp521r1_context *ctx,
    secp521r1_xonly_pubkey *pubkey,
    const unsigned char *input66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Serialize an x-only public key into 66 bytes. */
SECP521R1_API int secp521r1_xonly_pubkey_serialize(
    const secp521r1_context *ctx,
    unsigned char *output66,
    const secp521r1_xonly_pubkey *pubkey
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Compare two x-only public keys lexicographically. */
SECP521R1_API int secp521r1_xonly_pubkey_cmp(
    const secp521r1_context *ctx,
    const secp521r1_xonly_pubkey *pk1,
    const secp521r1_xonly_pubkey *pk2
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Convert a secp521r1_pubkey into an x-only pubkey; sets *pk_parity to 1 if y was negated (odd). */
SECP521R1_API int secp521r1_xonly_pubkey_from_pubkey(
    const secp521r1_context *ctx,
    secp521r1_xonly_pubkey *xonly_pubkey,
    int *pk_parity,
    const secp521r1_pubkey *pubkey
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(4);

/** Tweak an x-only pubkey by adding tweak66 * G, outputting a full secp521r1_pubkey. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_xonly_pubkey_tweak_add(
    const secp521r1_context *ctx,
    secp521r1_pubkey *output_pubkey,
    const secp521r1_xonly_pubkey *internal_pubkey,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Verify that tweaked_pubkey66 with parity tweaked_pk_parity equals internal_pubkey + tweak66 * G. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_xonly_pubkey_tweak_add_check(
    const secp521r1_context *ctx,
    const unsigned char *tweaked_pubkey66,
    int tweaked_pk_parity,
    const secp521r1_xonly_pubkey *internal_pubkey,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(5);

/** Create a keypair from a 66-byte secret key. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_keypair_create(
    const secp521r1_context *ctx,
    secp521r1_keypair *keypair,
    const unsigned char *seckey66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Extract the 66-byte secret key from a keypair. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_keypair_sec(
    const secp521r1_context *ctx,
    unsigned char *seckey66,
    const secp521r1_keypair *keypair
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Extract the full public key from a keypair. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_keypair_pub(
    const secp521r1_context *ctx,
    secp521r1_pubkey *pubkey,
    const secp521r1_keypair *keypair
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Extract the x-only public key (and optional parity) from a keypair. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_keypair_xonly_pub(
    const secp521r1_context *ctx,
    secp521r1_xonly_pubkey *pubkey,
    int *pk_parity,
    const secp521r1_keypair *keypair
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(4);

/** Tweak a keypair by first negating if y is odd, then adding tweak66 (mod n). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_keypair_xonly_tweak_add(
    const secp521r1_context *ctx,
    secp521r1_keypair *keypair,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_EXTRAKEYS_H */
