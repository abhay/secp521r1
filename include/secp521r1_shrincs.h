#ifndef SECP521R1_SHRINCS_H
#define SECP521R1_SHRINCS_H

#include "secp521r1.h"
#include "secp521r1_extrakeys.h"

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define SECP521R1_SHRINCS_SEED_SIZE        48
#define SECP521R1_SHRINCS_SECKEY_SIZE      82
#define SECP521R1_SHRINCS_PUBKEY_SIZE      48
#define SECP521R1_SHRINCS_SF_SIG_MIN       548
#define SECP521R1_SHRINCS_SF_SIG_MAX       4619
#define SECP521R1_SHRINCS_SL_SIG_SIZE      5777
#define SECP521R1_SHRINCS_SHAPE_UNBALANCED 0
#define SECP521R1_SHRINCS_SHAPE_BALANCED   1

/** Stateful SHRINCS signer state enforcing strict one-time leaf non-reuse and
 *  irreversible stateless fallback when state is lost or exhausted. */
typedef struct {
    uint8_t shape;
    uint8_t depth;
    uint64_t next_ctr;
    int state_lost;
} secp521r1_shrincs_signer_state;

/** Compute FIPS 180-4 SHA-256 digest of msg (msg may be NULL when msg_len == 0). */
SECP521R1_API int secp521r1_sha256_hash(
    unsigned char *out32,
    const unsigned char *msg,
    size_t msg_len
) SECP521R1_ARG_NONNULL(1);

/** Compute RFC 2104 / FIPS 198-1 HMAC-SHA-256 (key/msg may be NULL when length is 0). */
SECP521R1_API int secp521r1_hmac_sha256_mac(
    unsigned char *out32,
    const unsigned char *key,
    size_t key_len,
    const unsigned char *msg,
    size_t msg_len
) SECP521R1_ARG_NONNULL(1);

/** Compute the 16-byte stateful FXMSS root for (sk_seed16, pk_seed16, shape, depth).
 *  Validates shape in {0, 1} and depth <= 64 when shape == SECP521R1_SHRINCS_SHAPE_BALANCED. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_shrincs_sf_root_gen(
    unsigned char *sf_root16,
    const unsigned char *sk_seed16,
    const unsigned char *pk_seed16,
    uint8_t shape,
    uint8_t depth
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Generate a SHRINCS 82-byte secret key and 48-byte public key from a 48-byte seed. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_shrincs_keygen(
    unsigned char *seckey82,
    unsigned char *pubkey48,
    const unsigned char *seed48,
    uint8_t shape,
    uint8_t depth
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Extract the 48-byte SHRINCS public key from an 82-byte secret key. */
SECP521R1_API int secp521r1_shrincs_pubkey_from_seckey(
    unsigned char *pubkey48,
    const unsigned char *seckey82
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Sign a message with SHRINCS. Uses the stateful FXMSS path when state_ctr_or_null != NULL
 *  and selects a valid leaf; otherwise falls back to the 5,777-byte stateless FIPS 205 path.
 *  Checks *sig_len capacity before writing and writes the resulting (or required) length to *sig_len. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_shrincs_sign(
    unsigned char *sig_out,
    size_t *sig_len,
    const unsigned char *msg,
    size_t msg_len,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *seckey82,
    const uint64_t *state_ctr_or_null,
    const unsigned char *opt_rand16_or_null
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(7);

/** Initialize a stateful SHRINCS signer state for the given FXMSS structure (shape, depth). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_shrincs_signer_init(
    secp521r1_shrincs_signer_state *st,
    uint8_t shape,
    uint8_t depth
) SECP521R1_ARG_NONNULL(1);

/** Permanently mark signer state as lost, forcing all future signatures onto the stateless path. */
SECP521R1_API void secp521r1_shrincs_signer_mark_lost(
    secp521r1_shrincs_signer_state *st
) SECP521R1_ARG_NONNULL(1);

/** Sign using managed signer state, advancing next_ctr before signing to prevent leaf reuse
 *  and falling back to stateless SLH-DSA when state_lost is set or stateful leaves are exhausted. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_shrincs_signer_sign(
    secp521r1_shrincs_signer_state *st,
    unsigned char *sig_out,
    size_t *sig_len,
    const unsigned char *msg,
    size_t msg_len,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *seckey82,
    const unsigned char *opt_rand16_or_null
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(8);

/** Verify a SHRINCS signature (stateful or stateless). Returns 1 if valid, 0 otherwise. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_shrincs_verify(
    const unsigned char *msg,
    size_t msg_len,
    const unsigned char *sig,
    size_t sig_len,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *pubkey48
) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(7);

/** Verify a concatenated Hybrid SHRINCS + P-521 PQC leaf signature.
 *  Returns 1 iff BOTH the SHRINCS signature AND the P-521 BIP-340-style Schnorr signature
 *  (challenge = tagged_sha512("BIP0340/challenge", rx66 || px66 || ctx_bytes || msg) mod n) verify. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_hybrid_pqc_verify(
    const secp521r1_context *ctx_ec,
    const unsigned char *shrincs_pk48,
    const secp521r1_xonly_pubkey *p521_pk,
    const unsigned char *msg,
    size_t msg_len,
    const unsigned char *ctx_bytes,
    size_t ctx_len,
    const unsigned char *shrincs_sig,
    size_t shrincs_sig_len,
    const unsigned char *p521_sig132
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(8) SECP521R1_ARG_NONNULL(10);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_SHRINCS_H */
