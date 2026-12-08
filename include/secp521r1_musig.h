#ifndef SECP521R1_MUSIG_H
#define SECP521R1_MUSIG_H

#include "secp521r1.h"
#include "secp521r1_extrakeys.h"

#ifdef __cplusplus
extern "C" {
#endif

#define SECP521R1_MUSIG_PUBNONCE_SIZE   134
#define SECP521R1_MUSIG_AGGNONCE_SIZE   134
#define SECP521R1_MUSIG_PARTIALSIG_SIZE 66

/** Opaque KeyAgg cache (stores aggregated key, second key, list hash, and accumulated tweaks). */
typedef struct {
    unsigned char data[340];
} secp521r1_musig_keyagg_cache;

/** Opaque secret nonce (MUST be kept secret and NEVER reused; zeroized on partial_sign). */
typedef struct {
    unsigned char data[268];
} secp521r1_musig_secnonce;

/** Opaque public nonce (pair of points R1, R2). */
typedef struct {
    unsigned char data[268];
} secp521r1_musig_pubnonce;

/** Opaque aggregated public nonce. */
typedef struct {
    unsigned char data[270];
} secp521r1_musig_aggnonce;

/** Opaque MuSig2 signing session. */
typedef struct {
    unsigned char data[272];
} secp521r1_musig_session;

/** Opaque MuSig2 partial signature. */
typedef struct {
    unsigned char data[70];
} secp521r1_musig_partial_sig;

/** Parse a 134-byte serialized public nonce. */
SECP521R1_API int secp521r1_musig_pubnonce_parse(
    const secp521r1_context *ctx,
    secp521r1_musig_pubnonce *nonce,
    const unsigned char *in134
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Serialize a public nonce into 134 bytes (67B compressed R1 || 67B compressed R2). */
SECP521R1_API int secp521r1_musig_pubnonce_serialize(
    const secp521r1_context *ctx,
    unsigned char *out134,
    const secp521r1_musig_pubnonce *nonce
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Parse a 134-byte serialized aggregate nonce (67 zero bytes denotes point at infinity). */
SECP521R1_API int secp521r1_musig_aggnonce_parse(
    const secp521r1_context *ctx,
    secp521r1_musig_aggnonce *nonce,
    const unsigned char *in134
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Serialize an aggregate nonce into 134 bytes. */
SECP521R1_API int secp521r1_musig_aggnonce_serialize(
    const secp521r1_context *ctx,
    unsigned char *out134,
    const secp521r1_musig_aggnonce *nonce
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Parse a 66-byte partial signature. */
SECP521R1_API int secp521r1_musig_partial_sig_parse(
    const secp521r1_context *ctx,
    secp521r1_musig_partial_sig *sig,
    const unsigned char *in66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Serialize a partial signature into 66 bytes. */
SECP521R1_API int secp521r1_musig_partial_sig_serialize(
    const secp521r1_context *ctx,
    unsigned char *out66,
    const secp521r1_musig_partial_sig *sig
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Aggregate n_pubkeys public keys into an x-only aggregate pubkey and keyagg cache. */
SECP521R1_API int secp521r1_musig_pubkey_agg(
    const secp521r1_context *ctx,
    secp521r1_xonly_pubkey *agg_pk,
    secp521r1_musig_keyagg_cache *keyagg_cache,
    const secp521r1_pubkey *const *pubkeys,
    size_t n_pubkeys
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(4);

/** Obtain the current full (non-x-only) aggregate public key from a keyagg cache. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_musig_pubkey_get(
    const secp521r1_context *ctx,
    secp521r1_pubkey *agg_pk,
    const secp521r1_musig_keyagg_cache *keyagg_cache
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Apply a plain EC tweak (Q' = Q + tweak66 * G) to a keyagg cache. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_musig_pubkey_ec_tweak_add(
    const secp521r1_context *ctx,
    secp521r1_pubkey *output_pubkey,
    secp521r1_musig_keyagg_cache *keyagg_cache,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Apply an x-only tweak (negating Q if y is odd, then Q' = Q + tweak66 * G) to a keyagg cache. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_musig_pubkey_xonly_tweak_add(
    const secp521r1_context *ctx,
    secp521r1_pubkey *output_pubkey,
    secp521r1_musig_keyagg_cache *keyagg_cache,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Generate a fresh secret/public nonce pair using 64 bytes of fresh session randomness. */
SECP521R1_API int secp521r1_musig_nonce_gen(
    const secp521r1_context *ctx,
    secp521r1_musig_secnonce *secnonce,
    secp521r1_musig_pubnonce *pubnonce,
    unsigned char *session_secrand64,
    const unsigned char *seckey66,
    const secp521r1_pubkey *pubkey,
    const unsigned char *msg64,
    const secp521r1_musig_keyagg_cache *keyagg_cache,
    const unsigned char *extra_input64
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(6);

/** Aggregate n_pubnonces public nonces into an aggregate nonce. */
SECP521R1_API int secp521r1_musig_nonce_agg(
    const secp521r1_context *ctx,
    secp521r1_musig_aggnonce *aggnonce,
    const secp521r1_musig_pubnonce *const *pubnonces,
    size_t n_pubnonces
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Process aggregate nonce, 64-byte message, and keyagg cache to initialize a signing session. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_musig_nonce_process(
    const secp521r1_context *ctx,
    secp521r1_musig_session *session,
    const secp521r1_musig_aggnonce *aggnonce,
    const unsigned char *msg64,
    const secp521r1_musig_keyagg_cache *keyagg_cache
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(5);

/** Create a partial signature (zeroizes secnonce unconditionally to prevent reuse). */
SECP521R1_API int secp521r1_musig_partial_sign(
    const secp521r1_context *ctx,
    secp521r1_musig_partial_sig *partial_sig,
    secp521r1_musig_secnonce *secnonce,
    const secp521r1_keypair *keypair,
    const secp521r1_musig_keyagg_cache *keyagg_cache,
    const secp521r1_musig_session *session
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(5) SECP521R1_ARG_NONNULL(6);

/** Verify a signer's partial signature. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_musig_partial_sig_verify(
    const secp521r1_context *ctx,
    const secp521r1_musig_partial_sig *partial_sig,
    const secp521r1_musig_pubnonce *pubnonce,
    const secp521r1_pubkey *pubkey,
    const secp521r1_musig_keyagg_cache *keyagg_cache,
    const secp521r1_musig_session *session
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(5) SECP521R1_ARG_NONNULL(6);

/** Aggregate partial signatures into a standard 132-byte Schnorr signature. */
SECP521R1_API int secp521r1_musig_partial_sig_agg(
    const secp521r1_context *ctx,
    unsigned char *sig132,
    const secp521r1_musig_session *session,
    const secp521r1_musig_partial_sig *const *partial_sigs,
    size_t n_sigs
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_MUSIG_H */
