#ifndef SECP521R1_H
#define SECP521R1_H

#ifdef __cplusplus
extern "C" {
#endif

#include <stddef.h>

/* Core size constants for NIST P-521 (secp521r1) with SHA-512. */
#define SECP521R1_FIELD_SIZE               66
#define SECP521R1_SCALAR_SIZE              66
#define SECP521R1_HASH_SIZE                64
#define SECP521R1_PUBKEY_COMPRESSED_SIZE   67
#define SECP521R1_PUBKEY_UNCOMPRESSED_SIZE 133
#define SECP521R1_SIG_COMPACT_SIZE         132
#define SECP521R1_SIG_DER_MAX_SIZE         139

#ifndef SECP521R1_API
# if defined(_WIN32)
#  ifdef SECP521R1_BUILD
#   define SECP521R1_API __declspec(dllexport)
#  else
#   define SECP521R1_API
#  endif
# elif defined(__GNUC__) && (__GNUC__ >= 4) && defined(SECP521R1_BUILD)
#  define SECP521R1_API __attribute__ ((visibility ("default")))
# else
#  define SECP521R1_API
# endif
#endif

#ifndef SECP521R1_WARN_UNUSED_RESULT
# if defined(__GNUC__) && (__GNUC__ >= 4)
#  define SECP521R1_WARN_UNUSED_RESULT __attribute__ ((__warn_unused_result__))
# else
#  define SECP521R1_WARN_UNUSED_RESULT
# endif
#endif

#ifndef SECP521R1_ARG_NONNULL
/* Disable nonnull attribute during library build so compilers cannot optimize away
 * runtime ARG_CHECK(ptr != NULL) guards (or reject them with -Werror=nonnull-compare). */
# if !defined(SECP521R1_BUILD) && defined(__GNUC__) && (__GNUC__ >= 4)
#  define SECP521R1_ARG_NONNULL(_x) __attribute__ ((__nonnull__(_x)))
# else
#  define SECP521R1_ARG_NONNULL(_x)
# endif
#endif

/** Opaque context object. */
typedef struct secp521r1_context_struct secp521r1_context;

/** Opaque parsed public key (132 bytes internal affine representation). */
typedef struct {
    unsigned char data[132];
} secp521r1_pubkey;

/** Opaque parsed ECDSA signature (132 bytes internal r || s representation). */
typedef struct {
    unsigned char data[132];
} secp521r1_ecdsa_signature;

/** Nonce generation callback for ECDSA signing.
 *  Writes a 66-byte big-endian nonce to nonce66. Returns 1 on success, 0 on failure. */
typedef int (*secp521r1_nonce_function)(
    unsigned char *nonce66,
    const unsigned char *msg64,
    const unsigned char *key66,
    const unsigned char *algo16,
    void *data,
    unsigned int attempt
);

/* Context creation flags (preserved for libsecp256k1 API compatibility). */
#define SECP521R1_FLAGS_TYPE_MASK ((1 << 8) - 1)
#define SECP521R1_FLAGS_TYPE_CONTEXT (1 << 0)
#define SECP521R1_FLAGS_TYPE_COMPRESSION (1 << 1)
#define SECP521R1_FLAGS_BIT_CONTEXT_VERIFY (1 << 8)
#define SECP521R1_FLAGS_BIT_CONTEXT_SIGN (1 << 9)
#define SECP521R1_FLAGS_BIT_COMPRESSION (1 << 8)

#define SECP521R1_CONTEXT_NONE   (SECP521R1_FLAGS_TYPE_CONTEXT)
#define SECP521R1_CONTEXT_VERIFY (SECP521R1_FLAGS_TYPE_CONTEXT | SECP521R1_FLAGS_BIT_CONTEXT_VERIFY)
#define SECP521R1_CONTEXT_SIGN   (SECP521R1_FLAGS_TYPE_CONTEXT | SECP521R1_FLAGS_BIT_CONTEXT_SIGN)

#define SECP521R1_EC_COMPRESSED   (SECP521R1_FLAGS_TYPE_COMPRESSION | SECP521R1_FLAGS_BIT_COMPRESSION)
#define SECP521R1_EC_UNCOMPRESSED (SECP521R1_FLAGS_TYPE_COMPRESSION)

/** Static read-only context usable without heap allocation (not randomizable). */
SECP521R1_API extern const secp521r1_context *const secp521r1_context_static;

/** Create a secp521r1 context object. */
SECP521R1_API secp521r1_context *secp521r1_context_create(
    unsigned int flags
) SECP521R1_WARN_UNUSED_RESULT;

/** Clone a secp521r1 context object. */
SECP521R1_API secp521r1_context *secp521r1_context_clone(
    const secp521r1_context *ctx
) SECP521R1_ARG_NONNULL(1) SECP521R1_WARN_UNUSED_RESULT;

/** Destroy a secp521r1 context object (NULL is a no-op). */
SECP521R1_API void secp521r1_context_destroy(
    secp521r1_context *ctx
);

/** Set illegal-argument callback on a context. */
SECP521R1_API void secp521r1_context_set_illegal_callback(
    secp521r1_context *ctx,
    void (*fun)(const char *message, void *data),
    const void *data
) SECP521R1_ARG_NONNULL(1);

/** Set internal-error callback on a context. */
SECP521R1_API void secp521r1_context_set_error_callback(
    secp521r1_context *ctx,
    void (*fun)(const char *message, void *data),
    const void *data
) SECP521R1_ARG_NONNULL(1);

/** Randomize the context blinding using 64 bytes of fresh entropy (or NULL to reset). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_context_randomize(
    secp521r1_context *ctx,
    const unsigned char *seed64
) SECP521R1_ARG_NONNULL(1);

/** Parse a 67-byte compressed or 133-byte uncompressed/hybrid public key. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_pubkey_parse(
    const secp521r1_context *ctx,
    secp521r1_pubkey *pubkey,
    const unsigned char *input,
    size_t inputlen
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Serialize a public key to 67-byte compressed or 133-byte uncompressed format. */
SECP521R1_API int secp521r1_ec_pubkey_serialize(
    const secp521r1_context *ctx,
    unsigned char *output,
    size_t *outputlen,
    const secp521r1_pubkey *pubkey,
    unsigned int flags
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Compare two public keys lexicographically by compressed serialization. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_pubkey_cmp(
    const secp521r1_context *ctx,
    const secp521r1_pubkey *pubkey1,
    const secp521r1_pubkey *pubkey2
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Parse an ECDSA signature in strict ASN.1 DER format. */
SECP521R1_API int secp521r1_ecdsa_signature_parse_der(
    const secp521r1_context *ctx,
    secp521r1_ecdsa_signature *sig,
    const unsigned char *input,
    size_t inputlen
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Parse an ECDSA signature in 132-byte compact (r || s) format. */
SECP521R1_API int secp521r1_ecdsa_signature_parse_compact(
    const secp521r1_context *ctx,
    secp521r1_ecdsa_signature *sig,
    const unsigned char *input132
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Serialize an ECDSA signature to strict ASN.1 DER format (up to 139 bytes). */
SECP521R1_API int secp521r1_ecdsa_signature_serialize_der(
    const secp521r1_context *ctx,
    unsigned char *output,
    size_t *outputlen,
    const secp521r1_ecdsa_signature *sig
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Serialize an ECDSA signature to 132-byte compact (r || s) format. */
SECP521R1_API int secp521r1_ecdsa_signature_serialize_compact(
    const secp521r1_context *ctx,
    unsigned char *output132,
    const secp521r1_ecdsa_signature *sig
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Verify an ECDSA signature (requires low-S normalized signature; returns 1 if valid). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ecdsa_verify(
    const secp521r1_context *ctx,
    const secp521r1_ecdsa_signature *sig,
    const unsigned char *msghash64,
    const secp521r1_pubkey *pubkey
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Normalize an ECDSA signature to lower-S form. Returns 1 if it was high-S, 0 if already low-S. */
SECP521R1_API int secp521r1_ecdsa_signature_normalize(
    const secp521r1_context *ctx,
    secp521r1_ecdsa_signature *sigout,
    const secp521r1_ecdsa_signature *sigin
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(3);

/** RFC 6979 HMAC-SHA-512 deterministic nonce function for NIST P-521. */
SECP521R1_API extern const secp521r1_nonce_function secp521r1_nonce_function_rfc6979;

/** Default ECDSA nonce function (alias for RFC 6979 HMAC-SHA-512). */
SECP521R1_API extern const secp521r1_nonce_function secp521r1_nonce_function_default;

/** Create an ECDSA signature over a 64-byte SHA-512 message hash. */
SECP521R1_API int secp521r1_ecdsa_sign(
    const secp521r1_context *ctx,
    secp521r1_ecdsa_signature *sig,
    const unsigned char *msghash64,
    const unsigned char *seckey66,
    secp521r1_nonce_function noncefp,
    const void *ndata
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Verify that a 66-byte secret key is valid (1 <= seckey < n). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_seckey_verify(
    const secp521r1_context *ctx,
    const unsigned char *seckey66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Compute the public key corresponding to a 66-byte secret key. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_pubkey_create(
    const secp521r1_context *ctx,
    secp521r1_pubkey *pubkey,
    const unsigned char *seckey66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Negate a 66-byte secret key in place (mod n). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_seckey_negate(
    const secp521r1_context *ctx,
    unsigned char *seckey66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Negate a public key in place. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_pubkey_negate(
    const secp521r1_context *ctx,
    secp521r1_pubkey *pubkey
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Tweak a 66-byte secret key by adding tweak66 (mod n). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_seckey_tweak_add(
    const secp521r1_context *ctx,
    unsigned char *seckey66,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Tweak a public key by adding tweak66 * G. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_pubkey_tweak_add(
    const secp521r1_context *ctx,
    secp521r1_pubkey *pubkey,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Tweak a 66-byte secret key by multiplying by tweak66 (mod n). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_seckey_tweak_mul(
    const secp521r1_context *ctx,
    unsigned char *seckey66,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Tweak a public key by multiplying by tweak66. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_pubkey_tweak_mul(
    const secp521r1_context *ctx,
    secp521r1_pubkey *pubkey,
    const unsigned char *tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Sum n public keys into out. Returns 0 if the sum is the point at infinity. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_ec_pubkey_combine(
    const secp521r1_context *ctx,
    secp521r1_pubkey *out,
    const secp521r1_pubkey *const *ins,
    size_t n
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Compute a BIP-340-style tagged SHA-512 hash: SHA512(SHA512(tag) || SHA512(tag) || msg). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_tagged_sha512(
    const secp521r1_context *ctx,
    unsigned char *hash64,
    const unsigned char *tag,
    size_t taglen,
    const unsigned char *msg,
    size_t msglen
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(5);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_H */
