#ifndef SECP521R1_BIP32_H
#define SECP521R1_BIP32_H

#include "secp521r1.h"
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/** Hardened child derivation index threshold (2^31). */
#define SECP521R1_BIP32_HARDENED_OFFSET 0x80000000U

/** P-521 BIP-32 Base58Check version prefixes (produce 202-char xprv5/xpub5/tprv5/tpub5 strings). */
#define SECP521R1_BIP32_VERSION_MAINNET_PRV 0x98F620D7U
#define SECP521R1_BIP32_VERSION_MAINNET_PUB 0x98F6AF7EU
#define SECP521R1_BIP32_VERSION_TESTNET_PRV 0x8E005C3AU
#define SECP521R1_BIP32_VERSION_TESTNET_PUB 0x8E00EAE1U

/** Serialized binary payload length for a P-521 BIP-32 extended key (bytes). */
#define SECP521R1_BIP32_SERIALIZED_LEN 144U

/** Maximum Base58Check output buffer size (including NUL terminator) for any 144-byte BIP-32 key. */
#define SECP521R1_BIP32_BASE58_MAX_LEN 204U

/** Maximum raw payload length supported by stack-only Base58Check encode/decode (bytes). */
#define SECP521R1_BASE58CHECK_MAX_PAYLOAD 256U

/** BIP-32-analog extended private key over NIST P-521. */
typedef struct {
    unsigned char key[66];
    unsigned char chain_code[64];
    uint8_t depth;
    unsigned char parent_fp[4];
    uint32_t child_num;
} secp521r1_bip32_xprv;

/** BIP-32-analog extended public key over NIST P-521. */
typedef struct {
    secp521r1_pubkey pubkey;
    unsigned char chain_code[64];
    uint8_t depth;
    unsigned char parent_fp[4];
    uint32_t child_num;
} secp521r1_bip32_xpub;

/** Derive a master extended private key from a seed using HMAC-SHA-512 key "P521 seed".
 *  Returns 1 on success, 0 if the derived key is zero or arguments are invalid. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_master(
    const secp521r1_context *ctx,
    secp521r1_bip32_xprv *out,
    const unsigned char *seed,
    size_t seed_len
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Compute the extended public key corresponding to an extended private key.
 *  Returns 1 on success, 0 if xprv->key is not in [1, n - 1]. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_neuter(
    const secp521r1_context *ctx,
    secp521r1_bip32_xpub *out,
    const secp521r1_bip32_xprv *xprv
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Private child key derivation (CKDpriv) supporting both normal and hardened indices.
 *  Safe when out == parent. Returns 1 on success, 0 on invalid key, depth overflow, or zero tweak/child. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_ckd_priv(
    const secp521r1_context *ctx,
    secp521r1_bip32_xprv *out,
    const secp521r1_bip32_xprv *parent,
    uint32_t index
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Public child key derivation (CKDpub) for non-hardened indices (index < 0x80000000).
 *  Safe when out == parent. Returns 1 on success, 0 on hardened index, depth overflow, or invalid point. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_ckd_pub(
    const secp521r1_context *ctx,
    secp521r1_bip32_xpub *out,
    const secp521r1_bip32_xpub *parent,
    uint32_t index
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Derive an extended private key along a sequence of child indices.
 *  Safe when out == root. Returns 1 on success, 0 if any step fails. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_derive_path_priv(
    const secp521r1_context *ctx,
    secp521r1_bip32_xprv *out,
    const secp521r1_bip32_xprv *root,
    const uint32_t *path,
    size_t path_len
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Derive an extended public key along a sequence of non-hardened child indices.
 *  Safe when out == root. Returns 1 on success, 0 if any step fails or a hardened index is present. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_derive_path_pub(
    const secp521r1_context *ctx,
    secp521r1_bip32_xpub *out,
    const secp521r1_bip32_xpub *root,
    const uint32_t *path,
    size_t path_len
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Encode payload[0..payload_len-1] (up to SECP521R1_BASE58CHECK_MAX_PAYLOAD bytes) as Base58Check.
 *  On input *out_len is capacity of out (including NUL); on success sets *out_len = strlen(out).
 *  Returns 1 on success, 0 on invalid arguments, payload_len > 256, or insufficient buffer space. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_base58check_encode(
    char *out,
    size_t *out_len,
    const unsigned char *payload,
    size_t payload_len
);

/** Decode a Base58Check string, verifying its 4-byte double-SHA256 checksum in constant time.
 *  On input *out_len is capacity of out; on success writes payload (without checksum) and sets *out_len.
 *  Returns 1 on success, 0 on malformed input, bad checksum, or insufficient buffer space. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_base58check_decode(
    unsigned char *out,
    size_t *out_len,
    const char *str
);

/** Serialize a P-521 BIP-32 extended private key to Base58Check (e.g. 202-char "xprv5..." / "tprv5...").
 *  Validates 1 <= key < n in constant time and depth == 0 => parent_fp == 0 && child_num == 0.
 *  Returns 1 on success, 0 on invalid key/metadata or insufficient buffer space. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_xprv_serialize(
    const secp521r1_context *ctx,
    char *out,
    size_t *out_len,
    const secp521r1_bip32_xprv *xprv,
    uint32_t version
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Parse a Base58Check-encoded P-521 BIP-32 extended private key.
 *  Writes the 4-byte version to *version_out if non-NULL. Zeroes out on failure.
 *  Returns 1 on success, 0 on malformed input, bad checksum, or invalid key/metadata. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_xprv_parse(
    const secp521r1_context *ctx,
    secp521r1_bip32_xprv *out,
    uint32_t *version_out,
    const char *str
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(4);

/** Serialize a P-521 BIP-32 extended public key to Base58Check (e.g. 202-char "xpub5..." / "tpub5...").
 *  Validates pubkey and depth == 0 => parent_fp == 0 && child_num == 0.
 *  Returns 1 on success, 0 on invalid key/metadata or insufficient buffer space. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_xpub_serialize(
    const secp521r1_context *ctx,
    char *out,
    size_t *out_len,
    const secp521r1_bip32_xpub *xpub,
    uint32_t version
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Parse a Base58Check-encoded P-521 BIP-32 extended public key.
 *  Writes the 4-byte version to *version_out if non-NULL. Zeroes out on failure.
 *  Returns 1 on success, 0 on malformed input, bad checksum, or invalid key/metadata. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bip32_xpub_parse(
    const secp521r1_context *ctx,
    secp521r1_bip32_xpub *out,
    uint32_t *version_out,
    const char *str
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(4);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_BIP32_H */
