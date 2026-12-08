#ifndef SECP521R1_BIP32_H
#define SECP521R1_BIP32_H

#include "secp521r1.h"
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/** Hardened child derivation index threshold (2^31). */
#define SECP521R1_BIP32_HARDENED_OFFSET 0x80000000U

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

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_BIP32_H */
