#ifndef SECP521R1_P2MR_H
#define SECP521R1_P2MR_H

#include "secp521r1.h"
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/** Post-quantum leaf version (0xc2, even). */
#define SECP521R1_P2MR_LEAF_VER_PQC 0xc2U

/** Elliptic-curve (P-521) leaf version (0xc4, even). */
#define SECP521R1_P2MR_LEAF_VER_ECC 0xc4U

/** BIP-360 P2MR SegWit witness version (v2 -> Bech32m 'z'). */
#define SECP521R1_P2MR_WITNESS_VERSION 2U

/** Maximum length (including NUL terminator) of a BIP-350 Bech32m P2MR address (90 chars + NUL). */
#define SECP521R1_P2MR_ADDRESS_MAX_LEN 91U

/** Consensus state of the P-521 quantum tripwire state machine. */
typedef struct {
    int triggered;
    int has_trigger_height;
    uint64_t trigger_height;
    uint64_t activation_delay;
} secp521r1_p2mr_tripwire_state;

/** Compute a 32-byte P2MR leaf hash:
 *  tagged_sha512("TapLeaf", leaf_ver || compactSize(script_len) || script)[0..31]. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_leaf_hash(
    const secp521r1_context *ctx,
    unsigned char *out32,
    uint8_t leaf_ver,
    const unsigned char *script,
    size_t script_len
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Compute a 32-byte lexicographically sorted P2MR branch hash:
 *  tagged_sha512("TapBranch", min(a32, b32) || max(a32, b32))[0..31].
 *  Safe when out32 aliases a32 or b32. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_branch_hash(
    const secp521r1_context *ctx,
    unsigned char *out32,
    const unsigned char *a32,
    const unsigned char *b32
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Verify a P2MR Merkle inclusion proof against an expected 32-byte root in constant time.
 *  siblings contains num_siblings contiguous 32-byte sibling hashes (leaf-to-root order).
 *  Returns 1 if the computed root matches expected_root32, 0 otherwise. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_verify_merkle_proof(
    const secp521r1_context *ctx,
    uint8_t leaf_ver,
    const unsigned char *script,
    size_t script_len,
    const unsigned char *siblings,
    size_t num_siblings,
    const unsigned char *expected_root32
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(7);

/** Encode a BIP-360-style keyless P2MR control block: (leaf_ver | 1) || siblings[0..32*num_siblings-1].
 *  Enforces (leaf_ver & 1) == 0. On input *out_len is the capacity of out; on success *out_len is
 *  set to 1 + 32 * num_siblings. Returns 1 on success, 0 on failure. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_encode_control_block(
    unsigned char *out,
    size_t *out_len,
    uint8_t leaf_ver,
    const unsigned char *siblings,
    size_t num_siblings
);

/** Decode a BIP-360-style keyless P2MR control block.
 *  Enforces cb_len >= 1, (cb_len - 1) % 32 == 0, and (cb[0] & 1) == 1.
 *  siblings_out (if non-NULL) is set to cb + 1 (pointing into cb).
 *  Returns 1 on success, 0 on malformed input. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_decode_control_block(
    uint8_t *leaf_ver_out,
    const unsigned char **siblings_out,
    size_t *num_siblings_out,
    const unsigned char *cb,
    size_t cb_len
);

/** Load the verifiably NUMS P-521 quantum tripwire point P_TRIPWIRE.
 *  Returns 1 on success, 0 on invalid arguments. */
SECP521R1_API int secp521r1_p2mr_tripwire_point(
    const secp521r1_context *ctx,
    secp521r1_pubkey *out
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Initialize a P2MR quantum tripwire state in the untriggered state with activation_delay blocks. */
SECP521R1_API void secp521r1_p2mr_tripwire_init(
    secp521r1_p2mr_tripwire_state *st,
    uint64_t activation_delay
);

/** Verify whether d66 is a valid discrete-log witness for P_TRIPWIRE (1 <= d < n and d * G == P_TRIPWIRE).
 *  Returns 1 if valid, 0 otherwise. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_tripwire_valid_witness(
    const secp521r1_context *ctx,
    const unsigned char *d66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Advance the tripwire state machine by one block at height with an optional 66-byte witness.
 *  Strictly monotone: once triggered, never clears or overwrites trigger_height.
 *  Returns 1 on success, 0 on invalid arguments. */
SECP521R1_API int secp521r1_p2mr_tripwire_step_block(
    const secp521r1_context *ctx,
    secp521r1_p2mr_tripwire_state *st,
    uint64_t height,
    const unsigned char *witness_d66_or_null
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2);

/** Consensus leaf spendability predicate at block height:
 *  - SECP521R1_P2MR_LEAF_VER_PQC always returns 1.
 *  - SECP521R1_P2MR_LEAF_VER_ECC returns 0 once triggered and height >= trigger_height + activation_delay, else 1.
 *  - All other leaf versions return 0. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_leaf_allowed(
    const secp521r1_p2mr_tripwire_state *st,
    uint64_t height,
    uint8_t leaf_ver
);

/** Encode a lowercase BIP-350 Bech32m string from a lowercase HRP and 5-bit data values.
 *  On input *out_len is the capacity of out (including NUL); on success *out_len is set to strlen(out).
 *  Returns 1 on success, 0 on invalid arguments or insufficient buffer space. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bech32m_encode(
    char *out,
    size_t *out_len,
    const char *hrp,
    const unsigned char *data5,
    size_t data5_len
);

/** Decode a BIP-350 Bech32m string into a lowercase NUL-terminated HRP and 5-bit data values.
 *  On input *hrp_len is capacity of hrp_out (including NUL) and *data5_len is capacity of data5_out.
 *  On success sets *hrp_len = strlen(hrp_out) and *data5_len = decoded 5-bit count.
 *  Returns 1 on success, 0 on malformed input, mixed case, bad checksum, or insufficient buffers. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_bech32m_decode(
    char *hrp_out,
    size_t *hrp_len,
    unsigned char *data5_out,
    size_t *data5_len,
    const char *str
);

/** Encode a 32-byte P2MR Merkle root as a BIP-350 Bech32m witness-v2 address (e.g. "bc1z...").
 *  Requires 1 <= strlen(hrp) <= 30 with lowercase ASCII [33, 126].
 *  On input *out_len is capacity of out (including NUL); on success sets *out_len = strlen(out).
 *  Returns 1 on success, 0 on invalid arguments or insufficient buffer space. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_address_encode(
    char *out,
    size_t *out_len,
    const char *hrp,
    const unsigned char *root32
);

/** Decode and validate a BIP-350 Bech32m witness-v2 P2MR address against expected_hrp.
 *  Enforces strlen(addr) <= 90, matching lowercase HRP, witness version 2, and strict 5->8 padding.
 *  Returns 1 on success, 0 on invalid address or HRP mismatch. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_p2mr_address_decode(
    unsigned char *root32_out,
    const char *expected_hrp,
    const char *addr
);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_P2MR_H */
