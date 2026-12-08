#ifndef SECP521R1_SILENTPAYMENTS_H
#define SECP521R1_SILENTPAYMENTS_H

#include "secp521r1.h"
#include "secp521r1_extrakeys.h"
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/** A Silent Payments recipient (BIP-352 analog for P-521 / SHA-512). */
typedef struct {
    secp521r1_pubkey scan_pubkey;
    secp521r1_pubkey spend_pubkey;
    size_t index;
} secp521r1_silentpayments_recipient;

/** Compute a label tweak scalar: m_tweak = tagged_sha512("BIP0352/Label", b_scan66 || be32(label)). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_silentpayments_recipient_create_label_tweak(
    const secp521r1_context *ctx,
    unsigned char *label_tweak66,
    const unsigned char *scan_seckey66,
    uint32_t label
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3);

/** Compute a labeled spend pubkey: B_m = B_spend + label_tweak66 * G. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_silentpayments_recipient_create_labeled_spend_pubkey(
    const secp521r1_context *ctx,
    secp521r1_pubkey *labeled_spend_pubkey,
    const secp521r1_pubkey *spend_pubkey,
    const unsigned char *label_tweak66
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Sender: derive x-only output public keys for n_recipients from input secret keys and smallest outpoint.
 *  Recipients sharing the same scan_pubkey receive incrementing k = 0, 1, ... in recipient order.
 *  outputs[recipients[i]->index] receives the output key for recipients[i]. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_silentpayments_sender_create_outputs(
    const secp521r1_context *ctx,
    secp521r1_xonly_pubkey **outputs,
    const secp521r1_silentpayments_recipient *const *recipients,
    size_t n_recipients,
    const unsigned char *smallest_outpoint,
    size_t smallest_outpoint_len,
    const unsigned char *const *seckeys66,
    size_t n_seckeys
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(5) SECP521R1_ARG_NONNULL(7);

/** Recipient: compute ECDH shared secret point = (input_hash * b_scan) * sum(input_pubkeys). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_silentpayments_recipient_create_shared_secret(
    const secp521r1_context *ctx,
    secp521r1_pubkey *shared_secret,
    const unsigned char *scan_seckey66,
    const secp521r1_pubkey *const *input_pubkeys,
    size_t n_input_pubkeys,
    const unsigned char *smallest_outpoint,
    size_t smallest_outpoint_len
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(6);

/** Recipient: derive the k-th x-only output pubkey from shared_secret and spend_pubkey. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_silentpayments_recipient_create_output_pubkey(
    const secp521r1_context *ctx,
    secp521r1_xonly_pubkey *output_pubkey,
    const secp521r1_pubkey *shared_secret,
    const secp521r1_pubkey *spend_pubkey,
    uint32_t k
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Recipient: derive the 66-byte spending secret key for output k (and optional label_tweak66). */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_silentpayments_recipient_create_spend_seckey(
    const secp521r1_context *ctx,
    unsigned char *output_seckey66,
    const secp521r1_pubkey *shared_secret,
    const unsigned char *spend_seckey66,
    const unsigned char *label_tweak66,
    uint32_t k
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4);

/** Recipient: scan tx_outputs against shared_secret, spend_pubkey, and optional label_pubkeys (L_m = m_tweak * G).
 *  For each matched output:
 *    - found_tx_indices[m] = index in tx_outputs
 *    - found_k[m]          = matched counter k
 *    - found_label_idx[m]  = index in label_pubkeys, or -1 if unlabeled
 *  *n_found must be initialized to the capacity of the output arrays, and is updated to the match count. */
SECP521R1_API SECP521R1_WARN_UNUSED_RESULT int secp521r1_silentpayments_recipient_scan_outputs(
    const secp521r1_context *ctx,
    size_t *found_tx_indices,
    uint32_t *found_k,
    int *found_label_idx,
    size_t *n_found,
    const secp521r1_xonly_pubkey *const *tx_outputs,
    size_t n_tx_outputs,
    const secp521r1_pubkey *shared_secret,
    const secp521r1_pubkey *spend_pubkey,
    const secp521r1_pubkey *const *label_pubkeys,
    size_t n_labels
) SECP521R1_ARG_NONNULL(1) SECP521R1_ARG_NONNULL(2) SECP521R1_ARG_NONNULL(3) SECP521R1_ARG_NONNULL(4) SECP521R1_ARG_NONNULL(5) SECP521R1_ARG_NONNULL(6) SECP521R1_ARG_NONNULL(8) SECP521R1_ARG_NONNULL(9);

#ifdef __cplusplus
}
#endif

#endif /* SECP521R1_SILENTPAYMENTS_H */
