#ifndef SECP521R1_MODULE_SHRINCS_MAIN_H
#define SECP521R1_MODULE_SHRINCS_MAIN_H

#include "../../../include/secp521r1_shrincs.h"
#include "../../hash.h"
#include "../../sha256_impl.h"
#include "../../spec_generated.h"
#include "../../util.h"

/* Derived SHRINCS parameter constants (all sourced from spec_generated.h). */
#define SECP521R1_SHRINCS_N                        16U
#define SECP521R1_SHRINCS_WOTS_TW_CHECKSUM_MAX     (SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT1 * 15U)
#define SECP521R1_SHRINCS_SPHX_XMSS_SIG_SIZE       (SECP521R1_SPEC_SHRINCS_WOTS_TW_CHAINS_SZ + 16U * SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H)
#define SECP521R1_SHRINCS_HT_SIG_SIZE              (SECP521R1_SPEC_SHRINCS_SPHX_LAYERS * SECP521R1_SHRINCS_SPHX_XMSS_SIG_SIZE)
#define SECP521R1_SHRINCS_FORS_DIGEST_SIZE         ((SECP521R1_SPEC_SHRINCS_SPHX_FORS_K * SECP521R1_SPEC_SHRINCS_SPHX_FORS_H + 7U) / 8U)
#define SECP521R1_SHRINCS_FORS_SIG_SIZE            (16U * SECP521R1_SPEC_SHRINCS_SPHX_FORS_K * (SECP521R1_SPEC_SHRINCS_SPHX_FORS_H + 1U))
#define SECP521R1_SHRINCS_SPHX_TREE_INDEX_BITS     (SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H * (SECP521R1_SPEC_SHRINCS_SPHX_LAYERS - 1U))
#define SECP521R1_SHRINCS_SPHX_TREE_INDEX_BYTES    ((SECP521R1_SHRINCS_SPHX_TREE_INDEX_BITS + 7U) / 8U)
#define SECP521R1_SHRINCS_SPHX_LEAF_INDEX_BYTES    ((SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H + 7U) / 8U)
#define SECP521R1_SHRINCS_SPHX_SIG_SIZE            (16U + SECP521R1_SHRINCS_FORS_SIG_SIZE + SECP521R1_SHRINCS_HT_SIG_SIZE)

/* Compressed 22-byte ADRS type flags. */
#define SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_HASH     0U
#define SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PK       1U
#define SECP521R1_SHRINCS_ADRS_SL_XMSS_TREE        2U
#define SECP521R1_SHRINCS_ADRS_SL_FORS_TREE        3U
#define SECP521R1_SHRINCS_ADRS_SL_FORS_ROOTS       4U
#define SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PRF      5U
#define SECP521R1_SHRINCS_ADRS_SL_FORS_PRF         6U
#define SECP521R1_SHRINCS_ADRS_SF_WOTS_C_HASH      16U
#define SECP521R1_SHRINCS_ADRS_SF_WOTS_C_PK        17U
#define SECP521R1_SHRINCS_ADRS_SF_FXMSS_TREE       18U
#define SECP521R1_SHRINCS_ADRS_SF_WOTS_C_PRF       21U
#define SECP521R1_SHRINCS_ADRS_SF_WOTS_C_GRIND     22U

#define SECP521R1_SHRINCS_CHECK(cond) do { \
    if (SECP521R1_EXPECT(!(cond), 0)) { \
        return 0; \
    } \
} while (0)

#define SECP521R1_SHRINCS_CHECK_VOID(cond) do { \
    if (SECP521R1_EXPECT(!(cond), 0)) { \
        return; \
    } \
} while (0)

/* Public SHA-256 and HMAC-SHA-256 wrappers. */

int secp521r1_sha256_hash(unsigned char *out32, const unsigned char *msg, size_t msg_len) {
    secp521r1_sha256 sha;
    SECP521R1_SHRINCS_CHECK(out32 != NULL);
    SECP521R1_SHRINCS_CHECK(msg != NULL || msg_len == 0);
    secp521r1_sha256_initialize(&sha);
    if (msg_len > 0) {
        secp521r1_sha256_write(&sha, msg, msg_len);
    }
    secp521r1_sha256_finalize(&sha, out32);
    secp521r1_sha256_clear(&sha);
    return 1;
}

int secp521r1_hmac_sha256_mac(unsigned char *out32, const unsigned char *key, size_t key_len, const unsigned char *msg, size_t msg_len) {
    secp521r1_hmac_sha256 hmac;
    SECP521R1_SHRINCS_CHECK(out32 != NULL);
    SECP521R1_SHRINCS_CHECK(key != NULL || key_len == 0);
    SECP521R1_SHRINCS_CHECK(msg != NULL || msg_len == 0);
    secp521r1_hmac_sha256_initialize(&hmac, key, key_len);
    if (msg_len > 0) {
        secp521r1_hmac_sha256_write(&hmac, msg, msg_len);
    }
    secp521r1_hmac_sha256_finalize(&hmac, out32);
    secp521r1_memclear_explicit(&hmac, sizeof(hmac));
    return 1;
}

/* Internal bit-group extraction matching base_2b(x, b, out_len). */

static void secp521r1_shrincs_base2b(uint32_t *out, const unsigned char *x, size_t x_len, unsigned int b, size_t out_len) {
    size_t i;
    size_t j = 0;
    unsigned int bits = 0;
    uint32_t total = 0;
    uint32_t mask = (UINT32_C(1) << b) - UINT32_C(1);

    for (i = 0; i < out_len; i++) {
        while (bits < b) {
            unsigned char byte = (j < x_len) ? x[j] : 0U;
            j++;
            total = (total << 8) | (uint32_t)byte;
            bits += 8U;
        }
        bits -= b;
        out[i] = (total >> bits) & mask;
        total &= (bits == 0U) ? UINT32_C(0) : ((UINT32_C(1) << bits) - UINT32_C(1));
    }
}

/* Compressed 22-byte ADRS packing. */

static void secp521r1_shrincs_pack_adrs(unsigned char out22[22], unsigned int height, uint64_t idx, unsigned int adrs_type, uint32_t w1, uint32_t w2, uint32_t w3) {
    out22[0] = (unsigned char)height;
    secp521r1_write_be64(out22 + 1, idx);
    out22[9] = (unsigned char)adrs_type;
    secp521r1_write_be32(out22 + 10, w1);
    secp521r1_write_be32(out22 + 14, w2);
    secp521r1_write_be32(out22 + 18, w3);
}

/* Precomputed SHA-256 midstate for pk_seed (16B) || zeros(48). */

static void secp521r1_shrincs_pk_midstate_init(secp521r1_sha256 *mid, const unsigned char *pk_seed16) {
    unsigned char blk[64];
    memcpy(blk, pk_seed16, 16);
    memset(blk + 16, 0, 48);
    secp521r1_sha256_initialize(mid);
    secp521r1_sha256_write(mid, blk, 64);
}

static SECP521R1_INLINE void secp521r1_shrincs_write_st16(unsigned char out16[16], const uint32_t st[8]) {
    secp521r1_write_be32(out16 + 0,  st[0]);
    secp521r1_write_be32(out16 + 4,  st[1]);
    secp521r1_write_be32(out16 + 8,  st[2]);
    secp521r1_write_be32(out16 + 12, st[3]);
}

/* Single-block SHA-256 padding after 64-byte pk_midstate:
 *   adrs(22) || payload(16) -> 64 + 38 = 102 bytes = 816 bits = 0x0330
 *   adrs(22) || left(16) || right(16) -> 64 + 54 = 118 bytes = 944 bits = 0x03b0 */
static SECP521R1_INLINE void secp521r1_shrincs_init_blk16(unsigned char blk[64]) {
    blk[38] = 0x80U;
    memset(blk + 39, 0, 23);
    blk[62] = 0x03U;
    blk[63] = 0x30U;
}

static SECP521R1_INLINE void secp521r1_shrincs_init_blk32(unsigned char blk[64]) {
    blk[54] = 0x80U;
    memset(blk + 55, 0, 7);
    blk[62] = 0x03U;
    blk[63] = 0xb0U;
}

/* Multi-block tweakable hash for public payloads (WOTS PK compression, FORS roots). */
static void secp521r1_shrincs_tweak_hash(unsigned char *out16, const secp521r1_sha256 *pk_mid, const unsigned char adrs22[22], const unsigned char *payload, size_t payload_len) {
    secp521r1_sha256 sha = *pk_mid;
    unsigned char digest[32];
    secp521r1_sha256_write(&sha, adrs22, 22);
    secp521r1_sha256_write(&sha, payload, payload_len);
    secp521r1_sha256_finalize(&sha, digest);
    memcpy(out16, digest, 16);
}

/* Direct 1-block tweakable hash for 16-byte payloads (adrs22 || payload16). */
static void secp521r1_shrincs_tweak_hash16(unsigned char *out16, const secp521r1_sha256 *pk_mid, const unsigned char adrs22[22], const unsigned char *payload16, int is_secret) {
    unsigned char blk[64];
    uint32_t st[8];

    memcpy(blk, adrs22, 22);
    memcpy(blk + 22, payload16, 16);
    secp521r1_shrincs_init_blk16(blk);
    memcpy(st, pk_mid->s, 32);
    secp521r1_sha256_transform(st, blk);
    secp521r1_shrincs_write_st16(out16, st);
    if (is_secret) {
        secp521r1_memclear_explicit(blk, sizeof(blk));
        secp521r1_memclear_explicit(st, sizeof(st));
    }
}

/* 4-way direct 1-block tweakable hash for 16-byte payloads. */
static void secp521r1_shrincs_tweak_hash16_4x(
    unsigned char out16[4][16],
    const secp521r1_sha256 *pk_mid,
    unsigned char adrs22[4][22],
    const unsigned char *const payload16[4],
    int is_secret
) {
    unsigned char blk[4][64];
    uint32_t st[4][8];
    int k;

    for (k = 0; k < 4; k++) {
        memcpy(blk[k], adrs22[k], 22);
        memcpy(blk[k] + 22, payload16[k], 16);
        secp521r1_shrincs_init_blk16(blk[k]);
        memcpy(st[k], pk_mid->s, 32);
    }
    secp521r1_sha256_transform_4x(st, blk);
    for (k = 0; k < 4; k++) {
        secp521r1_shrincs_write_st16(out16[k], st[k]);
    }
    if (is_secret) {
        secp521r1_memclear_explicit(blk, sizeof(blk));
        secp521r1_memclear_explicit(st, sizeof(st));
    }
}

/* Direct 1-block tweakable hash for two 16-byte Merkle child nodes. */
static void secp521r1_shrincs_tweak_hash2(unsigned char *out16, const secp521r1_sha256 *pk_mid, const unsigned char adrs22[22], const unsigned char *left16, const unsigned char *right16) {
    unsigned char blk[64];
    uint32_t st[8];

    memcpy(blk, adrs22, 22);
    memcpy(blk + 22, left16, 16);
    memcpy(blk + 38, right16, 16);
    secp521r1_shrincs_init_blk32(blk);
    memcpy(st, pk_mid->s, 32);
    secp521r1_sha256_transform(st, blk);
    secp521r1_shrincs_write_st16(out16, st);
}

/* Message-hashing and PRF_msg primitives for stateless (sl) and stateful (sf) paths. */

static void secp521r1_shrincs_h_msg_sl(
    unsigned char out32[32],
    const unsigned char *r16,
    const unsigned char *pk_seed16,
    const unsigned char *sl_root16,
    const unsigned char *sf_root16,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *msg,
    size_t msg_len
) {
    static const unsigned char zeros4[4] = { 0, 0, 0, 0 };
    unsigned char ctx_hdr[2];
    unsigned char inner32[32];
    secp521r1_sha256 sha;

    ctx_hdr[0] = 0x00U;
    ctx_hdr[1] = (unsigned char)ctx_len;

    secp521r1_sha256_initialize(&sha);
    secp521r1_sha256_write(&sha, r16, 16);
    secp521r1_sha256_write(&sha, pk_seed16, 16);
    secp521r1_sha256_write(&sha, sl_root16, 16);
    secp521r1_sha256_write(&sha, ctx_hdr, 2);
    if (ctx_len > 0) {
        secp521r1_sha256_write(&sha, ctx, ctx_len);
    }
    secp521r1_sha256_write(&sha, sf_root16, 16);
    if (msg_len > 0) {
        secp521r1_sha256_write(&sha, msg, msg_len);
    }
    secp521r1_sha256_finalize(&sha, inner32);

    secp521r1_sha256_initialize(&sha);
    secp521r1_sha256_write(&sha, r16, 16);
    secp521r1_sha256_write(&sha, pk_seed16, 16);
    secp521r1_sha256_write(&sha, inner32, 32);
    secp521r1_sha256_write(&sha, zeros4, 4);
    secp521r1_sha256_finalize(&sha, out32);

    secp521r1_sha256_clear(&sha);
    secp521r1_memclear_explicit(inner32, sizeof(inner32));
}

static void secp521r1_shrincs_prf_msg_sl(
    unsigned char out16[16],
    const unsigned char *sk_prf16,
    const unsigned char *opt_rand16,
    const unsigned char *sf_root16,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *msg,
    size_t msg_len
) {
    unsigned char ctx_hdr[2];
    unsigned char mac32[32];
    secp521r1_hmac_sha256 hmac;

    ctx_hdr[0] = 0x00U;
    ctx_hdr[1] = (unsigned char)ctx_len;

    secp521r1_hmac_sha256_initialize(&hmac, sk_prf16, 16);
    secp521r1_hmac_sha256_write(&hmac, opt_rand16, 16);
    secp521r1_hmac_sha256_write(&hmac, ctx_hdr, 2);
    if (ctx_len > 0) {
        secp521r1_hmac_sha256_write(&hmac, ctx, ctx_len);
    }
    secp521r1_hmac_sha256_write(&hmac, sf_root16, 16);
    if (msg_len > 0) {
        secp521r1_hmac_sha256_write(&hmac, msg, msg_len);
    }
    secp521r1_hmac_sha256_finalize(&hmac, mac32);
    memcpy(out16, mac32, 16);

    secp521r1_memclear_explicit(mac32, sizeof(mac32));
    secp521r1_memclear_explicit(&hmac, sizeof(hmac));
}

static void secp521r1_shrincs_h_msg_sf(
    unsigned char out32[32],
    const unsigned char *r16,
    const unsigned char *pk_seed16,
    const unsigned char *sf_root16,
    const unsigned char *sl_root16,
    unsigned int leaf_h,
    uint64_t leaf_idx,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *msg,
    size_t msg_len
) {
    unsigned char leaf9[9];
    unsigned char ctx_hdr[2];
    unsigned char inner32[32];
    secp521r1_sha256 sha;

    leaf9[0] = (unsigned char)leaf_h;
    secp521r1_write_be64(leaf9 + 1, leaf_idx);
    ctx_hdr[0] = 0x00U;
    ctx_hdr[1] = (unsigned char)ctx_len;

    secp521r1_sha256_initialize(&sha);
    secp521r1_sha256_write(&sha, r16, 16);
    secp521r1_sha256_write(&sha, pk_seed16, 16);
    secp521r1_sha256_write(&sha, sf_root16, 16);
    secp521r1_sha256_write(&sha, leaf9, 9);
    secp521r1_sha256_write(&sha, ctx_hdr, 2);
    if (ctx_len > 0) {
        secp521r1_sha256_write(&sha, ctx, ctx_len);
    }
    secp521r1_sha256_write(&sha, sl_root16, 16);
    if (msg_len > 0) {
        secp521r1_sha256_write(&sha, msg, msg_len);
    }
    secp521r1_sha256_finalize(&sha, inner32);

    secp521r1_sha256_initialize(&sha);
    secp521r1_sha256_write(&sha, r16, 16);
    secp521r1_sha256_write(&sha, pk_seed16, 16);
    secp521r1_sha256_write(&sha, inner32, 32);
    secp521r1_sha256_write(&sha, leaf9, 9);
    secp521r1_sha256_finalize(&sha, out32);

    secp521r1_sha256_clear(&sha);
    secp521r1_memclear_explicit(inner32, sizeof(inner32));
}

static void secp521r1_shrincs_prf_msg_sf(
    unsigned char out16[16],
    const unsigned char *sk_prf16,
    const unsigned char *pk_seed16,
    const unsigned char *sl_root16,
    unsigned int leaf_h,
    uint64_t leaf_idx,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *msg,
    size_t msg_len
) {
    unsigned char key64[64];
    unsigned char leaf9[9];
    unsigned char ctx_hdr[2];
    unsigned char mac32[32];
    secp521r1_hmac_sha256 hmac;

    memcpy(key64, sk_prf16, 16);
    memset(key64 + 16, 0xff, 48);
    leaf9[0] = (unsigned char)leaf_h;
    secp521r1_write_be64(leaf9 + 1, leaf_idx);
    ctx_hdr[0] = 0x00U;
    ctx_hdr[1] = (unsigned char)ctx_len;

    secp521r1_hmac_sha256_initialize(&hmac, key64, 64);
    secp521r1_hmac_sha256_write(&hmac, pk_seed16, 16);
    secp521r1_hmac_sha256_write(&hmac, leaf9, 9);
    secp521r1_hmac_sha256_write(&hmac, ctx_hdr, 2);
    if (ctx_len > 0) {
        secp521r1_hmac_sha256_write(&hmac, ctx, ctx_len);
    }
    secp521r1_hmac_sha256_write(&hmac, sl_root16, 16);
    if (msg_len > 0) {
        secp521r1_hmac_sha256_write(&hmac, msg, msg_len);
    }
    secp521r1_hmac_sha256_finalize(&hmac, mac32);
    memcpy(out16, mac32, 16);

    secp521r1_memclear_explicit(key64, sizeof(key64));
    secp521r1_memclear_explicit(mac32, sizeof(mac32));
    secp521r1_memclear_explicit(&hmac, sizeof(hmac));
}

/* WOTS-TW (stateless Winternitz chains). */

static void secp521r1_shrincs_wots_tw_msg_to_indexes(uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT], const unsigned char msg16[16]) {
    uint32_t sum = 0;
    uint32_t csum;
    unsigned int i;

    secp521r1_shrincs_base2b(idxs, msg16, 16, SECP521R1_SPEC_SHRINCS_WOTS_TW_CHAIN_BITS, SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT1);
    for (i = 0; i < SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT1; i++) {
        sum += idxs[i];
    }
    csum = (uint32_t)SECP521R1_SHRINCS_WOTS_TW_CHECKSUM_MAX - sum;
    idxs[32] = (csum >> 8) & 15U;
    idxs[33] = (csum >> 4) & 15U;
    idxs[34] = csum & 15U;
}

/* Dynamic 4-lane scheduler for variable-length Winternitz chains (WOTS-TW & WOTS+C).
 * Lane scheduling depends only on public chain bounds starts[i] and stops[i]. */
static void secp521r1_shrincs_wots_chains_var(
    unsigned char *slots,
    const uint32_t *starts,
    const uint32_t *stops,
    uint32_t count,
    const secp521r1_sha256 *pk_mid,
    unsigned int height,
    uint64_t idx,
    unsigned int adrs_type,
    uint32_t w1,
    int is_secret
) {
    unsigned char blk[4][64];
    uint32_t st[4][8];
    uint32_t lane_chain[4];
    uint32_t lane_j[4];
    uint32_t lane_stop[4];
    uint32_t next_chain = 0;
    int active = 0;
    int k;

    memset(blk, 0, sizeof(blk));
    for (k = 0; k < 4; k++) {
        secp521r1_shrincs_pack_adrs(blk[k], height, idx, adrs_type, w1, 0U, 0U);
        secp521r1_shrincs_init_blk16(blk[k]);
    }

    for (;;) {
        while (active < 4) {
            while (next_chain < count && starts[next_chain] >= stops[next_chain]) {
                next_chain++;
            }
            if (next_chain >= count) {
                break;
            }
            lane_chain[active] = next_chain;
            lane_j[active] = starts[next_chain];
            lane_stop[active] = stops[next_chain];
            secp521r1_write_be32(blk[active] + 14, next_chain);
            secp521r1_write_be32(blk[active] + 18, lane_j[active]);
            memcpy(blk[active] + 22, slots + (size_t)next_chain * 16U, 16);
            active++;
            next_chain++;
        }
        if (active == 0) {
            break;
        }

        for (k = 0; k < active; k++) {
            memcpy(st[k], pk_mid->s, 32);
        }
        if (active == 4) {
            secp521r1_sha256_transform_4x(st, blk);
        } else if (active == 3) {
            memcpy(st[3], pk_mid->s, 32);
            secp521r1_sha256_transform_4x(st, blk);
        } else if (active == 2) {
            secp521r1_sha256_transform_2x(st, blk);
        } else {
            secp521r1_sha256_transform(st[0], blk[0]);
        }

        k = 0;
        while (k < active) {
            lane_j[k]++;
            if (lane_j[k] == lane_stop[k]) {
                secp521r1_shrincs_write_st16(slots + (size_t)lane_chain[k] * 16U, st[k]);
                active--;
                if (k < active) {
                    lane_chain[k] = lane_chain[active];
                    lane_j[k] = lane_j[active];
                    lane_stop[k] = lane_stop[active];
                    memcpy(blk[k] + 14, blk[active] + 14, 24);
                    memcpy(st[k], st[active], 32);
                }
            } else {
                secp521r1_write_be32(blk[k] + 18, lane_j[k]);
                secp521r1_shrincs_write_st16(blk[k] + 22, st[k]);
                k++;
            }
        }
    }

    if (is_secret) {
        secp521r1_memclear_explicit(blk, sizeof(blk));
        secp521r1_memclear_explicit(st, sizeof(st));
    }
}

static void secp521r1_shrincs_wots_tw_pk_gen(
    unsigned char out16[16],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_idx
) {
    unsigned char buf[SECP521R1_SPEC_SHRINCS_WOTS_TW_CHAINS_SZ];
    unsigned char blk[4][64];
    uint32_t st[4][8];
    unsigned char adrs[22];
    uint32_t base, j;
    int k;

    for (k = 0; k < 4; k++) {
        secp521r1_shrincs_pack_adrs(blk[k], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PRF, kp_idx, 0U, 0U);
        secp521r1_shrincs_init_blk16(blk[k]);
    }

    for (base = 0; base < SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT; base += 4U) {
        uint32_t rem = SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT - base;
        int n = (rem >= 4U) ? 4 : (int)rem;
        for (k = 0; k < 4; k++) {
            uint32_t ci = base + ((k < n) ? (uint32_t)k : 0U);
            blk[k][9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PRF;
            secp521r1_write_be32(blk[k] + 14, ci);
            secp521r1_write_be32(blk[k] + 18, 0U);
            memcpy(blk[k] + 22, sk_seed16, 16);
            memcpy(st[k], pk_mid->s, 32);
        }
        secp521r1_sha256_transform_4x(st, blk);

        for (k = 0; k < 4; k++) {
            blk[k][9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_HASH;
        }
        for (j = 0; j < 15U; j++) {
            for (k = 0; k < 4; k++) {
                secp521r1_write_be32(blk[k] + 18, j);
                secp521r1_shrincs_write_st16(blk[k] + 22, st[k]);
                memcpy(st[k], pk_mid->s, 32);
            }
            secp521r1_sha256_transform_4x(st, blk);
        }
        for (k = 0; k < n; k++) {
            secp521r1_shrincs_write_st16(buf + (size_t)(base + (uint32_t)k) * 16U, st[k]);
        }
    }

    secp521r1_memclear_explicit(blk, sizeof(blk));
    secp521r1_memclear_explicit(st, sizeof(st));

    secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PK, kp_idx, 0U, 0U);
    secp521r1_shrincs_tweak_hash(out16, pk_mid, adrs, buf, sizeof(buf));
}

/* Batch 4 consecutive WOTS-TW leaves (kp_base .. kp_base + 3) in lockstep:
 * 35 chains x 4 leaves = 100% 4-lane utilization, plus 4-way 10-block PK compression. */
static void secp521r1_shrincs_wots_tw_pk_gen_4x(
    unsigned char out16[4][16],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_base
) {
    /* 22-byte ADRS + 560-byte endpoints = 582 bytes -> 10 SHA-256 blocks (640B).
     * Total message length with 64-byte pk_mid: 64 + 582 = 646 bytes = 5168 bits = 0x1430. */
    unsigned char pk_msg[4][640];
    unsigned char blk[4][64];
    uint32_t st[4][8];
    uint32_t i, j, b;
    int k;

    for (k = 0; k < 4; k++) {
        secp521r1_shrincs_pack_adrs(pk_msg[k], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PK, kp_base + (uint32_t)k, 0U, 0U);
        pk_msg[k][582] = 0x80U;
        memset(pk_msg[k] + 583, 0, 55);
        pk_msg[k][638] = 0x14U;
        pk_msg[k][639] = 0x30U;

        secp521r1_shrincs_pack_adrs(blk[k], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PRF, kp_base + (uint32_t)k, 0U, 0U);
        secp521r1_shrincs_init_blk16(blk[k]);
    }

    for (i = 0; i < SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT; i++) {
        for (k = 0; k < 4; k++) {
            blk[k][9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PRF;
            secp521r1_write_be32(blk[k] + 14, i);
            secp521r1_write_be32(blk[k] + 18, 0U);
            memcpy(blk[k] + 22, sk_seed16, 16);
            memcpy(st[k], pk_mid->s, 32);
        }
        secp521r1_sha256_transform_4x(st, blk);

        for (k = 0; k < 4; k++) {
            blk[k][9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_HASH;
        }
        for (j = 0; j < 15U; j++) {
            for (k = 0; k < 4; k++) {
                secp521r1_write_be32(blk[k] + 18, j);
                secp521r1_shrincs_write_st16(blk[k] + 22, st[k]);
                memcpy(st[k], pk_mid->s, 32);
            }
            secp521r1_sha256_transform_4x(st, blk);
        }
        for (k = 0; k < 4; k++) {
            secp521r1_shrincs_write_st16(pk_msg[k] + 22U + (size_t)i * 16U, st[k]);
        }
    }

    secp521r1_memclear_explicit(blk, sizeof(blk));
    secp521r1_memclear_explicit(st, sizeof(st));

    for (k = 0; k < 4; k++) {
        memcpy(st[k], pk_mid->s, 32);
    }
    for (b = 0; b < 10U; b++) {
        for (k = 0; k < 4; k++) {
            memcpy(blk[k], pk_msg[k] + (size_t)b * 64U, 64);
        }
        secp521r1_sha256_transform_4x(st, blk);
    }
    for (k = 0; k < 4; k++) {
        secp521r1_shrincs_write_st16(out16[k], st[k]);
    }
}

static void secp521r1_shrincs_wots_tw_sign(
    unsigned char *sig_out,
    const unsigned char msg16[16],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_idx
) {
    uint32_t starts[SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT];
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT];
    unsigned char adrs4[4][22];
    const unsigned char *seeds4[4];
    unsigned char out4[4][16];
    uint32_t base;
    int k;

    secp521r1_shrincs_wots_tw_msg_to_indexes(idxs, msg16);
    memset(starts, 0, sizeof(starts));
    for (k = 0; k < 4; k++) {
        seeds4[k] = sk_seed16;
    }

    for (base = 0; base < SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT; base += 4U) {
        uint32_t rem = SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT - base;
        int n = (rem >= 4U) ? 4 : (int)rem;
        for (k = 0; k < 4; k++) {
            uint32_t ci = base + ((k < n) ? (uint32_t)k : 0U);
            secp521r1_shrincs_pack_adrs(adrs4[k], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PRF, kp_idx, ci, 0U);
        }
        secp521r1_shrincs_tweak_hash16_4x(out4, pk_mid, adrs4, seeds4, 1);
        for (k = 0; k < n; k++) {
            memcpy(sig_out + (size_t)(base + (uint32_t)k) * 16U, out4[k], 16);
        }
    }
    secp521r1_memclear_explicit(out4, sizeof(out4));

    secp521r1_shrincs_wots_chains_var(
        sig_out, starts, idxs, SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT,
        pk_mid, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_HASH, kp_idx, 1
    );
}

static void secp521r1_shrincs_wots_tw_pk_from_sig(
    unsigned char out16[16],
    const unsigned char *sig,
    const unsigned char msg16[16],
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_idx
) {
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT];
    uint32_t stops[SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT];
    unsigned char buf[SECP521R1_SPEC_SHRINCS_WOTS_TW_CHAINS_SZ];
    unsigned char adrs[22];
    uint32_t i;

    secp521r1_shrincs_wots_tw_msg_to_indexes(idxs, msg16);
    for (i = 0; i < SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT; i++) {
        stops[i] = 15U;
    }
    memcpy(buf, sig, sizeof(buf));
    secp521r1_shrincs_wots_chains_var(
        buf, idxs, stops, SECP521R1_SPEC_SHRINCS_WOTS_TW_COUNT,
        pk_mid, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_HASH, kp_idx, 0
    );
    secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_WOTS_TW_PK, kp_idx, 0U, 0U);
    secp521r1_shrincs_tweak_hash(out16, pk_mid, adrs, buf, sizeof(buf));
}

/* WOTS+C (stateful constant-sum Winternitz chains). */

/* Single-block SHA-256 layout for H_grind after 64-byte pk_midstate:
 * buf52(52B) || 0x80 || 0x00*9 || be16(928 = 0x03a0) since (64 + 52) * 8 = 928. */
static void secp521r1_shrincs_h_grind_init_blk(unsigned char blk[64], unsigned int node_h, uint64_t node_i, const unsigned char digest32[32]) {
    blk[0] = (unsigned char)node_h;
    secp521r1_write_be64(blk + 1, node_i);
    blk[9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SF_WOTS_C_GRIND;
    memcpy(blk + 10, digest32, 32);
    memset(blk + 42, 0, 10);
    blk[52] = 0x80U;
    memset(blk + 53, 0, 9);
    blk[62] = 0x03U;
    blk[63] = 0xa0U;
}

static SECP521R1_INLINE uint32_t secp521r1_shrincs_u32_nibble_sum(uint32_t w) {
    uint32_t s = (w & UINT32_C(0x0f0f0f0f)) + ((w >> 4) & UINT32_C(0x0f0f0f0f));
    s = (s & UINT32_C(0x00ff00ff)) + ((s >> 8) & UINT32_C(0x00ff00ff));
    return (s + (s >> 16)) & UINT32_C(0xffff);
}

static SECP521R1_INLINE void secp521r1_shrincs_st_to_wots_c_idxs(uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT], const uint32_t st[8]) {
    int w;
    for (w = 0; w < 4; w++) {
        uint32_t v = st[w];
        size_t off = (size_t)w * 8U;
        idxs[off + 0] = (v >> 28) & 15U;
        idxs[off + 1] = (v >> 24) & 15U;
        idxs[off + 2] = (v >> 20) & 15U;
        idxs[off + 3] = (v >> 16) & 15U;
        idxs[off + 4] = (v >> 12) & 15U;
        idxs[off + 5] = (v >> 8)  & 15U;
        idxs[off + 6] = (v >> 4)  & 15U;
        idxs[off + 7] = v & 15U;
    }
}

static int secp521r1_shrincs_wots_c_try_ctr(
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT],
    const secp521r1_sha256 *pk_mid,
    unsigned char blk[64],
    uint32_t ctr
) {
    uint32_t st[8];
    uint32_t sum;

    blk[50] = (unsigned char)(ctr >> 8);
    blk[51] = (unsigned char)(ctr & 0xffU);
    memcpy(st, pk_mid->s, 32);
    secp521r1_sha256_transform(st, blk);
    sum = secp521r1_shrincs_u32_nibble_sum(st[0])
        + secp521r1_shrincs_u32_nibble_sum(st[1])
        + secp521r1_shrincs_u32_nibble_sum(st[2])
        + secp521r1_shrincs_u32_nibble_sum(st[3]);
    if (sum != SECP521R1_SPEC_SHRINCS_WOTS_C_CONST_SUM) {
        return 0;
    }
    secp521r1_shrincs_st_to_wots_c_idxs(idxs, st);
    return 1;
}

static int secp521r1_shrincs_wots_c_grind(
    uint32_t *ctr_out,
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT],
    const secp521r1_sha256 *pk_mid,
    const unsigned char digest32[32],
    unsigned int node_h,
    uint64_t node_i
) {
    unsigned char blk[4][64];
    uint32_t st[4][8];
    uint32_t ctr;
    int k;

    for (k = 0; k < 4; k++) {
        secp521r1_shrincs_h_grind_init_blk(blk[k], node_h, node_i, digest32);
    }

    for (ctr = 0; ctr < 65536U; ctr += 4U) {
        for (k = 0; k < 4; k++) {
            uint32_t c = ctr + (uint32_t)k;
            blk[k][50] = (unsigned char)(c >> 8);
            blk[k][51] = (unsigned char)(c & 0xffU);
            memcpy(st[k], pk_mid->s, 32);
        }
        secp521r1_sha256_transform_4x(st, blk);
        for (k = 0; k < 4; k++) {
            uint32_t sum = secp521r1_shrincs_u32_nibble_sum(st[k][0])
                         + secp521r1_shrincs_u32_nibble_sum(st[k][1])
                         + secp521r1_shrincs_u32_nibble_sum(st[k][2])
                         + secp521r1_shrincs_u32_nibble_sum(st[k][3]);
            if (sum == SECP521R1_SPEC_SHRINCS_WOTS_C_CONST_SUM) {
                secp521r1_shrincs_st_to_wots_c_idxs(idxs, st[k]);
                *ctr_out = ctr + (uint32_t)k;
                return 1;
            }
        }
    }
    return 0;
}

static void secp521r1_shrincs_wots_c_pk_gen(
    unsigned char out16[16],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    unsigned int node_h,
    uint64_t node_i,
    int tree_balanced,
    unsigned int tree_depth
) {
    unsigned char buf[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAINS_SIZE];
    unsigned char blk[4][64];
    uint32_t st[4][8];
    unsigned char adrs[22];
    uint32_t w1 = ((uint32_t)(tree_balanced ? 1U : 0U) << 24) | ((uint32_t)tree_depth << 16);
    uint32_t base, j;
    int k;

    for (k = 0; k < 4; k++) {
        secp521r1_shrincs_pack_adrs(blk[k], node_h, node_i, SECP521R1_SHRINCS_ADRS_SF_WOTS_C_PRF, w1, 0U, 0U);
        secp521r1_shrincs_init_blk16(blk[k]);
    }

    for (base = 0; base < SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT; base += 4U) {
        for (k = 0; k < 4; k++) {
            blk[k][9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SF_WOTS_C_PRF;
            secp521r1_write_be32(blk[k] + 10, w1);
            secp521r1_write_be32(blk[k] + 14, base + (uint32_t)k);
            secp521r1_write_be32(blk[k] + 18, 0U);
            memcpy(blk[k] + 22, sk_seed16, 16);
            memcpy(st[k], pk_mid->s, 32);
        }
        secp521r1_sha256_transform_4x(st, blk);

        for (k = 0; k < 4; k++) {
            blk[k][9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SF_WOTS_C_HASH;
            secp521r1_write_be32(blk[k] + 10, 0U);
        }
        for (j = 0; j < 15U; j++) {
            for (k = 0; k < 4; k++) {
                secp521r1_write_be32(blk[k] + 18, j);
                secp521r1_shrincs_write_st16(blk[k] + 22, st[k]);
                memcpy(st[k], pk_mid->s, 32);
            }
            secp521r1_sha256_transform_4x(st, blk);
        }
        for (k = 0; k < 4; k++) {
            secp521r1_shrincs_write_st16(buf + (size_t)(base + (uint32_t)k) * 16U, st[k]);
        }
    }

    secp521r1_memclear_explicit(blk, sizeof(blk));
    secp521r1_memclear_explicit(st, sizeof(st));

    secp521r1_shrincs_pack_adrs(adrs, node_h, node_i, SECP521R1_SHRINCS_ADRS_SF_WOTS_C_PK, 0U, 0U, 0U);
    secp521r1_shrincs_tweak_hash(out16, pk_mid, adrs, buf, sizeof(buf));
}

static int secp521r1_shrincs_wots_c_sign(
    unsigned char *sig_out,
    const unsigned char digest32[32],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    unsigned int node_h,
    uint64_t node_i,
    int tree_balanced,
    unsigned int tree_depth
) {
    uint32_t starts[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT];
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT];
    uint32_t ctr = 0;
    uint32_t w1 = ((uint32_t)(tree_balanced ? 1U : 0U) << 24) | ((uint32_t)tree_depth << 16);
    unsigned char adrs4[4][22];
    const unsigned char *seeds4[4];
    unsigned char out4[4][16];
    uint32_t base;
    int k;

    if (!secp521r1_shrincs_wots_c_grind(&ctr, idxs, pk_mid, digest32, node_h, node_i)) {
        return 0;
    }

    sig_out[0] = (unsigned char)(ctr >> 8);
    sig_out[1] = (unsigned char)(ctr & 0xffU);

    memset(starts, 0, sizeof(starts));
    for (k = 0; k < 4; k++) {
        seeds4[k] = sk_seed16;
    }
    for (base = 0; base < SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT; base += 4U) {
        for (k = 0; k < 4; k++) {
            secp521r1_shrincs_pack_adrs(adrs4[k], node_h, node_i, SECP521R1_SHRINCS_ADRS_SF_WOTS_C_PRF, w1, base + (uint32_t)k, 0U);
        }
        secp521r1_shrincs_tweak_hash16_4x(out4, pk_mid, adrs4, seeds4, 1);
        for (k = 0; k < 4; k++) {
            memcpy(sig_out + 2U + (size_t)(base + (uint32_t)k) * 16U, out4[k], 16);
        }
    }
    secp521r1_memclear_explicit(out4, sizeof(out4));

    secp521r1_shrincs_wots_chains_var(
        sig_out + 2U, starts, idxs, SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT,
        pk_mid, node_h, node_i, SECP521R1_SHRINCS_ADRS_SF_WOTS_C_HASH, 0U, 1
    );
    return 1;
}

static int secp521r1_shrincs_wots_c_pk_from_sig(
    unsigned char out16[16],
    const unsigned char *sig,
    const unsigned char digest32[32],
    const secp521r1_sha256 *pk_mid,
    unsigned int node_h,
    uint64_t node_i
) {
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT];
    uint32_t stops[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT];
    unsigned char blk[64];
    unsigned char buf[SECP521R1_SPEC_SHRINCS_WOTS_C_CHAINS_SIZE];
    unsigned char adrs[22];
    uint32_t ctr = ((uint32_t)sig[0] << 8) | (uint32_t)sig[1];
    uint32_t i;

    secp521r1_shrincs_h_grind_init_blk(blk, node_h, node_i, digest32);
    if (!secp521r1_shrincs_wots_c_try_ctr(idxs, pk_mid, blk, ctr)) {
        return 0;
    }

    for (i = 0; i < SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT; i++) {
        stops[i] = 15U;
    }
    memcpy(buf, sig + 2U, sizeof(buf));
    secp521r1_shrincs_wots_chains_var(
        buf, idxs, stops, SECP521R1_SPEC_SHRINCS_WOTS_C_CHAIN_COUNT,
        pk_mid, node_h, node_i, SECP521R1_SHRINCS_ADRS_SF_WOTS_C_HASH, 0U, 0
    );
    secp521r1_shrincs_pack_adrs(adrs, node_h, node_i, SECP521R1_SHRINCS_ADRS_SF_WOTS_C_PK, 0U, 0U, 0U);
    secp521r1_shrincs_tweak_hash(out16, pk_mid, adrs, buf, sizeof(buf));
    return 1;
}

/* Stateless XMSS (iterative treehash, max height = 9) and Hypertree (5 layers). */

static void secp521r1_shrincs_xmss_node(
    unsigned char out16[16],
    const unsigned char *sk_seed16,
    uint32_t node_idx,
    unsigned int h,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr
) {
    unsigned char stack[SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H + 1U][16];
    unsigned int heights[SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H + 1U];
    unsigned int sp = 0;
    uint32_t nleaves = UINT32_C(1) << h;
    uint32_t leaf_base = node_idx << h;
    uint32_t k;

    if (h == 0U) {
        secp521r1_shrincs_wots_tw_pk_gen(out16, sk_seed16, pk_mid, layer, tree_addr, node_idx);
        return;
    }
    if (h == 1U) {
        unsigned char left[16], right[16], adrs[22];
        secp521r1_shrincs_wots_tw_pk_gen(left, sk_seed16, pk_mid, layer, tree_addr, leaf_base);
        secp521r1_shrincs_wots_tw_pk_gen(right, sk_seed16, pk_mid, layer, tree_addr, leaf_base + 1U);
        secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_XMSS_TREE, 0U, 1U, node_idx);
        secp521r1_shrincs_tweak_hash2(out16, pk_mid, adrs, left, right);
        return;
    }

    for (k = 0; k < nleaves; k += 4U) {
        uint32_t leaf = leaf_base + k;
        unsigned char leaves[4][16];
        unsigned char blk2[2][64];
        uint32_t st2[2][8];
        unsigned char p0[16], p1[16], cur[16], adrs[22];
        unsigned int cur_h = 2U;

        secp521r1_shrincs_wots_tw_pk_gen_4x(leaves, sk_seed16, pk_mid, layer, tree_addr, leaf);

        secp521r1_shrincs_pack_adrs(blk2[0], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_XMSS_TREE, 0U, 1U, leaf >> 1);
        memcpy(blk2[0] + 22, leaves[0], 16);
        memcpy(blk2[0] + 38, leaves[1], 16);
        secp521r1_shrincs_init_blk32(blk2[0]);
        memcpy(st2[0], pk_mid->s, 32);

        secp521r1_shrincs_pack_adrs(blk2[1], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_XMSS_TREE, 0U, 1U, (leaf >> 1) + 1U);
        memcpy(blk2[1] + 22, leaves[2], 16);
        memcpy(blk2[1] + 38, leaves[3], 16);
        secp521r1_shrincs_init_blk32(blk2[1]);
        memcpy(st2[1], pk_mid->s, 32);

        secp521r1_sha256_transform_2x(st2, blk2);
        secp521r1_shrincs_write_st16(p0, st2[0]);
        secp521r1_shrincs_write_st16(p1, st2[1]);

        secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_XMSS_TREE, 0U, 2U, leaf >> 2);
        secp521r1_shrincs_tweak_hash2(cur, pk_mid, adrs, p0, p1);

        while (sp > 0 && heights[sp - 1U] == cur_h) {
            cur_h++;
            secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_XMSS_TREE, 0U, cur_h, leaf >> cur_h);
            secp521r1_shrincs_tweak_hash2(cur, pk_mid, adrs, stack[sp - 1U], cur);
            sp--;
        }
        memcpy(stack[sp], cur, 16);
        heights[sp] = cur_h;
        sp++;
    }
    memcpy(out16, stack[0], 16);
}

static void secp521r1_shrincs_xmss_sign(
    unsigned char *sig_out,
    const unsigned char msg16[16],
    const unsigned char *sk_seed16,
    uint32_t kp_idx,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr
) {
    unsigned int j;
    secp521r1_shrincs_wots_tw_sign(sig_out, msg16, sk_seed16, pk_mid, layer, tree_addr, kp_idx);
    for (j = 0; j < SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H; j++) {
        uint32_t sib_idx = (kp_idx >> j) ^ UINT32_C(1);
        secp521r1_shrincs_xmss_node(
            sig_out + SECP521R1_SPEC_SHRINCS_WOTS_TW_CHAINS_SZ + (size_t)j * 16U,
            sk_seed16, sib_idx, j, pk_mid, layer, tree_addr
        );
    }
}

static void secp521r1_shrincs_xmss_pk_from_sig(
    unsigned char out16[16],
    uint32_t kp_idx,
    const unsigned char *sig,
    const unsigned char msg16[16],
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr
) {
    const unsigned char *auth = sig + SECP521R1_SPEC_SHRINCS_WOTS_TW_CHAINS_SZ;
    unsigned char node[16];
    unsigned char adrs[22];
    unsigned int k;

    secp521r1_shrincs_wots_tw_pk_from_sig(node, sig, msg16, pk_mid, layer, tree_addr, kp_idx);
    for (k = 0; k < SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H; k++) {
        const unsigned char *sib = auth + (size_t)k * 16U;
        secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_XMSS_TREE, 0U, k + 1U, kp_idx >> (k + 1U));
        if (((kp_idx >> k) & UINT32_C(1)) == UINT32_C(1)) {
            secp521r1_shrincs_tweak_hash2(node, pk_mid, adrs, sib, node);
        } else {
            secp521r1_shrincs_tweak_hash2(node, pk_mid, adrs, node, sib);
        }
    }
    memcpy(out16, node, 16);
}

static void secp521r1_shrincs_hypertree_sign(
    unsigned char *sig_out,
    const unsigned char msg16[16],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    uint64_t tree_idx,
    uint32_t leaf_idx
) {
    unsigned char cur_msg[16];
    unsigned int j;

    memcpy(cur_msg, msg16, 16);
    for (j = 0; j < SECP521R1_SPEC_SHRINCS_SPHX_LAYERS; j++) {
        unsigned char *layer_sig = sig_out + (size_t)j * SECP521R1_SHRINCS_SPHX_XMSS_SIG_SIZE;
        secp521r1_shrincs_xmss_sign(layer_sig, cur_msg, sk_seed16, leaf_idx, pk_mid, j, tree_idx);
        if (j + 1U < SECP521R1_SPEC_SHRINCS_SPHX_LAYERS) {
            secp521r1_shrincs_xmss_pk_from_sig(cur_msg, leaf_idx, layer_sig, cur_msg, pk_mid, j, tree_idx);
            /* cur_msg is the public XMSS layer root reconstructed from layer_sig by verifiers. */
            SECP521R1_VALGRIND_DECLASSIFY(cur_msg, sizeof(cur_msg));
            leaf_idx = (uint32_t)(tree_idx & ((UINT64_C(1) << SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H) - UINT64_C(1)));
            tree_idx >>= SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H;
        }
    }
}

static int secp521r1_shrincs_hypertree_verify(
    const unsigned char msg16[16],
    const unsigned char *sig,
    const secp521r1_sha256 *pk_mid,
    uint64_t tree_idx,
    uint32_t leaf_idx,
    const unsigned char *sl_root16
) {
    unsigned char cur_msg[16];
    unsigned int j;

    memcpy(cur_msg, msg16, 16);
    for (j = 0; j < SECP521R1_SPEC_SHRINCS_SPHX_LAYERS; j++) {
        const unsigned char *layer_sig = sig + (size_t)j * SECP521R1_SHRINCS_SPHX_XMSS_SIG_SIZE;
        secp521r1_shrincs_xmss_pk_from_sig(cur_msg, leaf_idx, layer_sig, cur_msg, pk_mid, j, tree_idx);
        leaf_idx = (uint32_t)(tree_idx & ((UINT64_C(1) << SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H) - UINT64_C(1)));
        tree_idx >>= SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H;
    }
    return secp521r1_memcmp_ct(cur_msg, sl_root16, 16) == 1;
}

/* FORS (10 trees of height 13, batched iterative treehash). */

static void secp521r1_shrincs_fors_sk_gen(
    unsigned char out16[16],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_idx,
    uint32_t node_idx
) {
    unsigned char adrs[22];
    secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_PRF, kp_idx, 0U, node_idx);
    secp521r1_shrincs_tweak_hash16(out16, pk_mid, adrs, sk_seed16, 1);
}

static void secp521r1_shrincs_fors_node(
    unsigned char out16[16],
    const unsigned char *sk_seed16,
    uint32_t node_idx,
    unsigned int h,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_idx
) {
    unsigned char stack[SECP521R1_SPEC_SHRINCS_SPHX_FORS_H + 1U][16];
    unsigned int heights[SECP521R1_SPEC_SHRINCS_SPHX_FORS_H + 1U];
    unsigned int sp = 0;
    uint32_t nleaves = UINT32_C(1) << h;
    uint32_t leaf_base = node_idx << h;
    unsigned int chunk_h;
    uint32_t chunk_n;
    unsigned char nodes[32][16];
    unsigned char blk_prf[4][64];
    unsigned char blk_leaf[4][64];
    unsigned char blk_tree[4][64];
    uint32_t st[4][8];
    uint32_t k;
    int m;

    if (h == 0U) {
        unsigned char pre[16];
        unsigned char adrs[22];
        secp521r1_shrincs_fors_sk_gen(pre, sk_seed16, pk_mid, layer, tree_addr, kp_idx, node_idx);
        secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_TREE, kp_idx, 0U, node_idx);
        secp521r1_shrincs_tweak_hash16(out16, pk_mid, adrs, pre, 1);
        secp521r1_memclear_explicit(pre, sizeof(pre));
        return;
    }

    if (h == 1U) {
        unsigned char blk2[2][64];
        uint32_t st2[2][8];
        unsigned char left[16], right[16], adrs[22];

        for (m = 0; m < 2; m++) {
            secp521r1_shrincs_pack_adrs(blk2[m], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_PRF, kp_idx, 0U, leaf_base + (uint32_t)m);
            memcpy(blk2[m] + 22, sk_seed16, 16);
            secp521r1_shrincs_init_blk16(blk2[m]);
            memcpy(st2[m], pk_mid->s, 32);
        }
        secp521r1_sha256_transform_2x(st2, blk2);
        for (m = 0; m < 2; m++) {
            blk2[m][9] = (unsigned char)SECP521R1_SHRINCS_ADRS_SL_FORS_TREE;
            secp521r1_shrincs_write_st16(blk2[m] + 22, st2[m]);
            memcpy(st2[m], pk_mid->s, 32);
        }
        secp521r1_sha256_transform_2x(st2, blk2);
        secp521r1_shrincs_write_st16(left, st2[0]);
        secp521r1_shrincs_write_st16(right, st2[1]);
        secp521r1_memclear_explicit(blk2, sizeof(blk2));
        secp521r1_memclear_explicit(st2, sizeof(st2));

        secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_TREE, kp_idx, 1U, node_idx);
        secp521r1_shrincs_tweak_hash2(out16, pk_mid, adrs, left, right);
        return;
    }

    chunk_h = (h >= 5U) ? 5U : h;
    chunk_n = UINT32_C(1) << chunk_h;

    for (m = 0; m < 4; m++) {
        secp521r1_shrincs_pack_adrs(blk_prf[m], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_PRF, kp_idx, 0U, 0U);
        memcpy(blk_prf[m] + 22, sk_seed16, 16);
        secp521r1_shrincs_init_blk16(blk_prf[m]);

        secp521r1_shrincs_pack_adrs(blk_leaf[m], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_TREE, kp_idx, 0U, 0U);
        secp521r1_shrincs_init_blk16(blk_leaf[m]);

        secp521r1_shrincs_pack_adrs(blk_tree[m], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_TREE, kp_idx, 0U, 0U);
        secp521r1_shrincs_init_blk32(blk_tree[m]);
    }

    for (k = 0; k < nleaves; k += chunk_n) {
        uint32_t chunk_leaf = leaf_base + k;
        uint32_t c, lvl_n, lvl_base;
        unsigned int lvl_h, cur_h;

        for (c = 0; c < chunk_n; c += 4U) {
            for (m = 0; m < 4; m++) {
                uint32_t lf = chunk_leaf + c + (uint32_t)m;
                secp521r1_write_be32(blk_prf[m] + 18, lf);
                secp521r1_write_be32(blk_leaf[m] + 18, lf);
                memcpy(st[m], pk_mid->s, 32);
            }
            secp521r1_sha256_transform_4x(st, blk_prf);
            for (m = 0; m < 4; m++) {
                secp521r1_shrincs_write_st16(blk_leaf[m] + 22, st[m]);
                memcpy(st[m], pk_mid->s, 32);
            }
            secp521r1_sha256_transform_4x(st, blk_leaf);
            for (m = 0; m < 4; m++) {
                secp521r1_shrincs_write_st16(nodes[c + (uint32_t)m], st[m]);
            }
        }

        lvl_n = chunk_n;
        lvl_base = chunk_leaf;
        for (lvl_h = 1U; lvl_h <= chunk_h; lvl_h++) {
            uint32_t parents = lvl_n >> 1;
            lvl_base >>= 1;
            if (parents >= 4U) {
                for (c = 0; c < parents; c += 4U) {
                    for (m = 0; m < 4; m++) {
                        uint32_t pi = c + (uint32_t)m;
                        secp521r1_write_be32(blk_tree[m] + 14, lvl_h);
                        secp521r1_write_be32(blk_tree[m] + 18, lvl_base + pi);
                        memcpy(blk_tree[m] + 22, nodes[2U * pi], 16);
                        memcpy(blk_tree[m] + 38, nodes[2U * pi + 1U], 16);
                        memcpy(st[m], pk_mid->s, 32);
                    }
                    secp521r1_sha256_transform_4x(st, blk_tree);
                    for (m = 0; m < 4; m++) {
                        secp521r1_shrincs_write_st16(nodes[c + (uint32_t)m], st[m]);
                    }
                }
            } else if (parents == 2U) {
                for (m = 0; m < 2; m++) {
                    secp521r1_write_be32(blk_tree[m] + 14, lvl_h);
                    secp521r1_write_be32(blk_tree[m] + 18, lvl_base + (uint32_t)m);
                    memcpy(blk_tree[m] + 22, nodes[2U * (uint32_t)m], 16);
                    memcpy(blk_tree[m] + 38, nodes[2U * (uint32_t)m + 1U], 16);
                    memcpy(st[m], pk_mid->s, 32);
                }
                secp521r1_sha256_transform_2x(st, blk_tree);
                for (m = 0; m < 2; m++) {
                    secp521r1_shrincs_write_st16(nodes[m], st[m]);
                }
            } else {
                secp521r1_write_be32(blk_tree[0] + 14, lvl_h);
                secp521r1_write_be32(blk_tree[0] + 18, lvl_base);
                memcpy(blk_tree[0] + 22, nodes[0], 16);
                memcpy(blk_tree[0] + 38, nodes[1], 16);
                memcpy(st[0], pk_mid->s, 32);
                secp521r1_sha256_transform(st[0], blk_tree[0]);
                secp521r1_shrincs_write_st16(nodes[0], st[0]);
            }
            lvl_n = parents;
        }

        cur_h = chunk_h;
        while (sp > 0 && heights[sp - 1U] == cur_h) {
            cur_h++;
            secp521r1_write_be32(blk_tree[0] + 14, cur_h);
            secp521r1_write_be32(blk_tree[0] + 18, chunk_leaf >> cur_h);
            memcpy(blk_tree[0] + 22, stack[sp - 1U], 16);
            memcpy(blk_tree[0] + 38, nodes[0], 16);
            memcpy(st[0], pk_mid->s, 32);
            secp521r1_sha256_transform(st[0], blk_tree[0]);
            secp521r1_shrincs_write_st16(nodes[0], st[0]);
            sp--;
        }
        memcpy(stack[sp], nodes[0], 16);
        heights[sp] = cur_h;
        sp++;
    }

    memcpy(out16, stack[0], 16);
    secp521r1_memclear_explicit(blk_prf, sizeof(blk_prf));
    secp521r1_memclear_explicit(blk_leaf, sizeof(blk_leaf));
    secp521r1_memclear_explicit(st, sizeof(st));
}

static void secp521r1_shrincs_fors_sign(
    unsigned char *sig_out,
    const unsigned char fors_digest[SECP521R1_SHRINCS_FORS_DIGEST_SIZE],
    const unsigned char *sk_seed16,
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_idx
) {
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_SPHX_FORS_K];
    unsigned int i, j;

    secp521r1_shrincs_base2b(idxs, fors_digest, SECP521R1_SHRINCS_FORS_DIGEST_SIZE, SECP521R1_SPEC_SHRINCS_SPHX_FORS_H, SECP521R1_SPEC_SHRINCS_SPHX_FORS_K);
    for (i = 0; i < SECP521R1_SPEC_SHRINCS_SPHX_FORS_K; i++) {
        uint32_t ti = (i << SECP521R1_SPEC_SHRINCS_SPHX_FORS_H) + idxs[i];
        unsigned char *tree_sig = sig_out + (size_t)i * 16U * (SECP521R1_SPEC_SHRINCS_SPHX_FORS_H + 1U);
        secp521r1_shrincs_fors_sk_gen(tree_sig, sk_seed16, pk_mid, layer, tree_addr, kp_idx, ti);
        for (j = 0; j < SECP521R1_SPEC_SHRINCS_SPHX_FORS_H; j++) {
            uint32_t sib_idx = (ti >> j) ^ UINT32_C(1);
            secp521r1_shrincs_fors_node(tree_sig + 16U * (size_t)(j + 1U), sk_seed16, sib_idx, j, pk_mid, layer, tree_addr, kp_idx);
        }
    }
}

static void secp521r1_shrincs_fors_pk_from_sig(
    unsigned char out16[16],
    const unsigned char *sig,
    const unsigned char fors_digest[SECP521R1_SHRINCS_FORS_DIGEST_SIZE],
    const secp521r1_sha256 *pk_mid,
    unsigned int layer,
    uint64_t tree_addr,
    uint32_t kp_idx
) {
    uint32_t idxs[SECP521R1_SPEC_SHRINCS_SPHX_FORS_K];
    unsigned char roots[16U * SECP521R1_SPEC_SHRINCS_SPHX_FORS_K];
    unsigned char blk[4][64];
    uint32_t st[4][8];
    unsigned char adrs[22];
    unsigned int base, j;
    int m;

    secp521r1_shrincs_base2b(idxs, fors_digest, SECP521R1_SHRINCS_FORS_DIGEST_SIZE, SECP521R1_SPEC_SHRINCS_SPHX_FORS_H, SECP521R1_SPEC_SHRINCS_SPHX_FORS_K);
    memset(blk, 0, sizeof(blk));
    for (m = 0; m < 4; m++) {
        secp521r1_shrincs_pack_adrs(blk[m], layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_TREE, kp_idx, 0U, 0U);
    }

    for (base = 0; base < SECP521R1_SPEC_SHRINCS_SPHX_FORS_K; base += 4U) {
        unsigned int rem = SECP521R1_SPEC_SHRINCS_SPHX_FORS_K - base;
        int n = (rem >= 4U) ? 4 : (int)rem;
        uint32_t ti[4];
        size_t sig_off[4];
        unsigned char cur[4][16];

        for (m = 0; m < n; m++) {
            unsigned int tree_i = base + (unsigned int)m;
            ti[m] = (tree_i << SECP521R1_SPEC_SHRINCS_SPHX_FORS_H) + idxs[tree_i];
            sig_off[m] = (size_t)tree_i * 16U * (SECP521R1_SPEC_SHRINCS_SPHX_FORS_H + 1U);
            secp521r1_write_be32(blk[m] + 14, 0U);
            secp521r1_write_be32(blk[m] + 18, ti[m]);
            memcpy(blk[m] + 22, sig + sig_off[m], 16);
            secp521r1_shrincs_init_blk16(blk[m]);
            memcpy(st[m], pk_mid->s, 32);
        }
        if (n == 4) {
            secp521r1_sha256_transform_4x(st, blk);
        } else if (n == 3) {
            memcpy(blk[3], blk[0], 64);
            memcpy(st[3], pk_mid->s, 32);
            secp521r1_sha256_transform_4x(st, blk);
        } else if (n == 2) {
            secp521r1_sha256_transform_2x(st, blk);
        } else {
            secp521r1_sha256_transform(st[0], blk[0]);
        }
        for (m = 0; m < n; m++) {
            secp521r1_shrincs_write_st16(cur[m], st[m]);
            secp521r1_shrincs_init_blk32(blk[m]);
        }
        if (n == 3) {
            secp521r1_shrincs_init_blk32(blk[3]);
        }

        for (j = 0; j < SECP521R1_SPEC_SHRINCS_SPHX_FORS_H; j++) {
            for (m = 0; m < n; m++) {
                const unsigned char *sib = sig + sig_off[m] + 16U * (size_t)(j + 1U);
                secp521r1_write_be32(blk[m] + 14, j + 1U);
                secp521r1_write_be32(blk[m] + 18, ti[m] >> (j + 1U));
                if (((ti[m] >> j) & UINT32_C(1)) == UINT32_C(1)) {
                    memcpy(blk[m] + 22, sib, 16);
                    memcpy(blk[m] + 38, cur[m], 16);
                } else {
                    memcpy(blk[m] + 22, cur[m], 16);
                    memcpy(blk[m] + 38, sib, 16);
                }
                memcpy(st[m], pk_mid->s, 32);
            }
            if (n == 4) {
                secp521r1_sha256_transform_4x(st, blk);
            } else if (n == 3) {
                memcpy(st[3], pk_mid->s, 32);
                secp521r1_sha256_transform_4x(st, blk);
            } else if (n == 2) {
                secp521r1_sha256_transform_2x(st, blk);
            } else {
                secp521r1_sha256_transform(st[0], blk[0]);
            }
            for (m = 0; m < n; m++) {
                secp521r1_shrincs_write_st16(cur[m], st[m]);
            }
        }

        for (m = 0; m < n; m++) {
            memcpy(roots + (size_t)(base + (unsigned int)m) * 16U, cur[m], 16);
        }
    }

    secp521r1_shrincs_pack_adrs(adrs, layer, tree_addr, SECP521R1_SHRINCS_ADRS_SL_FORS_ROOTS, kp_idx, 0U, 0U);
    secp521r1_shrincs_tweak_hash(out16, pk_mid, adrs, roots, sizeof(roots));
}

static void secp521r1_shrincs_slh_digest_message(
    unsigned char fors_digest[SECP521R1_SHRINCS_FORS_DIGEST_SIZE],
    uint64_t *tree_idx_out,
    uint32_t *leaf_idx_out,
    const unsigned char *r16,
    const unsigned char *pk_seed16,
    const unsigned char *sl_root16,
    const unsigned char *sf_root16,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *msg,
    size_t msg_len
) {
    unsigned char digest32[32];
    uint64_t tree_val = 0;
    uint32_t leaf_val = 0;
    size_t k;

    secp521r1_shrincs_h_msg_sl(digest32, r16, pk_seed16, sl_root16, sf_root16, ctx, ctx_len, msg, msg_len);
    memcpy(fors_digest, digest32, SECP521R1_SHRINCS_FORS_DIGEST_SIZE);

    for (k = 0; k < SECP521R1_SHRINCS_SPHX_TREE_INDEX_BYTES; k++) {
        tree_val = (tree_val << 8) | (uint64_t)digest32[SECP521R1_SHRINCS_FORS_DIGEST_SIZE + k];
    }
    *tree_idx_out = tree_val & ((UINT64_C(1) << SECP521R1_SHRINCS_SPHX_TREE_INDEX_BITS) - UINT64_C(1));

    for (k = 0; k < SECP521R1_SHRINCS_SPHX_LEAF_INDEX_BYTES; k++) {
        leaf_val = (leaf_val << 8) | (uint32_t)digest32[SECP521R1_SHRINCS_FORS_DIGEST_SIZE + SECP521R1_SHRINCS_SPHX_TREE_INDEX_BYTES + k];
    }
    *leaf_idx_out = leaf_val & ((UINT32_C(1) << SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H) - UINT32_C(1));
}

/* Stateful FXMSS (UXMSS unbalanced linear spine and BXMSS balanced tree). */

static int secp521r1_shrincs_valid_fxmss_structure(uint8_t shape, uint8_t depth) {
    if (shape == SECP521R1_SHRINCS_SHAPE_UNBALANCED) {
        return 1;
    }
    if (shape == SECP521R1_SHRINCS_SHAPE_BALANCED) {
        return depth <= SECP521R1_SPEC_SHRINCS_BXMSS_MAX_DEPTH;
    }
    return 0;
}

static size_t secp521r1_shrincs_leaf_idx_size(unsigned int leaf_depth) {
    unsigned int bits = (leaf_depth < SECP521R1_SPEC_SHRINCS_FXMSS_INDEX_BITS)
        ? leaf_depth
        : SECP521R1_SPEC_SHRINCS_FXMSS_INDEX_BITS;
    return (size_t)((bits + 7U) / 8U);
}

static void secp521r1_shrincs_fxmss_node(
    unsigned char out16[16],
    const unsigned char *sk_seed16,
    uint64_t node_idx,
    unsigned int node_h,
    const secp521r1_sha256 *pk_mid,
    int tree_balanced,
    unsigned int tree_depth
) {
    unsigned int node_depth = SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - node_h;
    unsigned int rem = (tree_depth > node_depth) ? (tree_depth - node_depth) : 0U;

    if (rem == 0U || (!tree_balanced && node_idx == UINT64_C(1))) {
        secp521r1_shrincs_wots_c_pk_gen(out16, sk_seed16, pk_mid, node_h, node_idx, tree_balanced, tree_depth);
        return;
    }

    if (!tree_balanced) {
        /* Unbalanced FXMSS spine: left child descends linearly along index 0 while every
         * right child at index 1 is an immediate WOTS+C leaf. */
        unsigned int bottom_h = node_h - rem;
        unsigned char cur[16];
        unsigned char rchild[16];
        unsigned char adrs[22];
        unsigned int step;

        VERIFY_CHECK(node_idx == UINT64_C(0));
        secp521r1_shrincs_wots_c_pk_gen(cur, sk_seed16, pk_mid, bottom_h, UINT64_C(0), 0, tree_depth);
        for (step = 0; step < rem; step++) {
            unsigned int child_h = bottom_h + step;
            secp521r1_shrincs_wots_c_pk_gen(rchild, sk_seed16, pk_mid, child_h, UINT64_C(1), 0, tree_depth);
            secp521r1_shrincs_pack_adrs(adrs, child_h + 1U, UINT64_C(0), SECP521R1_SHRINCS_ADRS_SF_FXMSS_TREE, 0U, 0U, 0U);
            secp521r1_shrincs_tweak_hash2(cur, pk_mid, adrs, cur, rchild);
        }
        memcpy(out16, cur, 16);
        secp521r1_memclear_explicit(cur, sizeof(cur));
        secp521r1_memclear_explicit(rchild, sizeof(rchild));
    } else {
        /* Balanced FXMSS subtree of height rem <= 64 via iterative treehash. */
        unsigned char stack[SECP521R1_SPEC_SHRINCS_BXMSS_MAX_DEPTH + 1U][16];
        unsigned int heights[SECP521R1_SPEC_SHRINCS_BXMSS_MAX_DEPTH + 1U];
        unsigned int sp = 0;
        unsigned int leaf_h = node_h - rem;
        uint64_t leaf_base = (rem >= 64U) ? UINT64_C(0) : (node_idx << rem);
        uint64_t max_k = (rem >= 64U) ? UINT64_MAX : ((UINT64_C(1) << rem) - UINT64_C(1));
        uint64_t k = 0;

        for (;;) {
            uint64_t leaf_i = leaf_base + k;
            unsigned char cur[16];
            unsigned int cur_h = 0;

            secp521r1_shrincs_wots_c_pk_gen(cur, sk_seed16, pk_mid, leaf_h, leaf_i, 1, tree_depth);
            while (sp > 0 && heights[sp - 1U] == cur_h) {
                unsigned char adrs[22];
                uint64_t parent_i;
                cur_h++;
                parent_i = (cur_h >= 64U) ? UINT64_C(0) : (leaf_i >> cur_h);
                secp521r1_shrincs_pack_adrs(adrs, leaf_h + cur_h, parent_i, SECP521R1_SHRINCS_ADRS_SF_FXMSS_TREE, 0U, 0U, 0U);
                secp521r1_shrincs_tweak_hash2(cur, pk_mid, adrs, stack[sp - 1U], cur);
                sp--;
            }
            memcpy(stack[sp], cur, 16);
            heights[sp] = cur_h;
            sp++;
            if (k == max_k) {
                break;
            }
            k++;
        }
        memcpy(out16, stack[0], 16);
        secp521r1_memclear_explicit(stack, sizeof(stack));
    }
}

static int secp521r1_shrincs_fxmss_sign(
    unsigned char *sig_out,
    const unsigned char digest32[32],
    const unsigned char *sk_seed16,
    uint64_t leaf_idx,
    unsigned int leaf_h,
    const secp521r1_sha256 *pk_mid,
    int tree_balanced,
    unsigned int tree_depth
) {
    unsigned int leaf_depth = SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - leaf_h;
    unsigned int level;

    if (!secp521r1_shrincs_wots_c_sign(sig_out, digest32, sk_seed16, pk_mid, leaf_h, leaf_idx, tree_balanced, tree_depth)) {
        return 0;
    }

    for (level = 0; level < leaf_depth; level++) {
        uint64_t anc_idx = (level >= 64U) ? UINT64_C(0) : (leaf_idx >> level);
        uint64_t sib_idx = anc_idx ^ UINT64_C(1);
        unsigned int sib_h = leaf_h + level;
        secp521r1_shrincs_fxmss_node(
            sig_out + 2U + SECP521R1_SPEC_SHRINCS_WOTS_C_CHAINS_SIZE + (size_t)level * 16U,
            sk_seed16, sib_idx, sib_h, pk_mid, tree_balanced, tree_depth
        );
    }
    return 1;
}

static int secp521r1_shrincs_fxmss_pk_from_sig(
    unsigned char out16[16],
    uint64_t leaf_idx,
    unsigned int leaf_h,
    const unsigned char *sig,
    const unsigned char digest32[32],
    const secp521r1_sha256 *pk_mid
) {
    const unsigned char *auth = sig + 2U + SECP521R1_SPEC_SHRINCS_WOTS_C_CHAINS_SIZE;
    unsigned int leaf_depth = SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - leaf_h;
    unsigned char node[16];
    unsigned char adrs[22];
    unsigned int level;

    if (!secp521r1_shrincs_wots_c_pk_from_sig(node, sig, digest32, pk_mid, leaf_h, leaf_idx)) {
        return 0;
    }

    for (level = 0; level < leaf_depth; level++) {
        uint64_t anc_idx = (level >= 64U) ? UINT64_C(0) : (leaf_idx >> level);
        const unsigned char *sib = auth + (size_t)level * 16U;
        secp521r1_shrincs_pack_adrs(adrs, leaf_h + level + 1U, anc_idx >> 1, SECP521R1_SHRINCS_ADRS_SF_FXMSS_TREE, 0U, 0U, 0U);
        if ((anc_idx & UINT64_C(1)) == UINT64_C(0)) {
            secp521r1_shrincs_tweak_hash2(node, pk_mid, adrs, node, sib);
        } else {
            secp521r1_shrincs_tweak_hash2(node, pk_mid, adrs, sib, node);
        }
    }

    memcpy(out16, node, 16);
    return 1;
}

static int secp521r1_shrincs_sf_leaf_select(
    uint64_t *leaf_idx_out,
    unsigned int *leaf_h_out,
    uint8_t shape,
    uint8_t depth,
    const uint64_t *state_ctr_or_null
) {
    uint64_t ctr;

    if (!secp521r1_shrincs_valid_fxmss_structure(shape, depth)) {
        return 0;
    }
    if (state_ctr_or_null == NULL || depth == 0U) {
        return 0;
    }
    ctr = *state_ctr_or_null;
    if (shape == SECP521R1_SHRINCS_SHAPE_UNBALANCED) {
        if (ctr == (uint64_t)depth) {
            *leaf_idx_out = UINT64_C(0);
            *leaf_h_out = (unsigned int)(SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - depth);
            return 1;
        }
        if (ctr < (uint64_t)depth) {
            *leaf_idx_out = UINT64_C(1);
            *leaf_h_out = (unsigned int)(SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - 1U - (unsigned int)ctr);
            return 1;
        }
        return 0;
    } else {
        if (depth >= SECP521R1_SPEC_SHRINCS_FXMSS_INDEX_BITS || ctr < (UINT64_C(1) << depth)) {
            *leaf_idx_out = ctr;
            *leaf_h_out = (unsigned int)(SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - depth);
            return 1;
        }
        return 0;
    }
}

/* Public SHRINCS API implementation. */

int secp521r1_shrincs_sf_root_gen(
    unsigned char *sf_root16,
    const unsigned char *sk_seed16,
    const unsigned char *pk_seed16,
    uint8_t shape,
    uint8_t depth
) {
    unsigned char sk_copy[16];
    secp521r1_sha256 pk_mid;

    SECP521R1_SHRINCS_CHECK(sf_root16 != NULL);
    SECP521R1_SHRINCS_CHECK(sk_seed16 != NULL);
    SECP521R1_SHRINCS_CHECK(pk_seed16 != NULL);
    if (!secp521r1_shrincs_valid_fxmss_structure(shape, depth)) {
        memset(sf_root16, 0, 16);
        return 0;
    }

    memcpy(sk_copy, sk_seed16, 16);
    secp521r1_shrincs_pk_midstate_init(&pk_mid, pk_seed16);
    secp521r1_shrincs_fxmss_node(
        sf_root16, sk_copy, UINT64_C(0), SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT,
        &pk_mid, shape == SECP521R1_SHRINCS_SHAPE_BALANCED, (unsigned int)depth
    );

    secp521r1_memclear_explicit(sk_copy, sizeof(sk_copy));
    secp521r1_sha256_clear(&pk_mid);
    return 1;
}

int secp521r1_shrincs_keygen(
    unsigned char *seckey82,
    unsigned char *pubkey48,
    const unsigned char *seed48,
    uint8_t shape,
    uint8_t depth
) {
    unsigned char seed_copy[SECP521R1_SHRINCS_SEED_SIZE];
    unsigned char sl_root[16];
    unsigned char sf_root[16];
    secp521r1_sha256 pk_mid;

    SECP521R1_SHRINCS_CHECK(seckey82 != NULL);
    SECP521R1_SHRINCS_CHECK(pubkey48 != NULL);
    SECP521R1_SHRINCS_CHECK(seed48 != NULL);
    if (!secp521r1_shrincs_valid_fxmss_structure(shape, depth)) {
        memset(seckey82, 0, SECP521R1_SHRINCS_SECKEY_SIZE);
        memset(pubkey48, 0, SECP521R1_SHRINCS_PUBKEY_SIZE);
        return 0;
    }

    memcpy(seed_copy, seed48, sizeof(seed_copy));
    secp521r1_shrincs_pk_midstate_init(&pk_mid, seed_copy + 32);

    secp521r1_shrincs_xmss_node(
        sl_root, seed_copy, UINT32_C(0), SECP521R1_SPEC_SHRINCS_SPHX_XMSS_H,
        &pk_mid, SECP521R1_SPEC_SHRINCS_SPHX_LAYERS - 1U, UINT64_C(0)
    );
    secp521r1_shrincs_fxmss_node(
        sf_root, seed_copy, UINT64_C(0), SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT,
        &pk_mid, shape == SECP521R1_SHRINCS_SHAPE_BALANCED, (unsigned int)depth
    );

    /* seckey82 = sk_seed(16) || sk_prf(16) || pk_seed(16) || sl_root(16) || shape(1) || depth(1) || sf_root(16) */
    memcpy(seckey82, seed_copy, 48);
    memcpy(seckey82 + 48, sl_root, 16);
    seckey82[64] = shape;
    seckey82[65] = depth;
    memcpy(seckey82 + 66, sf_root, 16);

    /* pubkey48 = pk_seed(16) || sl_root(16) || sf_root(16) */
    memcpy(pubkey48, seed_copy + 32, 16);
    memcpy(pubkey48 + 16, sl_root, 16);
    memcpy(pubkey48 + 32, sf_root, 16);

    secp521r1_memclear_explicit(seed_copy, sizeof(seed_copy));
    secp521r1_memclear_explicit(sl_root, sizeof(sl_root));
    secp521r1_memclear_explicit(sf_root, sizeof(sf_root));
    secp521r1_sha256_clear(&pk_mid);
    return 1;
}

int secp521r1_shrincs_pubkey_from_seckey(unsigned char *pubkey48, const unsigned char *seckey82) {
    unsigned char tmp[SECP521R1_SHRINCS_PUBKEY_SIZE];
    SECP521R1_SHRINCS_CHECK(pubkey48 != NULL);
    SECP521R1_SHRINCS_CHECK(seckey82 != NULL);
    memcpy(tmp, seckey82 + 32, 32);
    memcpy(tmp + 32, seckey82 + 66, 16);
    memcpy(pubkey48, tmp, SECP521R1_SHRINCS_PUBKEY_SIZE);
    return 1;
}

int secp521r1_shrincs_sign(
    unsigned char *sig_out,
    size_t *sig_len,
    const unsigned char *msg,
    size_t msg_len,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *seckey82,
    const uint64_t *state_ctr_or_null,
    const unsigned char *opt_rand16_or_null
) {
    const unsigned char *sk_seed;
    const unsigned char *sk_prf;
    const unsigned char *pk_seed;
    const unsigned char *sl_root;
    const unsigned char *sf_root;
    uint8_t shape;
    uint8_t depth;
    uint64_t leaf_idx = 0;
    unsigned int leaf_h = 0;
    secp521r1_sha256 pk_mid;

    SECP521R1_SHRINCS_CHECK(sig_out != NULL);
    SECP521R1_SHRINCS_CHECK(sig_len != NULL);
    SECP521R1_SHRINCS_CHECK(seckey82 != NULL);
    if ((msg == NULL && msg_len > 0) || (ctx == NULL && ctx_len > 0) || ctx_len > 255U) {
        *sig_len = 0;
        return 0;
    }

    sk_seed = seckey82;
    sk_prf = seckey82 + 16;
    pk_seed = seckey82 + 32;
    sl_root = seckey82 + 48;
    shape = seckey82[64];
    depth = seckey82[65];
    sf_root = seckey82 + 66;

    if (!secp521r1_shrincs_valid_fxmss_structure(shape, depth)) {
        *sig_len = 0;
        return 0;
    }

    secp521r1_shrincs_pk_midstate_init(&pk_mid, pk_seed);

    if (secp521r1_shrincs_sf_leaf_select(&leaf_idx, &leaf_h, shape, depth, state_ctr_or_null)) {
        unsigned int leaf_depth = SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - leaf_h;
        size_t idx_size = secp521r1_shrincs_leaf_idx_size(leaf_depth);
        size_t needed = 17U + idx_size + 2U + SECP521R1_SPEC_SHRINCS_WOTS_C_CHAINS_SIZE + (size_t)leaf_depth * 16U;
        unsigned char r16[16];
        unsigned char digest32[32];
        unsigned char idx_be8[8];
        int ok;

        if (*sig_len < needed) {
            *sig_len = needed;
            secp521r1_sha256_clear(&pk_mid);
            return 0;
        }

        secp521r1_shrincs_prf_msg_sf(r16, sk_prf, pk_seed, sl_root, leaf_h, leaf_idx, ctx, ctx_len, msg, msg_len);
        /* r16 is published verbatim in sig_out[1..16] (public signature randomizer). */
        SECP521R1_VALGRIND_DECLASSIFY(r16, sizeof(r16));
        secp521r1_shrincs_h_msg_sf(digest32, r16, pk_seed, sf_root, sl_root, leaf_h, leaf_idx, ctx, ctx_len, msg, msg_len);

        sig_out[0] = (unsigned char)leaf_h;
        memcpy(sig_out + 1, r16, 16);
        secp521r1_write_be64(idx_be8, leaf_idx);
        memcpy(sig_out + 17, idx_be8 + (8U - idx_size), idx_size);

        ok = secp521r1_shrincs_fxmss_sign(
            sig_out + 17U + idx_size, digest32, sk_seed, leaf_idx, leaf_h,
            &pk_mid, shape == SECP521R1_SHRINCS_SHAPE_BALANCED, (unsigned int)depth
        );

        secp521r1_memclear_explicit(r16, sizeof(r16));
        secp521r1_memclear_explicit(digest32, sizeof(digest32));
        secp521r1_sha256_clear(&pk_mid);

        if (!ok) {
            secp521r1_memclear_explicit(sig_out, needed);
            *sig_len = 0;
            return 0;
        }
        *sig_len = needed;
        return 1;
    } else {
        size_t needed = SECP521R1_SHRINCS_SL_SIG_SIZE;
        const unsigned char *rand16 = (opt_rand16_or_null != NULL) ? opt_rand16_or_null : pk_seed;
        unsigned char fors_digest[SECP521R1_SHRINCS_FORS_DIGEST_SIZE];
        unsigned char fors_pk[16];
        uint64_t tree_idx = 0;
        uint32_t sl_leaf_idx = 0;

        if (*sig_len < needed) {
            *sig_len = needed;
            secp521r1_sha256_clear(&pk_mid);
            return 0;
        }

        sig_out[0] = (unsigned char)SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT;
        secp521r1_shrincs_prf_msg_sl(sig_out + 1, sk_prf, rand16, sf_root, ctx, ctx_len, msg, msg_len);
        /* sig_out[1..16] is the public signature randomizer R. */
        SECP521R1_VALGRIND_DECLASSIFY(sig_out + 1, 16);
        secp521r1_shrincs_slh_digest_message(
            fors_digest, &tree_idx, &sl_leaf_idx,
            sig_out + 1, pk_seed, sl_root, sf_root, ctx, ctx_len, msg, msg_len
        );
        secp521r1_shrincs_fors_sign(sig_out + 17, fors_digest, sk_seed, &pk_mid, 0U, tree_idx, sl_leaf_idx);
        /* fors_pk is derived directly from the public FORS signature and verified by any verifier. */
        secp521r1_shrincs_fors_pk_from_sig(fors_pk, sig_out + 17, fors_digest, &pk_mid, 0U, tree_idx, sl_leaf_idx);
        SECP521R1_VALGRIND_DECLASSIFY(fors_pk, sizeof(fors_pk));
        secp521r1_shrincs_hypertree_sign(
            sig_out + 17U + SECP521R1_SHRINCS_FORS_SIG_SIZE,
            fors_pk, sk_seed, &pk_mid, tree_idx, sl_leaf_idx
        );

        secp521r1_memclear_explicit(fors_digest, sizeof(fors_digest));
        secp521r1_memclear_explicit(fors_pk, sizeof(fors_pk));
        secp521r1_sha256_clear(&pk_mid);

        *sig_len = needed;
        return 1;
    }
}

int secp521r1_shrincs_signer_init(secp521r1_shrincs_signer_state *st, uint8_t shape, uint8_t depth) {
    SECP521R1_SHRINCS_CHECK(st != NULL);
    if (!secp521r1_shrincs_valid_fxmss_structure(shape, depth)) {
        st->shape = 0;
        st->depth = 0;
        st->next_ctr = 0;
        st->state_lost = 1;
        return 0;
    }
    st->shape = shape;
    st->depth = depth;
    st->next_ctr = 0;
    st->state_lost = 0;
    return 1;
}

void secp521r1_shrincs_signer_mark_lost(secp521r1_shrincs_signer_state *st) {
    SECP521R1_SHRINCS_CHECK_VOID(st != NULL);
    st->state_lost = 1;
}

int secp521r1_shrincs_signer_sign(
    secp521r1_shrincs_signer_state *st,
    unsigned char *sig_out,
    size_t *sig_len,
    const unsigned char *msg,
    size_t msg_len,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *seckey82,
    const unsigned char *opt_rand16_or_null
) {
    uint64_t leaf_idx = 0;
    unsigned int leaf_h = 0;

    SECP521R1_SHRINCS_CHECK(st != NULL);
    SECP521R1_SHRINCS_CHECK(sig_out != NULL);
    SECP521R1_SHRINCS_CHECK(sig_len != NULL);
    SECP521R1_SHRINCS_CHECK(seckey82 != NULL);
    if ((msg == NULL && msg_len > 0) || (ctx == NULL && ctx_len > 0) || ctx_len > 255U) {
        *sig_len = 0;
        return 0;
    }
    if (!secp521r1_shrincs_valid_fxmss_structure(st->shape, st->depth)) {
        *sig_len = 0;
        return 0;
    }
    if (seckey82[64] != st->shape || seckey82[65] != st->depth) {
        *sig_len = 0;
        return 0;
    }

    if (!st->state_lost && secp521r1_shrincs_sf_leaf_select(&leaf_idx, &leaf_h, st->shape, st->depth, &st->next_ctr)) {
        unsigned int leaf_depth = SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - leaf_h;
        size_t idx_size = secp521r1_shrincs_leaf_idx_size(leaf_depth);
        size_t needed = 17U + idx_size + 2U + SECP521R1_SPEC_SHRINCS_WOTS_C_CHAINS_SIZE + (size_t)leaf_depth * 16U;
        uint64_t reserved_ctr;

        if (*sig_len < needed) {
            *sig_len = needed;
            return 0;
        }

        /* Advance counter before signing so a leaf can never be reused even on fault/error. */
        reserved_ctr = st->next_ctr;
        if (reserved_ctr == UINT64_MAX) {
            st->state_lost = 1;
        } else {
            st->next_ctr = reserved_ctr + UINT64_C(1);
        }

        return secp521r1_shrincs_sign(
            sig_out, sig_len, msg, msg_len, ctx, ctx_len,
            seckey82, &reserved_ctr, opt_rand16_or_null
        );
    }

    return secp521r1_shrincs_sign(
        sig_out, sig_len, msg, msg_len, ctx, ctx_len,
        seckey82, NULL, opt_rand16_or_null
    );
}

int secp521r1_shrincs_verify(
    const unsigned char *msg,
    size_t msg_len,
    const unsigned char *sig,
    size_t sig_len,
    const unsigned char *ctx,
    size_t ctx_len,
    const unsigned char *pubkey48
) {
    const unsigned char *pk_seed;
    const unsigned char *sl_root;
    const unsigned char *sf_root;
    unsigned int ind;
    secp521r1_sha256 pk_mid;

    SECP521R1_SHRINCS_CHECK(sig != NULL);
    SECP521R1_SHRINCS_CHECK(pubkey48 != NULL);
    if (sig_len == 0) {
        return 0;
    }
    if ((msg == NULL && msg_len > 0) || (ctx == NULL && ctx_len > 0) || ctx_len > 255U) {
        return 0;
    }

    pk_seed = pubkey48;
    sl_root = pubkey48 + 16;
    sf_root = pubkey48 + 32;
    ind = (unsigned int)sig[0];

    secp521r1_shrincs_pk_midstate_init(&pk_mid, pk_seed);

    if (ind == SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT) {
        unsigned char fors_digest[SECP521R1_SHRINCS_FORS_DIGEST_SIZE];
        unsigned char fors_pk[16];
        uint64_t tree_idx = 0;
        uint32_t sl_leaf_idx = 0;

        if (sig_len != SECP521R1_SHRINCS_SL_SIG_SIZE) {
            return 0;
        }
        secp521r1_shrincs_slh_digest_message(
            fors_digest, &tree_idx, &sl_leaf_idx,
            sig + 1, pk_seed, sl_root, sf_root, ctx, ctx_len, msg, msg_len
        );
        secp521r1_shrincs_fors_pk_from_sig(fors_pk, sig + 17, fors_digest, &pk_mid, 0U, tree_idx, sl_leaf_idx);
        return secp521r1_shrincs_hypertree_verify(
            fors_pk, sig + 17U + SECP521R1_SHRINCS_FORS_SIG_SIZE,
            &pk_mid, tree_idx, sl_leaf_idx, sl_root
        );
    } else if (ind < SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT) {
        unsigned int leaf_h = ind;
        unsigned int leaf_depth = SECP521R1_SPEC_SHRINCS_FXMSS_HEIGHT - leaf_h;
        size_t idx_size;
        size_t expected_fxmss_len;
        uint64_t leaf_idx = 0;
        unsigned char digest32[32];
        unsigned char computed_root[16];
        size_t k;

        if (sig_len < SECP521R1_SHRINCS_SF_SIG_MIN || sig_len > SECP521R1_SHRINCS_SF_SIG_MAX) {
            return 0;
        }
        idx_size = secp521r1_shrincs_leaf_idx_size(leaf_depth);
        expected_fxmss_len = 2U + SECP521R1_SPEC_SHRINCS_WOTS_C_CHAINS_SIZE + (size_t)leaf_depth * 16U;
        if (sig_len != 17U + idx_size + expected_fxmss_len) {
            return 0;
        }
        for (k = 0; k < idx_size; k++) {
            leaf_idx = (leaf_idx << 8) | (uint64_t)sig[17U + k];
        }
        if (leaf_depth < SECP521R1_SPEC_SHRINCS_FXMSS_INDEX_BITS && leaf_idx >= (UINT64_C(1) << leaf_depth)) {
            return 0;
        }

        secp521r1_shrincs_h_msg_sf(digest32, sig + 1, pk_seed, sf_root, sl_root, leaf_h, leaf_idx, ctx, ctx_len, msg, msg_len);
        if (!secp521r1_shrincs_fxmss_pk_from_sig(computed_root, leaf_idx, leaf_h, sig + 17U + idx_size, digest32, &pk_mid)) {
            return 0;
        }
        return secp521r1_memcmp_ct(computed_root, sf_root, 16) == 1;
    }

    return 0;
}

/* Concatenated Hybrid SHRINCS + P-521 PQC leaf verifier. */

int secp521r1_hybrid_pqc_verify(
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
) {
    const secp521r1_context *ctx = ctx_ec;
    secp521r1_scalar s, e;
    secp521r1_gep rj, pkj;
    secp521r1_ge pk, r;
    secp521r1_fe rx;
    secp521r1_sha512 sha;
    unsigned char px_buf[66];
    unsigned char hash64[64];
    int overflow = 0;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(shrincs_pk48 != NULL);
    ARG_CHECK(p521_pk != NULL);
    ARG_CHECK(msg != NULL || msg_len == 0);
    ARG_CHECK(ctx_bytes != NULL || ctx_len == 0);
    ARG_CHECK(shrincs_sig != NULL);
    ARG_CHECK(p521_sig132 != NULL);

    /* 1. Verify post-quantum SHRINCS signature. */
    if (!secp521r1_shrincs_verify(msg, msg_len, shrincs_sig, shrincs_sig_len, ctx_bytes, ctx_len, shrincs_pk48)) {
        return 0;
    }

    /* 2. Verify P-521 BIP-340-style Schnorr signature over (ctx_bytes || msg). */
    if (!secp521r1_fe_set_b66_limit(&rx, p521_sig132)) {
        return 0;
    }
    secp521r1_scalar_set_b66(&s, p521_sig132 + 66, &overflow);
    if (overflow) {
        return 0;
    }
    if (!secp521r1_pubkey_load(ctx, &pk, (const secp521r1_pubkey *)p521_pk)) {
        return 0;
    }
    secp521r1_fe_normalize(&pk.x);
    secp521r1_fe_normalize(&pk.y);
    if (secp521r1_fe_is_odd(&pk.y)) {
        secp521r1_ge_neg(&pk, &pk);
    }

    secp521r1_fe_get_b66(px_buf, &pk.x);
    secp521r1_sha512_initialize_tagged(&sha, (const unsigned char *)"BIP0340/challenge", 17);
    secp521r1_sha512_write(&sha, p521_sig132, 66);
    secp521r1_sha512_write(&sha, px_buf, 66);
    if (ctx_len > 0) {
        secp521r1_sha512_write(&sha, ctx_bytes, ctx_len);
    }
    if (msg_len > 0) {
        secp521r1_sha512_write(&sha, msg, msg_len);
    }
    secp521r1_sha512_finalize(&sha, hash64);
    secp521r1_scalar_set_b64(&e, hash64);
    secp521r1_sha512_clear(&sha);

    /* R = s * G - e * P */
    secp521r1_scalar_negate(&e, &e);
    secp521r1_gep_set_ge(&pkj, &pk);
    secp521r1_ecmult(&rj, &pkj, &e, &s);

    if (secp521r1_gep_is_infinity(&rj)) {
        return 0;
    }
    secp521r1_ge_set_gep(&r, &rj);
    if (secp521r1_fe_is_odd(&r.y)) {
        return 0;
    }
    return secp521r1_fe_equal(&r.x, &rx);
}

#endif /* SECP521R1_MODULE_SHRINCS_MAIN_H */
