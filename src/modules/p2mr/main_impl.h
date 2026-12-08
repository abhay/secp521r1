#ifndef SECP521R1_MODULE_P2MR_MAIN_H
#define SECP521R1_MODULE_P2MR_MAIN_H

#include "../../../include/secp521r1_p2mr.h"
#include "../../bech32m_impl.h"
#include "../../group.h"
#include "../../hash.h"
#include "../../scalar.h"
#include "../../spec_generated.h"
#include "../../util.h"

static const secp521r1_ge secp521r1_p2mr_ge_tripwire = {
    SECP521R1_SPEC_TRIPWIRE_X_INIT,
    SECP521R1_SPEC_TRIPWIRE_Y_INIT,
    0
};

static size_t secp521r1_p2mr_encode_compact_size(unsigned char out[9], uint64_t n) {
    if (n < 0xfdULL) {
        out[0] = (unsigned char)n;
        return 1;
    } else if (n < 0x10000ULL) {
        out[0] = 0xfdU;
        out[1] = (unsigned char)(n & 0xffU);
        out[2] = (unsigned char)((n >> 8) & 0xffU);
        return 3;
    } else if (n < 0x100000000ULL) {
        out[0] = 0xfeU;
        out[1] = (unsigned char)(n & 0xffU);
        out[2] = (unsigned char)((n >> 8) & 0xffU);
        out[3] = (unsigned char)((n >> 16) & 0xffU);
        out[4] = (unsigned char)((n >> 24) & 0xffU);
        return 5;
    } else {
        out[0] = 0xffU;
        out[1] = (unsigned char)(n & 0xffU);
        out[2] = (unsigned char)((n >> 8) & 0xffU);
        out[3] = (unsigned char)((n >> 16) & 0xffU);
        out[4] = (unsigned char)((n >> 24) & 0xffU);
        out[5] = (unsigned char)((n >> 32) & 0xffU);
        out[6] = (unsigned char)((n >> 40) & 0xffU);
        out[7] = (unsigned char)((n >> 48) & 0xffU);
        out[8] = (unsigned char)((n >> 56) & 0xffU);
        return 9;
    }
}

int secp521r1_p2mr_leaf_hash(
    const secp521r1_context *ctx,
    unsigned char *out32,
    uint8_t leaf_ver,
    const unsigned char *script,
    size_t script_len
) {
    static const unsigned char tag[7] = { 'T', 'a', 'p', 'L', 'e', 'a', 'f' };
    secp521r1_sha512 sha;
    unsigned char ver_byte = (unsigned char)leaf_ver;
    unsigned char cs[9];
    unsigned char digest[64];
    size_t cs_len;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out32 != NULL);
    ARG_CHECK(script != NULL || script_len == 0);

    cs_len = secp521r1_p2mr_encode_compact_size(cs, (uint64_t)script_len);

    secp521r1_sha512_initialize_tagged(&sha, tag, sizeof(tag));
    secp521r1_sha512_write(&sha, &ver_byte, 1);
    secp521r1_sha512_write(&sha, cs, cs_len);
    if (script_len > 0) {
        secp521r1_sha512_write(&sha, script, script_len);
    }
    secp521r1_sha512_finalize(&sha, digest);
    memcpy(out32, digest, 32);

    secp521r1_sha512_clear(&sha);
    secp521r1_memclear_explicit(digest, sizeof(digest));
    return 1;
}

int secp521r1_p2mr_branch_hash(
    const secp521r1_context *ctx,
    unsigned char *out32,
    const unsigned char *a32,
    const unsigned char *b32
) {
    static const unsigned char tag[9] = { 'T', 'a', 'p', 'B', 'r', 'a', 'n', 'c', 'h' };
    secp521r1_sha512 sha;
    const unsigned char *lo;
    const unsigned char *hi;
    unsigned char digest[64];

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out32 != NULL);
    ARG_CHECK(a32 != NULL);
    ARG_CHECK(b32 != NULL);

    if (memcmp(a32, b32, 32) <= 0) {
        lo = a32;
        hi = b32;
    } else {
        lo = b32;
        hi = a32;
    }

    secp521r1_sha512_initialize_tagged(&sha, tag, sizeof(tag));
    secp521r1_sha512_write(&sha, lo, 32);
    secp521r1_sha512_write(&sha, hi, 32);
    secp521r1_sha512_finalize(&sha, digest);
    memcpy(out32, digest, 32);

    secp521r1_sha512_clear(&sha);
    secp521r1_memclear_explicit(digest, sizeof(digest));
    return 1;
}

int secp521r1_p2mr_verify_merkle_proof(
    const secp521r1_context *ctx,
    uint8_t leaf_ver,
    const unsigned char *script,
    size_t script_len,
    const unsigned char *siblings,
    size_t num_siblings,
    const unsigned char *expected_root32
) {
    unsigned char cur[32];
    size_t i;
    int match;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(script != NULL || script_len == 0);
    ARG_CHECK(siblings != NULL || num_siblings == 0);
    ARG_CHECK(expected_root32 != NULL);

    if (!secp521r1_p2mr_leaf_hash(ctx, cur, leaf_ver, script, script_len)) {
        secp521r1_memclear_explicit(cur, sizeof(cur));
        return 0;
    }

    for (i = 0; i < num_siblings; i++) {
        if (!secp521r1_p2mr_branch_hash(ctx, cur, cur, siblings + i * 32U)) {
            secp521r1_memclear_explicit(cur, sizeof(cur));
            return 0;
        }
    }

    match = secp521r1_memcmp_ct(cur, expected_root32, 32);
    secp521r1_memclear_explicit(cur, sizeof(cur));
    return match;
}

int secp521r1_p2mr_encode_control_block(
    unsigned char *out,
    size_t *out_len,
    uint8_t leaf_ver,
    const unsigned char *siblings,
    size_t num_siblings
) {
    size_t needed;

    if (out == NULL || out_len == NULL) {
        return 0;
    }
    if (num_siblings > 0 && siblings == NULL) {
        return 0;
    }
    if ((leaf_ver & 1U) != 0U) {
        return 0;
    }
    if (num_siblings > ((size_t)-1 - 1U) / 32U) {
        return 0;
    }
    needed = 1U + 32U * num_siblings;
    if (*out_len < needed) {
        return 0;
    }

    if (num_siblings > 0) {
        memmove(out + 1, siblings, 32U * num_siblings);
    }
    out[0] = (unsigned char)(leaf_ver | 1U);
    *out_len = needed;
    return 1;
}

int secp521r1_p2mr_decode_control_block(
    uint8_t *leaf_ver_out,
    const unsigned char **siblings_out,
    size_t *num_siblings_out,
    const unsigned char *cb,
    size_t cb_len
) {
    if (leaf_ver_out == NULL || num_siblings_out == NULL || cb == NULL) {
        return 0;
    }
    if (cb_len < 1U || ((cb_len - 1U) % 32U) != 0U) {
        return 0;
    }
    if ((cb[0] & 1U) != 1U) {
        return 0;
    }

    *leaf_ver_out = (uint8_t)(cb[0] & 0xfeU);
    *num_siblings_out = (cb_len - 1U) / 32U;
    if (siblings_out != NULL) {
        *siblings_out = cb + 1;
    }
    return 1;
}

int secp521r1_p2mr_tripwire_point(
    const secp521r1_context *ctx,
    secp521r1_pubkey *out
) {
    secp521r1_ge pt = secp521r1_p2mr_ge_tripwire;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(out != NULL);

    secp521r1_pubkey_save(out, &pt);
    return 1;
}

void secp521r1_p2mr_tripwire_init(
    secp521r1_p2mr_tripwire_state *st,
    uint64_t activation_delay
) {
    if (st == NULL) {
        return;
    }
    st->triggered = 0;
    st->has_trigger_height = 0;
    st->trigger_height = 0;
    st->activation_delay = activation_delay;
}

int secp521r1_p2mr_tripwire_valid_witness(
    const secp521r1_context *ctx,
    const unsigned char *d66
) {
    secp521r1_scalar sk;
    secp521r1_ge pt;
    int valid_sk, not_inf, eq_x, eq_y, ok;

    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(d66 != NULL);

    valid_sk = secp521r1_ec_pubkey_create_helper(&ctx->ecmult_gen_ctx, &sk, &pt, d66);
    not_inf = !secp521r1_ge_is_infinity(&pt);
    eq_x = secp521r1_fe_equal(&pt.x, &secp521r1_p2mr_ge_tripwire.x);
    eq_y = secp521r1_fe_equal(&pt.y, &secp521r1_p2mr_ge_tripwire.y);
    ok = valid_sk & not_inf & eq_x & eq_y;

    secp521r1_scalar_clear(&sk);
    secp521r1_ge_clear(&pt);
    return ok;
}

int secp521r1_p2mr_tripwire_step_block(
    const secp521r1_context *ctx,
    secp521r1_p2mr_tripwire_state *st,
    uint64_t height,
    const unsigned char *witness_d66_or_null
) {
    VERIFY_CHECK(ctx != NULL);
    ARG_CHECK(st != NULL);

    if (st->triggered) {
        return 1;
    }
    if (witness_d66_or_null != NULL) {
        if (secp521r1_p2mr_tripwire_valid_witness(ctx, witness_d66_or_null)) {
            st->triggered = 1;
            st->has_trigger_height = 1;
            st->trigger_height = height;
        }
    }
    return 1;
}

int secp521r1_p2mr_leaf_allowed(
    const secp521r1_p2mr_tripwire_state *st,
    uint64_t height,
    uint8_t leaf_ver
) {
    if (leaf_ver == SECP521R1_P2MR_LEAF_VER_PQC) {
        return 1;
    }
    if (leaf_ver == SECP521R1_P2MR_LEAF_VER_ECC) {
        if (st == NULL) {
            return 0;
        }
        if (st->triggered && st->has_trigger_height &&
            height >= st->trigger_height &&
            (height - st->trigger_height) >= st->activation_delay) {
            return 0;
        }
        return 1;
    }
    return 0;
}

int secp521r1_bech32m_encode(
    char *out,
    size_t *out_len,
    const char *hrp,
    const unsigned char *data5,
    size_t data5_len
) {
    return secp521r1_bech32m_encode_internal(out, out_len, hrp, data5, data5_len);
}

int secp521r1_bech32m_decode(
    char *hrp_out,
    size_t *hrp_len,
    unsigned char *data5_out,
    size_t *data5_len,
    const char *str
) {
    return secp521r1_bech32m_decode_internal(hrp_out, hrp_len, data5_out, data5_len, str);
}

int secp521r1_p2mr_address_encode(
    char *out,
    size_t *out_len,
    const char *hrp,
    const unsigned char *root32
) {
    size_t hrp_len = 0;
    unsigned char data5[53];
    size_t conv_len = 52U;

    if (out == NULL || out_len == NULL || hrp == NULL || root32 == NULL) {
        return 0;
    }
    if (!secp521r1_bech32_validate_hrp_lower(hrp, 30U, &hrp_len)) {
        return 0;
    }

    data5[0] = (unsigned char)SECP521R1_P2MR_WITNESS_VERSION;
    if (!secp521r1_bech32_convert_bits(data5 + 1, &conv_len, 5U, root32, 32U, 8U, 1) || conv_len != 52U) {
        return 0;
    }
    return secp521r1_bech32m_encode_internal(out, out_len, hrp, data5, 53U);
}

int secp521r1_p2mr_address_decode(
    unsigned char *root32_out,
    const char *expected_hrp,
    const char *addr
) {
    size_t exp_len = 0;
    size_t addr_len = 0;
    char dec_hrp[SECP521R1_BECH32_HRP_MAX_LEN + 1U];
    size_t dec_hrp_len = sizeof(dec_hrp);
    unsigned char data5[90];
    size_t data5_len = sizeof(data5);
    unsigned char tmp32[32];
    size_t out_bytes = sizeof(tmp32);

    if (root32_out == NULL || expected_hrp == NULL || addr == NULL) {
        return 0;
    }
    if (!secp521r1_bech32_validate_hrp_lower(expected_hrp, 30U, &exp_len)) {
        return 0;
    }
    while (addr[addr_len] != '\0') {
        if (addr_len >= 90U) {
            return 0;
        }
        addr_len++;
    }
    if (addr_len == 0U) {
        return 0;
    }
    if (!secp521r1_bech32m_decode_internal(dec_hrp, &dec_hrp_len, data5, &data5_len, addr)) {
        return 0;
    }
    if (dec_hrp_len != exp_len || memcmp(dec_hrp, expected_hrp, exp_len) != 0) {
        return 0;
    }
    if (data5_len != 53U || data5[0] != (unsigned char)SECP521R1_P2MR_WITNESS_VERSION) {
        return 0;
    }
    if (!secp521r1_bech32_convert_bits(tmp32, &out_bytes, 8U, data5 + 1, 52U, 5U, 0) || out_bytes != 32U) {
        return 0;
    }
    memcpy(root32_out, tmp32, 32U);
    return 1;
}

#endif /* SECP521R1_MODULE_P2MR_MAIN_H */
