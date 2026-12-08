#ifndef SECP521R1_BECH32M_IMPL_H
#define SECP521R1_BECH32M_IMPL_H

#include "util.h"
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define SECP521R1_BECH32M_CONST UINT32_C(0x2bc830a3)
#define SECP521R1_BECH32_HRP_MAX_LEN 83U

static const char secp521r1_bech32_charset[33] = "qpzry9x8gf2tvdw0s3jn54khce6mua7l";

static const int8_t secp521r1_bech32_charset_rev[128] = {
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1,
    15, -1, 10, 17, 21, 20, 26, 30,  7,  5, -1, -1, -1, -1, -1, -1,
    -1, 29, -1, 24, 13, 25,  9,  8, 23, -1, 18, 22, 31, 27, 19, -1,
     1,  0,  3, 16, 11, 28, 12, 14,  6,  4,  2, -1, -1, -1, -1, -1,
    -1, 29, -1, 24, 13, 25,  9,  8, 23, -1, 18, 22, 31, 27, 19, -1,
     1,  0,  3, 16, 11, 28, 12, 14,  6,  4,  2, -1, -1, -1, -1, -1
};

static uint32_t secp521r1_bech32_polymod_step(uint32_t pre) {
    uint8_t b = (uint8_t)(pre >> 25);
    return ((pre & UINT32_C(0x1ffffff)) << 5) ^
           ((UINT32_C(0) - (uint32_t)((b >> 0) & 1U)) & UINT32_C(0x3b6a57b2)) ^
           ((UINT32_C(0) - (uint32_t)((b >> 1) & 1U)) & UINT32_C(0x26508e6d)) ^
           ((UINT32_C(0) - (uint32_t)((b >> 2) & 1U)) & UINT32_C(0x1ea119fa)) ^
           ((UINT32_C(0) - (uint32_t)((b >> 3) & 1U)) & UINT32_C(0x3d4233dd)) ^
           ((UINT32_C(0) - (uint32_t)((b >> 4) & 1U)) & UINT32_C(0x2a1462b3));
}

static int secp521r1_bech32_validate_hrp_lower(const char *hrp, size_t max_len, size_t *len_out) {
    size_t len = 0;

    if (hrp == NULL) {
        return 0;
    }
    while (hrp[len] != '\0') {
        unsigned char c = (unsigned char)hrp[len];
        if (len >= max_len) {
            return 0;
        }
        if (c < 33U || c > 126U || (c >= 'A' && c <= 'Z')) {
            return 0;
        }
        len++;
    }
    if (len == 0U) {
        return 0;
    }
    *len_out = len;
    return 1;
}

static int secp521r1_bech32m_encode_internal(
    char *out,
    size_t *out_len,
    const char *hrp,
    const unsigned char *data5,
    size_t data5_len
) {
    size_t hrp_len = 0;
    size_t total_len;
    size_t i;
    uint32_t chk = 1U;

    if (out == NULL || out_len == NULL || hrp == NULL) {
        return 0;
    }
    if (data5 == NULL && data5_len > 0U) {
        return 0;
    }
    if (!secp521r1_bech32_validate_hrp_lower(hrp, SECP521R1_BECH32_HRP_MAX_LEN, &hrp_len)) {
        return 0;
    }
    if (data5_len > ((size_t)-1 - hrp_len - 8U)) {
        return 0;
    }
    total_len = hrp_len + 1U + data5_len + 6U;
    if (*out_len < total_len + 1U) {
        return 0;
    }
    for (i = 0; i < data5_len; i++) {
        if (data5[i] >= 32U) {
            return 0;
        }
    }

    for (i = 0; i < hrp_len; i++) {
        chk = secp521r1_bech32_polymod_step(chk) ^ ((uint32_t)(unsigned char)hrp[i] >> 5);
    }
    chk = secp521r1_bech32_polymod_step(chk);
    for (i = 0; i < hrp_len; i++) {
        chk = secp521r1_bech32_polymod_step(chk) ^ ((uint32_t)(unsigned char)hrp[i] & 0x1fU);
    }
    for (i = 0; i < data5_len; i++) {
        chk = secp521r1_bech32_polymod_step(chk) ^ (uint32_t)data5[i];
    }
    for (i = 0; i < 6U; i++) {
        chk = secp521r1_bech32_polymod_step(chk);
    }
    chk ^= SECP521R1_BECH32M_CONST;

    memcpy(out, hrp, hrp_len);
    out[hrp_len] = '1';
    for (i = 0; i < data5_len; i++) {
        out[hrp_len + 1U + i] = secp521r1_bech32_charset[data5[i]];
    }
    for (i = 0; i < 6U; i++) {
        out[hrp_len + 1U + data5_len + i] = secp521r1_bech32_charset[(chk >> ((5U - (unsigned int)i) * 5U)) & 0x1fU];
    }
    out[total_len] = '\0';
    *out_len = total_len;
    return 1;
}

static int secp521r1_bech32m_decode_internal(
    char *hrp_out,
    size_t *hrp_len,
    unsigned char *data5_out,
    size_t *data5_len,
    const char *str
) {
    size_t len = 0;
    size_t sep = 0;
    int has_sep = 0;
    int has_lower = 0;
    int has_upper = 0;
    size_t actual_hrp_len;
    size_t actual_data5_len;
    size_t i;
    uint32_t chk = 1U;

    if (hrp_out == NULL || hrp_len == NULL || data5_len == NULL || str == NULL) {
        return 0;
    }
    if (data5_out == NULL && *data5_len > 0U) {
        return 0;
    }

    while (str[len] != '\0') {
        unsigned char c = (unsigned char)str[len];
        if (c < 33U || c > 126U) {
            return 0;
        }
        if (c >= 'a' && c <= 'z') {
            has_lower = 1;
        } else if (c >= 'A' && c <= 'Z') {
            has_upper = 1;
        }
        if (c == '1') {
            sep = len;
            has_sep = 1;
        }
        len++;
    }

    if (len == 0U || (has_lower && has_upper) || !has_sep) {
        return 0;
    }
    if (sep == 0U || sep > SECP521R1_BECH32_HRP_MAX_LEN) {
        return 0;
    }
    if (len - (sep + 1U) < 6U) {
        return 0;
    }

    actual_hrp_len = sep;
    actual_data5_len = len - (sep + 1U) - 6U;
    if (*hrp_len < actual_hrp_len + 1U || *data5_len < actual_data5_len) {
        return 0;
    }
    if (actual_data5_len > 0U && data5_out == NULL) {
        return 0;
    }

    for (i = 0; i < actual_hrp_len; i++) {
        unsigned char c = (unsigned char)str[i];
        unsigned char lc = (c >= 'A' && c <= 'Z') ? (unsigned char)(c + 32U) : c;
        chk = secp521r1_bech32_polymod_step(chk) ^ ((uint32_t)lc >> 5);
    }
    chk = secp521r1_bech32_polymod_step(chk);
    for (i = 0; i < actual_hrp_len; i++) {
        unsigned char c = (unsigned char)str[i];
        unsigned char lc = (c >= 'A' && c <= 'Z') ? (unsigned char)(c + 32U) : c;
        chk = secp521r1_bech32_polymod_step(chk) ^ ((uint32_t)lc & 0x1fU);
    }
    for (i = sep + 1U; i < len; i++) {
        unsigned char c = (unsigned char)str[i];
        int8_t v = secp521r1_bech32_charset_rev[c];
        if (v < 0) {
            return 0;
        }
        chk = secp521r1_bech32_polymod_step(chk) ^ (uint32_t)v;
    }
    if (chk != SECP521R1_BECH32M_CONST) {
        return 0;
    }

    for (i = 0; i < actual_hrp_len; i++) {
        unsigned char c = (unsigned char)str[i];
        hrp_out[i] = (char)((c >= 'A' && c <= 'Z') ? (unsigned char)(c + 32U) : c);
    }
    hrp_out[actual_hrp_len] = '\0';
    for (i = 0; i < actual_data5_len; i++) {
        data5_out[i] = (unsigned char)secp521r1_bech32_charset_rev[(unsigned char)str[sep + 1U + i]];
    }
    *hrp_len = actual_hrp_len;
    *data5_len = actual_data5_len;
    return 1;
}

static int secp521r1_bech32_convert_bits(
    unsigned char *out,
    size_t *out_len,
    unsigned int out_bits,
    const unsigned char *in,
    size_t in_len,
    unsigned int in_bits,
    int pad
) {
    uint32_t acc = 0U;
    unsigned int bits = 0U;
    uint32_t maxv = (UINT32_C(1) << out_bits) - 1U;
    uint32_t max_acc = (UINT32_C(1) << (in_bits + out_bits - 1U)) - 1U;
    size_t cap = *out_len;
    size_t pos = 0U;
    size_t i;

    for (i = 0; i < in_len; i++) {
        uint32_t value = (uint32_t)in[i];
        if ((value >> in_bits) != 0U) {
            return 0;
        }
        acc = ((acc << in_bits) | value) & max_acc;
        bits += in_bits;
        while (bits >= out_bits) {
            bits -= out_bits;
            if (pos >= cap) {
                return 0;
            }
            out[pos++] = (unsigned char)((acc >> bits) & maxv);
        }
    }
    if (pad) {
        if (bits > 0U) {
            if (pos >= cap) {
                return 0;
            }
            out[pos++] = (unsigned char)((acc << (out_bits - bits)) & maxv);
        }
    } else {
        if (bits >= in_bits || ((acc << (out_bits - bits)) & maxv) != 0U) {
            return 0;
        }
    }
    *out_len = pos;
    return 1;
}

#endif /* SECP521R1_BECH32M_IMPL_H */
