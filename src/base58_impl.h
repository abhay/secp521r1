#ifndef SECP521R1_BASE58_IMPL_H
#define SECP521R1_BASE58_IMPL_H

#include "sha256_impl.h"
#include "util.h"
#include <stddef.h>
#include <stdint.h>
#include <string.h>

#define SECP521R1_BASE58_MAX_PAYLOAD_INTERNAL 256U
#define SECP521R1_BASE58_MAX_RAW_LEN          (SECP521R1_BASE58_MAX_PAYLOAD_INTERNAL + 4U)
#define SECP521R1_BASE58_WORK_CAP             ((SECP521R1_BASE58_MAX_RAW_LEN * 138U) / 100U + 2U)

static const char secp521r1_base58_alphabet[59] =
    "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";

/* Constant-time map from base-58 digit [0, 57] to ASCII character without secret-indexed loads. */
static char secp521r1_base58_char_ct(unsigned char digit) {
    uint32_t acc = 0U;
    uint32_t i;

    for (i = 0U; i < 58U; i++) {
        uint32_t diff = (uint32_t)digit ^ i;
        uint32_t is_eq = ((diff | (UINT32_C(0) - diff)) >> 31) ^ UINT32_C(1);
        uint32_t mask = UINT32_C(0) - is_eq;
        acc |= (uint32_t)(unsigned char)secp521r1_base58_alphabet[i] & mask;
    }
    return (char)(unsigned char)acc;
}

/* Constant-time map from ASCII character to base-58 digit [0, 57], or -1 if invalid. */
static int secp521r1_base58_val_ct(unsigned char c) {
    uint32_t val = 0U;
    uint32_t found = 0U;
    uint32_t i;

    for (i = 0U; i < 58U; i++) {
        uint32_t diff = (uint32_t)c ^ (uint32_t)(unsigned char)secp521r1_base58_alphabet[i];
        uint32_t is_eq = ((diff | (UINT32_C(0) - diff)) >> 31) ^ UINT32_C(1);
        uint32_t mask = UINT32_C(0) - is_eq;
        val |= i & mask;
        found |= is_eq;
    }
    return found ? (int)val : -1;
}

static void secp521r1_base58_checksum(unsigned char out4[4], const unsigned char *data, size_t len) {
    secp521r1_sha256 sha;
    unsigned char h1[32];
    unsigned char h2[32];

#ifndef ENABLE_MODULE_SHRINCS
    (void)secp521r1_hmac_sha256_initialize;
    (void)secp521r1_hmac_sha256_write;
    (void)secp521r1_hmac_sha256_finalize;
#endif

    secp521r1_sha256_initialize(&sha);
    if (len > 0U) {
        secp521r1_sha256_write(&sha, data, len);
    }
    secp521r1_sha256_finalize(&sha, h1);

    secp521r1_sha256_initialize(&sha);
    secp521r1_sha256_write(&sha, h1, 32U);
    secp521r1_sha256_finalize(&sha, h2);

    memcpy(out4, h2, 4U);
    secp521r1_sha256_clear(&sha);
    secp521r1_memclear_explicit(h1, sizeof(h1));
    secp521r1_memclear_explicit(h2, sizeof(h2));
}

/* Constant-time Base58 encoding for raw[0..raw_len-1] (raw_len <= SECP521R1_BASE58_MAX_RAW_LEN).
 * Uses fixed loop bounds, division-free Barrett reduction by 58, and branchless alphabet lookup.
 * When ctx != NULL, only the public output-length offsets (z, skip) are declassified for ctgrind. */
static int secp521r1_base58_encode_ct(
    const secp521r1_context *ctx,
    char *out,
    size_t *out_len,
    const unsigned char *raw,
    size_t raw_len
) {
    unsigned char b58[SECP521R1_BASE58_WORK_CAP];
    size_t b58_cap;
    size_t z = 0U;
    size_t skip = 0U;
    size_t needed;
    size_t i;
    uint32_t z_still = 1U;
    uint32_t s_still = 1U;

    if (out == NULL || out_len == NULL || raw == NULL || raw_len > SECP521R1_BASE58_MAX_RAW_LEN) {
        return 0;
    }

    for (i = 0; i < raw_len; i++) {
        uint32_t is_zero = (((uint32_t)raw[i] - UINT32_C(1)) >> 31) & UINT32_C(1);
        z_still &= is_zero;
        z += (size_t)z_still;
    }

    b58_cap = (raw_len * 138U) / 100U + 2U;
    memset(b58, 0, b58_cap);

    for (i = 0; i < raw_len; i++) {
        uint32_t carry = (uint32_t)raw[i];
        size_t j = b58_cap;
        while (j > 0U) {
            uint32_t q;
            j--;
            /* carry <= 255 + 256 * 57 = 14847; (carry * 4520) >> 18 == carry / 58 exactly. */
            carry += UINT32_C(256) * (uint32_t)b58[j];
            q = (carry * UINT32_C(4520)) >> 18;
            b58[j] = (unsigned char)(carry - q * UINT32_C(58));
            carry = q;
        }
    }

    for (i = 0; i < b58_cap; i++) {
        uint32_t is_zero = (((uint32_t)b58[i] - UINT32_C(1)) >> 31) & UINT32_C(1);
        s_still &= is_zero;
        skip += (size_t)s_still;
    }

    if (ctx != NULL) {
        SECP521R1_DECLASSIFY(ctx, &z, sizeof(z));
        SECP521R1_DECLASSIFY(ctx, &skip, sizeof(skip));
    }

    needed = z + (b58_cap - skip);
    if (*out_len < needed + 1U) {
        secp521r1_memclear_explicit(b58, sizeof(b58));
        return 0;
    }

    for (i = 0; i < z; i++) {
        out[i] = '1';
    }
    for (i = skip; i < b58_cap; i++) {
        out[z + (i - skip)] = secp521r1_base58_char_ct(b58[i]);
    }
    out[needed] = '\0';
    *out_len = needed;

    secp521r1_memclear_explicit(b58, sizeof(b58));
    return 1;
}

static int secp521r1_base58check_encode_internal(
    const secp521r1_context *ctx,
    char *out,
    size_t *out_len,
    const unsigned char *payload,
    size_t payload_len
) {
    unsigned char raw[SECP521R1_BASE58_MAX_RAW_LEN];
    int ok;

    if (out == NULL || out_len == NULL) {
        return 0;
    }
    if (payload == NULL && payload_len > 0U) {
        return 0;
    }
    if (payload_len > SECP521R1_BASE58_MAX_PAYLOAD_INTERNAL) {
        return 0;
    }

    if (payload_len > 0U) {
        memcpy(raw, payload, payload_len);
    }
    secp521r1_base58_checksum(raw + payload_len, raw, payload_len);
    ok = secp521r1_base58_encode_ct(ctx, out, out_len, raw, payload_len + 4U);
    secp521r1_memclear_explicit(raw, sizeof(raw));
    return ok;
}

static int secp521r1_base58check_decode_internal(
    unsigned char *out,
    size_t *out_len,
    const char *str
) {
    unsigned char bin[SECP521R1_BASE58_MAX_RAW_LEN];
    unsigned char raw[SECP521R1_BASE58_MAX_RAW_LEN];
    unsigned char chk[4];
    size_t str_len;
    size_t z = 0U;
    size_t skip = 0U;
    size_t sig_bytes;
    size_t total_bytes;
    size_t payload_len;
    size_t i;
    int ok = 0;

    if (out == NULL || out_len == NULL || str == NULL) {
        return 0;
    }

    str_len = strlen(str);
    if (str_len == 0U) {
        return 0;
    }

    while (z < str_len && str[z] == '1') {
        z++;
    }
    if (z > SECP521R1_BASE58_MAX_RAW_LEN) {
        return 0;
    }

    memset(bin, 0, sizeof(bin));
    for (i = z; i < str_len; i++) {
        int digit = secp521r1_base58_val_ct((unsigned char)str[i]);
        uint32_t carry;
        size_t j;
        if (digit < 0) {
            goto cleanup;
        }
        carry = (uint32_t)digit;
        j = sizeof(bin);
        while (j > 0U) {
            j--;
            carry += UINT32_C(58) * (uint32_t)bin[j];
            bin[j] = (unsigned char)(carry & 0xffU);
            carry >>= 8;
        }
        if (carry != 0U) {
            goto cleanup;
        }
    }

    while (skip < sizeof(bin) && bin[skip] == 0U) {
        skip++;
    }
    sig_bytes = sizeof(bin) - skip;
    if (z > SECP521R1_BASE58_MAX_RAW_LEN - sig_bytes) {
        goto cleanup;
    }
    total_bytes = z + sig_bytes;
    if (total_bytes < 4U) {
        goto cleanup;
    }

    if (z > 0U) {
        memset(raw, 0, z);
    }
    if (sig_bytes > 0U) {
        memcpy(raw + z, bin + skip, sig_bytes);
    }

    payload_len = total_bytes - 4U;
    secp521r1_base58_checksum(chk, raw, payload_len);
    if (!secp521r1_memcmp_ct(chk, raw + payload_len, 4U)) {
        goto cleanup;
    }
    if (*out_len < payload_len) {
        goto cleanup;
    }

    if (payload_len > 0U) {
        memcpy(out, raw, payload_len);
    }
    *out_len = payload_len;
    ok = 1;

cleanup:
    secp521r1_memclear_explicit(bin, sizeof(bin));
    secp521r1_memclear_explicit(raw, sizeof(raw));
    secp521r1_memclear_explicit(chk, sizeof(chk));
    return ok;
}

#endif /* SECP521R1_BASE58_IMPL_H */
