#include "secp521r1.h"
#ifdef ENABLE_MODULE_ECDH
# include "secp521r1_ecdh.h"
#endif
#ifdef ENABLE_MODULE_RECOVERY
# include "secp521r1_recovery.h"
#endif
#ifdef ENABLE_MODULE_EXTRAKEYS
# include "secp521r1_extrakeys.h"
#endif
#ifdef ENABLE_MODULE_SCHNORRSIG
# include "secp521r1_schnorrsig.h"
#endif
#ifdef ENABLE_MODULE_MUSIG
# include "secp521r1_musig.h"
#endif
#ifdef ENABLE_MODULE_SILENTPAYMENTS
# include "secp521r1_silentpayments.h"
#endif
#ifdef ENABLE_MODULE_ELLSWIFT
# include "secp521r1_ellswift.h"
#endif
#ifdef ENABLE_MODULE_BIP32
# include "secp521r1_bip32.h"
#endif
#ifdef ENABLE_MODULE_P2MR
# include "secp521r1_p2mr.h"
#endif
#ifdef ENABLE_MODULE_SHRINCS
# include "secp521r1_shrincs.h"
#endif

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "FAIL %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        exit(1); \
    } \
} while (0)

/* NIST P-521 group order n (66 bytes big-endian). */
static const unsigned char ORDER_N[66] = {
    0x01, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xfa, 0x51, 0x86, 0x87, 0x83, 0xbf, 0x2f,
    0x96, 0x6b, 0x7f, 0xcc, 0x01, 0x48, 0xf7, 0x09,
    0xa5, 0xd0, 0x3b, 0xb5, 0xc9, 0xb8, 0x89, 0x9c,
    0x47, 0xae, 0xbb, 0x6f, 0xb7, 0x1e, 0x91, 0x38,
    0x64, 0x09
};

/* Deterministic test PRNG (xoshiro256-like splitmix64) for reproducible test inputs. */
static uint64_t rng_state = 0x5ec521a1beefcafeULL;

static uint64_t rng_next64(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void fill_random(unsigned char *out, size_t len) {
    size_t i = 0;
    while (i < len) {
        uint64_t v = rng_next64();
        size_t j;
        for (j = 0; j < 8 && i < len; j++, i++) {
            out[i] = (unsigned char)(v >> (j * 8));
        }
    }
}

static void fill_seckey(const secp521r1_context *ctx, unsigned char sk[66]) {
    do {
        fill_random(sk, 66);
        sk[0] &= 0x01;
    } while (!secp521r1_ec_seckey_verify(ctx, sk));
}

static void hex_to_bytes(unsigned char *out, const char *hex, size_t len) {
    size_t i;
    for (i = 0; i < len; i++) {
        unsigned int hi, lo;
        char c1 = hex[2 * i], c2 = hex[2 * i + 1];
        hi = (unsigned int)(c1 >= 'a' ? c1 - 'a' + 10 : (c1 >= 'A' ? c1 - 'A' + 10 : c1 - '0'));
        lo = (unsigned int)(c2 >= 'a' ? c2 - 'a' + 10 : (c2 >= 'A' ? c2 - 'A' + 10 : c2 - '0'));
        out[i] = (unsigned char)((hi << 4) | lo);
    }
}

static int illegal_cb_fired = 0;
static void test_illegal_callback(const char *msg, void *data) {
    (void)msg;
    (void)data;
    illegal_cb_fired++;
}

static void test_context_and_blinding(void) {
    secp521r1_context *ctx = secp521r1_context_create(SECP521R1_CONTEXT_SIGN | SECP521R1_CONTEXT_VERIFY);
    secp521r1_context *cloned;
    unsigned char sk[66], seed[64];
    secp521r1_pubkey pk_static, pk_plain, pk_blind, pk_cloned;
    unsigned char ser1[67], ser2[67];
    size_t len1 = 67, len2 = 67;

    CHECK(ctx != NULL);
    fill_seckey(ctx, sk);
    fill_random(seed, 64);

    CHECK(secp521r1_ec_pubkey_create(secp521r1_context_static, &pk_static, sk) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk_plain, sk) == 1);
    CHECK(secp521r1_context_randomize(ctx, seed) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk_blind, sk) == 1);

    cloned = secp521r1_context_clone(ctx);
    CHECK(cloned != NULL);
    CHECK(secp521r1_ec_pubkey_create(cloned, &pk_cloned, sk) == 1);

    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk_static, &pk_plain) == 0);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk_plain, &pk_blind) == 0);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk_blind, &pk_cloned) == 0);

    CHECK(secp521r1_ec_pubkey_serialize(ctx, ser1, &len1, &pk_plain, SECP521R1_EC_COMPRESSED) == 1);
    CHECK(secp521r1_ec_pubkey_serialize(ctx, ser2, &len2, &pk_blind, SECP521R1_EC_COMPRESSED) == 1);
    CHECK(len1 == 67 && len2 == 67 && memcmp(ser1, ser2, 67) == 0);

    /* Reset blinding to NULL and verify consistency. */
    CHECK(secp521r1_context_randomize(ctx, NULL) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk_blind, sk) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk_plain, &pk_blind) == 0);

    secp521r1_context_destroy(cloned);
    secp521r1_context_destroy(ctx);
    secp521r1_context_destroy(NULL);
    printf("[PASS] context & blinding\n");
}

static void test_keys_serialization_and_tweaks(const secp521r1_context *ctx) {
    unsigned char zero[66], one[66], n_minus_1[66], over_top[66];
    unsigned char sk1[66], sk2[66], tweak[66], sk_tw[66];
    secp521r1_pubkey pk1, pk2, pk_parsed, pk_tw, pk_comb, pk_neg;
    unsigned char comp[67], uncomp[133], hybrid[133];
    size_t clen = 67, ulen = 133;
    const secp521r1_pubkey *pair[2];

    /* Secret key boundary checks: 0 invalid, 1 valid, n-1 valid, n invalid, >= 2^521 invalid. */
    memset(zero, 0, 66);
    memset(one, 0, 66); one[65] = 1;
    memcpy(n_minus_1, ORDER_N, 66); n_minus_1[65] -= 1;
    memcpy(over_top, one, 66); over_top[0] = 0x02;

    CHECK(secp521r1_ec_seckey_verify(ctx, zero) == 0);
    CHECK(secp521r1_ec_seckey_verify(ctx, one) == 1);
    CHECK(secp521r1_ec_seckey_verify(ctx, n_minus_1) == 1);
    CHECK(secp521r1_ec_seckey_verify(ctx, ORDER_N) == 0);
    CHECK(secp521r1_ec_seckey_verify(ctx, over_top) == 0);

    /* 1 * G + (n - 1) * G == O (combine must fail). */
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk1, one) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk2, n_minus_1) == 1);
    pair[0] = &pk1; pair[1] = &pk2;
    CHECK(secp521r1_ec_pubkey_combine(ctx, &pk_comb, pair, 2) == 0);

    /* Verify neg(G) == (n - 1)*G. */
    pk_neg = pk1;
    CHECK(secp521r1_ec_pubkey_negate(ctx, &pk_neg) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk_neg, &pk2) == 0);

    /* Compressed, uncompressed, and hybrid pubkey parse/serialize roundtrips. */
    fill_seckey(ctx, sk1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk1, sk1) == 1);
    CHECK(secp521r1_ec_pubkey_serialize(ctx, comp, &clen, &pk1, SECP521R1_EC_COMPRESSED) == 1);
    CHECK(clen == 67 && (comp[0] == 0x02 || comp[0] == 0x03));
    CHECK(secp521r1_ec_pubkey_serialize(ctx, uncomp, &ulen, &pk1, SECP521R1_EC_UNCOMPRESSED) == 1);
    CHECK(ulen == 133 && uncomp[0] == 0x04);

    CHECK(secp521r1_ec_pubkey_parse(ctx, &pk_parsed, comp, 67) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk1, &pk_parsed) == 0);
    CHECK(secp521r1_ec_pubkey_parse(ctx, &pk_parsed, uncomp, 133) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk1, &pk_parsed) == 0);

    /* Hybrid format: valid parity accepted, mismatched parity rejected. */
    memcpy(hybrid, uncomp, 133);
    hybrid[0] = (unsigned char)(0x06 | (uncomp[132] & 1));
    CHECK(secp521r1_ec_pubkey_parse(ctx, &pk_parsed, hybrid, 133) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk1, &pk_parsed) == 0);
    hybrid[0] ^= 1;
    CHECK(secp521r1_ec_pubkey_parse(ctx, &pk_parsed, hybrid, 133) == 0);

    /* Reject off-curve point, x >= p, wrong lengths, wrong prefix. */
    uncomp[132] ^= 1;
    CHECK(secp521r1_ec_pubkey_parse(ctx, &pk_parsed, uncomp, 133) == 0);
    comp[1] = 0x02; /* x >= 2^521 > p */
    CHECK(secp521r1_ec_pubkey_parse(ctx, &pk_parsed, comp, 67) == 0);
    memset(comp + 1, 0xff, 66); comp[1] = 0x01; /* x == p */
    CHECK(secp521r1_ec_pubkey_parse(ctx, &pk_parsed, comp, 67) == 0);

    /* Tweak add & tweak mul homomorphic consistency. */
    fill_seckey(ctx, tweak);
    memcpy(sk_tw, sk1, 66);
    pk_tw = pk1;
    CHECK(secp521r1_ec_seckey_tweak_add(ctx, sk_tw, tweak) == 1);
    CHECK(secp521r1_ec_pubkey_tweak_add(ctx, &pk_tw, tweak) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk2, sk_tw) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk2, &pk_tw) == 0);

    memcpy(sk_tw, sk1, 66);
    pk_tw = pk1;
    CHECK(secp521r1_ec_seckey_tweak_mul(ctx, sk_tw, tweak) == 1);
    CHECK(secp521r1_ec_pubkey_tweak_mul(ctx, &pk_tw, tweak) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk2, sk_tw) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk2, &pk_tw) == 0);

    /* Combine (sk1 + sk2)*G == sk1*G + sk2*G. */
    fill_seckey(ctx, sk2);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk2, sk2) == 1);
    pair[0] = &pk1; pair[1] = &pk2;
    CHECK(secp521r1_ec_pubkey_combine(ctx, &pk_comb, pair, 2) == 1);
    memcpy(sk_tw, sk1, 66);
    CHECK(secp521r1_ec_seckey_tweak_add(ctx, sk_tw, sk2) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk_tw, sk_tw) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk_comb, &pk_tw) == 0);

    printf("[PASS] keys, serialization & tweaks\n");
}

static void test_rfc6979_and_ecdsa(const secp521r1_context *ctx) {
    /* Official RFC 6979 Appendix A.2.7 test vector: ECDSA, P-521, SHA-512, message = "sample" */
    const char *x_hex =
        "00fad06daa62ba3b25d2fb40133da757205de67f5bb0018fee8c86e1b68c7e75"
        "caa896eb32f1f47c70855836a6d16fcc1466f6d8fbec67db89ec0c08b0e996b83538";
    /* SHA-512("sample") */
    const char *h_hex =
        "39a5e04aaff7455d9850c605364f514c11324ce64016960d23d5dc57d3ffd8f4"
        "9a739468ab8049bf18eef820cdb1ad6c9015f838556bc7fad4138b23fdf986c7";
    /* Expected k, r, s from RFC 6979 Appendix A.2.7 (SHA-512, "sample"; s is already low-S) */
    const char *k_hex =
        "01dae2ea071f8110dc26882d4d5eae0621a3256fc8847fb9022e2b7d28e6f101"
        "98b1574fdd03a9053c08a1854a168aa5a57470ec97dd5ce090124ef52a2f7ecbffd3";
    const char *r_hex =
        "00c328fafcbd79dd77850370c46325d987cb525569fb63c5d3bc53950e6d4c5f"
        "174e25a1ee9017b5d450606add152b534931d7d4e8455cc91f9b15bf05ec36e377fa";
    const char *s_hex =
        "00617cce7cf5064806c467f678d3b4080d6f1cc50af26ca209417308281b68af"
        "282623eaa63e5b5c0723d8b8c37ff0777b1a20f8ccb1dccc43997f1ee0e44da4a67a";

    unsigned char sk[66], h[64], expected_k[66], got_k[66], expected_r[66], expected_s[66];
    secp521r1_pubkey pk;
    secp521r1_ecdsa_signature sig, sig2, sig_hi;
    unsigned char compact[132], compact_hi[132], der[139];
    size_t derlen;
    int i;

    hex_to_bytes(sk, x_hex, 66);
    hex_to_bytes(h, h_hex, 64);
    hex_to_bytes(expected_k, k_hex, 66);
    hex_to_bytes(expected_r, r_hex, 66);
    hex_to_bytes(expected_s, s_hex, 66);

    CHECK(secp521r1_nonce_function_rfc6979(got_k, h, sk, NULL, NULL, 0) == 1);
    CHECK(memcmp(got_k, expected_k, 66) == 0);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk, sk) == 1);
    CHECK(secp521r1_ecdsa_sign(ctx, &sig, h, sk, NULL, NULL) == 1);
    CHECK(secp521r1_ecdsa_signature_serialize_compact(ctx, compact, &sig) == 1);
    CHECK(memcmp(compact, expected_r, 66) == 0);
    CHECK(memcmp(compact + 66, expected_s, 66) == 0);
    CHECK(secp521r1_ecdsa_verify(ctx, &sig, h, &pk) == 1);

    /* Sign, verify, DER roundtrip, tamper checks across 10 random keys + messages. */
    for (i = 0; i < 10; i++) {
        unsigned char rsk[66], msg[64];
        fill_seckey(ctx, rsk);
        fill_random(msg, 64);
        CHECK(secp521r1_ec_pubkey_create(ctx, &pk, rsk) == 1);
        CHECK(secp521r1_ecdsa_sign(ctx, &sig, msg, rsk, NULL, NULL) == 1);
        CHECK(secp521r1_ecdsa_verify(ctx, &sig, msg, &pk) == 1);

        /* Compact roundtrip */
        CHECK(secp521r1_ecdsa_signature_serialize_compact(ctx, compact, &sig) == 1);
        CHECK(secp521r1_ecdsa_signature_parse_compact(ctx, &sig2, compact) == 1);
        CHECK(secp521r1_ecdsa_verify(ctx, &sig2, msg, &pk) == 1);

        /* DER roundtrip (exercises long-form 0x30 0x81 <len> whenever seq_len >= 128) */
        derlen = sizeof(der);
        CHECK(secp521r1_ecdsa_signature_serialize_der(ctx, der, &derlen, &sig) == 1);
        CHECK(derlen <= SECP521R1_SIG_DER_MAX_SIZE);
        CHECK(secp521r1_ecdsa_signature_parse_der(ctx, &sig2, der, derlen) == 1);
        CHECK(secp521r1_ecdsa_verify(ctx, &sig2, msg, &pk) == 1);

        /* Tamper message -> must fail */
        msg[i % 64] ^= 0x01;
        CHECK(secp521r1_ecdsa_verify(ctx, &sig, msg, &pk) == 0);
        msg[i % 64] ^= 0x01;

        /* High-S malleability rejection & normalization */
        memcpy(compact_hi, compact, 132);
        {
            /* Compute s_hi = n - s */
            unsigned int borrow = 0;
            int b;
            for (b = 65; b >= 0; b--) {
                int diff = (int)ORDER_N[b] - (int)compact[66 + b] - (int)borrow;
                if (diff < 0) { diff += 256; borrow = 1; } else { borrow = 0; }
                compact_hi[66 + b] = (unsigned char)diff;
            }
        }
        CHECK(secp521r1_ecdsa_signature_parse_compact(ctx, &sig_hi, compact_hi) == 1);
        CHECK(secp521r1_ecdsa_verify(ctx, &sig_hi, msg, &pk) == 0);
        CHECK(secp521r1_ecdsa_signature_normalize(ctx, &sig2, &sig_hi) == 1);
        CHECK(secp521r1_ecdsa_signature_normalize(ctx, NULL, &sig2) == 0);
        CHECK(secp521r1_ecdsa_verify(ctx, &sig2, msg, &pk) == 1);
    }

    /* DER short-form (< 128 bytes) and strict malformed-DER rejection tests. */
    {
        unsigned char small_compact[132];
        unsigned char short_der[139];
        size_t slen = sizeof(short_der);
        unsigned char bad_indef[] = { 0x30, 0x80, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01 };
        unsigned char bad_nonmin_len[] = { 0x30, 0x81, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01 };
        unsigned char bad_neg[] = { 0x30, 0x06, 0x02, 0x01, 0x80, 0x02, 0x01, 0x01 };
        unsigned char bad_leadzero[] = { 0x30, 0x07, 0x02, 0x02, 0x00, 0x01, 0x02, 0x01, 0x01 };
        unsigned char bad_trailing[] = { 0x30, 0x06, 0x02, 0x01, 0x01, 0x02, 0x01, 0x01, 0x00 };

        memset(small_compact, 0, 132);
        small_compact[65] = 0x01;
        small_compact[131] = 0x02;
        CHECK(secp521r1_ecdsa_signature_parse_compact(ctx, &sig, small_compact) == 1);
        CHECK(secp521r1_ecdsa_signature_serialize_der(ctx, short_der, &slen, &sig) == 1);
        CHECK(slen == 8 && short_der[0] == 0x30 && short_der[1] == 0x06);
        CHECK(secp521r1_ecdsa_signature_parse_der(ctx, &sig2, short_der, slen) == 1);

        CHECK(secp521r1_ecdsa_signature_parse_der(ctx, &sig2, bad_indef, sizeof(bad_indef)) == 0);
        CHECK(secp521r1_ecdsa_signature_parse_der(ctx, &sig2, bad_nonmin_len, sizeof(bad_nonmin_len)) == 0);
        CHECK(secp521r1_ecdsa_signature_parse_der(ctx, &sig2, bad_neg, sizeof(bad_neg)) == 0);
        CHECK(secp521r1_ecdsa_signature_parse_der(ctx, &sig2, bad_leadzero, sizeof(bad_leadzero)) == 0);
        CHECK(secp521r1_ecdsa_signature_parse_der(ctx, &sig2, bad_trailing, sizeof(bad_trailing)) == 0);
    }

    /* Synthetic valid ECDSA signature where R.x = n + 1 >= n (r = 1, s = 1, z = 1, Q = R - G).
     * Exercises the rare r + n < p branch of zero-inversion Jacobian ECDSA verification. */
    {
        unsigned char q_bytes[67];
        unsigned char z_one[64];
        unsigned char ovf_compact[132];
        secp521r1_pubkey ovf_pk;
        secp521r1_ecdsa_signature ovf_sig;

        hex_to_bytes(q_bytes,
            "0300dc885f05e8f01fbc0b4e61904e587e424ed684b11e547c5e89e389482f2f96"
            "fa7f92f6cb7400b908a04145fbd12af54b5aa729a8a723f900353ec5e49e2d0afdf8", 67);
        CHECK(secp521r1_ec_pubkey_parse(ctx, &ovf_pk, q_bytes, sizeof(q_bytes)) == 1);
        memset(z_one, 0, sizeof(z_one));
        z_one[63] = 0x01;
        memset(ovf_compact, 0, sizeof(ovf_compact));
        ovf_compact[65] = 0x01;
        ovf_compact[131] = 0x01;
        CHECK(secp521r1_ecdsa_signature_parse_compact(ctx, &ovf_sig, ovf_compact) == 1);
        CHECK(secp521r1_ecdsa_verify(ctx, &ovf_sig, z_one, &ovf_pk) == 1);
        z_one[63] = 0x02;
        CHECK(secp521r1_ecdsa_verify(ctx, &ovf_sig, z_one, &ovf_pk) == 0);
    }

    printf("[PASS] RFC 6979 A.2.7, ECDSA, low-S & strict DER\n");
}

#ifdef ENABLE_MODULE_ECDH
static int test_ecdh_raw_x(unsigned char *out, const unsigned char *x66, const unsigned char *y66, void *data) {
    (void)y66; (void)data;
    memcpy(out, x66, 66);
    return 1;
}

static void test_ecdh(const secp521r1_context *ctx) {
    unsigned char ska[66], skb[66], zero[66];
    secp521r1_pubkey pka, pkb;
    unsigned char sec_a[64], sec_b[64], raw_a[66], raw_b[66];

    fill_seckey(ctx, ska);
    fill_seckey(ctx, skb);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pka, ska) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pkb, skb) == 1);

    CHECK(secp521r1_ecdh(ctx, sec_a, &pkb, ska, NULL, NULL) == 1);
    CHECK(secp521r1_ecdh(ctx, sec_b, &pka, skb, NULL, NULL) == 1);
    CHECK(memcmp(sec_a, sec_b, 64) == 0);

    CHECK(secp521r1_ecdh(ctx, raw_a, &pkb, ska, test_ecdh_raw_x, NULL) == 1);
    CHECK(secp521r1_ecdh(ctx, raw_b, &pka, skb, test_ecdh_raw_x, NULL) == 1);
    CHECK(memcmp(raw_a, raw_b, 66) == 0);

    memset(zero, 0, 66);
    CHECK(secp521r1_ecdh(ctx, sec_a, &pkb, zero, NULL, NULL) == 0);
    CHECK(secp521r1_ecdh(ctx, sec_a, &pkb, ORDER_N, NULL, NULL) == 0);

    printf("[PASS] ECDH\n");
}
#endif

#ifdef ENABLE_MODULE_RECOVERY
static void test_recovery(const secp521r1_context *ctx) {
    int i;
    int seen_even = 0, seen_odd = 0;

    for (i = 0; i < 16; i++) {
        unsigned char sk[66], msg[64], compact[132];
        secp521r1_pubkey pk, rec_pk;
        secp521r1_ecdsa_recoverable_signature rsig, rsig2;
        secp521r1_ecdsa_signature sig;
        int recid = -1;

        fill_seckey(ctx, sk);
        fill_random(msg, 64);
        CHECK(secp521r1_ec_pubkey_create(ctx, &pk, sk) == 1);
        CHECK(secp521r1_ecdsa_sign_recoverable(ctx, &rsig, msg, sk, NULL, NULL) == 1);
        CHECK(secp521r1_ecdsa_recoverable_signature_serialize_compact(ctx, compact, &recid, &rsig) == 1);
        CHECK(recid >= 0 && recid <= 3);
        if (recid & 1) seen_odd = 1; else seen_even = 1;

        CHECK(secp521r1_ecdsa_recoverable_signature_parse_compact(ctx, &rsig2, compact, recid) == 1);
        CHECK(secp521r1_ecdsa_recover(ctx, &rec_pk, &rsig2, msg) == 1);
        CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk, &rec_pk) == 0);

        CHECK(secp521r1_ecdsa_recoverable_signature_convert(ctx, &sig, &rsig2) == 1);
        CHECK(secp521r1_ecdsa_verify(ctx, &sig, msg, &pk) == 1);

        /* Wrong parity recid must NOT recover the original key. */
        CHECK(secp521r1_ecdsa_recoverable_signature_parse_compact(ctx, &rsig2, compact, recid ^ 1) == 1);
        if (secp521r1_ecdsa_recover(ctx, &rec_pk, &rsig2, msg) == 1) {
            CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk, &rec_pk) != 0);
        }
    }
    CHECK(seen_even && seen_odd);
    printf("[PASS] ECDSA recovery\n");
}
#endif

#ifdef ENABLE_MODULE_EXTRAKEYS
static void test_extrakeys(const secp521r1_context *ctx) {
    unsigned char sk[66], sk_out[66], tweak[66], xbuf[66], tw_xbuf[66];
    secp521r1_keypair kp;
    secp521r1_pubkey pk, kp_pk, out_pk;
    secp521r1_xonly_pubkey xpk, xpk2, kp_xpk, out_xpk;
    int parity = -1, tw_parity = -1;

    fill_seckey(ctx, sk);
    fill_seckey(ctx, tweak);

    CHECK(secp521r1_keypair_create(ctx, &kp, sk) == 1);
    CHECK(secp521r1_keypair_sec(ctx, sk_out, &kp) == 1);
    CHECK(memcmp(sk, sk_out, 66) == 0);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pk, sk) == 1);
    CHECK(secp521r1_keypair_pub(ctx, &kp_pk, &kp) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pk, &kp_pk) == 0);

    CHECK(secp521r1_xonly_pubkey_from_pubkey(ctx, &xpk, &parity, &pk) == 1);
    CHECK(secp521r1_keypair_xonly_pub(ctx, &kp_xpk, NULL, &kp) == 1);
    CHECK(secp521r1_xonly_pubkey_cmp(ctx, &xpk, &kp_xpk) == 0);

    CHECK(secp521r1_xonly_pubkey_serialize(ctx, xbuf, &xpk) == 1);
    CHECK(secp521r1_xonly_pubkey_parse(ctx, &xpk2, xbuf) == 1);
    CHECK(secp521r1_xonly_pubkey_cmp(ctx, &xpk, &xpk2) == 0);

    /* X-only tweaking: keypair tweak matches xonly pubkey tweak + check. */
    CHECK(secp521r1_xonly_pubkey_tweak_add(ctx, &out_pk, &xpk, tweak) == 1);
    CHECK(secp521r1_xonly_pubkey_from_pubkey(ctx, &out_xpk, &tw_parity, &out_pk) == 1);
    CHECK(secp521r1_xonly_pubkey_serialize(ctx, tw_xbuf, &out_xpk) == 1);

    CHECK(secp521r1_xonly_pubkey_tweak_add_check(ctx, tw_xbuf, tw_parity, &xpk, tweak) == 1);
    CHECK(secp521r1_xonly_pubkey_tweak_add_check(ctx, tw_xbuf, tw_parity ^ 1, &xpk, tweak) == 0);

    CHECK(secp521r1_keypair_xonly_tweak_add(ctx, &kp, tweak) == 1);
    CHECK(secp521r1_keypair_pub(ctx, &kp_pk, &kp) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &kp_pk, &out_pk) == 0);

    printf("[PASS] extrakeys\n");
}
#endif

#ifdef ENABLE_MODULE_SCHNORRSIG
static void test_schnorrsig(const secp521r1_context *ctx) {
    unsigned char sk[66], msg64[64], aux[64], sig[132], long_msg[256];
    secp521r1_keypair kp;
    secp521r1_xonly_pubkey xpk, other_xpk;
    secp521r1_schnorrsig_extraparams ep = SECP521R1_SCHNORRSIG_EXTRAPARAMS_INIT;
    int i;

    fill_seckey(ctx, sk);
    CHECK(secp521r1_keypair_create(ctx, &kp, sk) == 1);
    CHECK(secp521r1_keypair_xonly_pub(ctx, &xpk, NULL, &kp) == 1);

    for (i = 0; i < 6; i++) {
        fill_random(msg64, 64);
        fill_random(aux, 64);
        CHECK(secp521r1_schnorrsig_sign64(ctx, sig, msg64, &kp, (i % 2 == 0) ? aux : NULL) == 1);
        CHECK(secp521r1_schnorrsig_verify(ctx, sig, msg64, 64, &xpk) == 1);

        /* Tamper r, s, and msg */
        sig[10] ^= 0x01;
        CHECK(secp521r1_schnorrsig_verify(ctx, sig, msg64, 64, &xpk) == 0);
        sig[10] ^= 0x01;
        sig[100] ^= 0x01;
        CHECK(secp521r1_schnorrsig_verify(ctx, sig, msg64, 64, &xpk) == 0);
        sig[100] ^= 0x01;
        msg64[3] ^= 0x80;
        CHECK(secp521r1_schnorrsig_verify(ctx, sig, msg64, 64, &xpk) == 0);
        msg64[3] ^= 0x80;
    }

    /* Wrong pubkey rejected */
    fill_seckey(ctx, sk);
    {
        secp521r1_keypair other_kp;
        CHECK(secp521r1_keypair_create(ctx, &other_kp, sk) == 1);
        CHECK(secp521r1_keypair_xonly_pub(ctx, &other_xpk, NULL, &other_kp) == 1);
        CHECK(secp521r1_schnorrsig_verify(ctx, sig, msg64, 64, &other_xpk) == 0);
    }

    /* Arbitrary-length messages: empty (0 bytes) and multi-block (256 bytes) */
    ep.ndata = aux;
    CHECK(secp521r1_schnorrsig_sign_custom(ctx, sig, NULL, 0, &kp, &ep) == 1);
    CHECK(secp521r1_schnorrsig_verify(ctx, sig, NULL, 0, &xpk) == 1);

    fill_random(long_msg, sizeof(long_msg));
    CHECK(secp521r1_schnorrsig_sign_custom(ctx, sig, long_msg, sizeof(long_msg), &kp, NULL) == 1);
    CHECK(secp521r1_schnorrsig_verify(ctx, sig, long_msg, sizeof(long_msg), &xpk) == 1);

    /* Reject r >= p and s >= n */
    memset(sig, 0xff, 66); sig[0] = 0x01;
    CHECK(secp521r1_schnorrsig_verify(ctx, sig, long_msg, sizeof(long_msg), &xpk) == 0);
    memcpy(sig + 66, ORDER_N, 66);
    CHECK(secp521r1_schnorrsig_verify(ctx, sig, long_msg, sizeof(long_msg), &xpk) == 0);

    printf("[PASS] Schnorr (BIP-340 analog)\n");
}
#endif

#ifdef ENABLE_MODULE_MUSIG
static void test_musig(const secp521r1_context *ctx) {
    /* 3 signers where signer 0 and signer 2 share the same key (exercises duplicate key + second-unique optimization). */
    unsigned char sk[3][66], rand64[3][64], msg[64], tweak_ec[66], tweak_xonly[66];
    secp521r1_keypair kp[3];
    secp521r1_pubkey pk[3], final_pk;
    const secp521r1_pubkey *pks[3];
    secp521r1_xonly_pubkey agg_xpk, final_xpk;
    secp521r1_musig_keyagg_cache cache;
    secp521r1_musig_secnonce secnonce[3];
    secp521r1_musig_pubnonce pubnonce[3], pubnonce_rt;
    const secp521r1_musig_pubnonce *pubnonces[3];
    secp521r1_musig_aggnonce aggnonce, aggnonce_rt;
    secp521r1_musig_session session;
    secp521r1_musig_partial_sig psig[3], psig_rt;
    const secp521r1_musig_partial_sig *psigs[3];
    unsigned char nonce_ser[134], aggnonce_ser[134], psig_ser[66], final_sig[132];
    int i;

    fill_seckey(ctx, sk[0]);
    fill_seckey(ctx, sk[1]);
    memcpy(sk[2], sk[0], 66);
    fill_random(msg, 64);
    fill_seckey(ctx, tweak_ec);
    fill_seckey(ctx, tweak_xonly);

    for (i = 0; i < 3; i++) {
        CHECK(secp521r1_keypair_create(ctx, &kp[i], sk[i]) == 1);
        CHECK(secp521r1_keypair_pub(ctx, &pk[i], &kp[i]) == 1);
        pks[i] = &pk[i];
    }

    CHECK(secp521r1_musig_pubkey_agg(ctx, &agg_xpk, &cache, pks, 3) == 1);

    /* Apply plain EC tweak followed by x-only Taproot tweak. */
    CHECK(secp521r1_musig_pubkey_ec_tweak_add(ctx, NULL, &cache, tweak_ec) == 1);
    CHECK(secp521r1_musig_pubkey_xonly_tweak_add(ctx, &final_pk, &cache, tweak_xonly) == 1);
    CHECK(secp521r1_xonly_pubkey_from_pubkey(ctx, &final_xpk, NULL, &final_pk) == 1);

    for (i = 0; i < 3; i++) {
        fill_random(rand64[i], 64);
        CHECK(secp521r1_musig_nonce_gen(ctx, &secnonce[i], &pubnonce[i], rand64[i], sk[i], &pk[i], msg, &cache, NULL) == 1);
        /* Verify session_secrand64 was cleared to prevent accidental reuse. */
        {
            unsigned char z[64];
            memset(z, 0, 64);
            CHECK(memcmp(rand64[i], z, 64) == 0);
        }
        CHECK(secp521r1_musig_pubnonce_serialize(ctx, nonce_ser, &pubnonce[i]) == 1);
        CHECK(secp521r1_musig_pubnonce_parse(ctx, &pubnonce_rt, nonce_ser) == 1);
        pubnonces[i] = &pubnonce[i];
    }

    CHECK(secp521r1_musig_nonce_agg(ctx, &aggnonce, pubnonces, 3) == 1);
    CHECK(secp521r1_musig_aggnonce_serialize(ctx, aggnonce_ser, &aggnonce) == 1);
    CHECK(secp521r1_musig_aggnonce_parse(ctx, &aggnonce_rt, aggnonce_ser) == 1);

    CHECK(secp521r1_musig_nonce_process(ctx, &session, &aggnonce_rt, msg, &cache) == 1);

    for (i = 0; i < 3; i++) {
        CHECK(secp521r1_musig_partial_sign(ctx, &psig[i], &secnonce[i], &kp[i], &cache, &session) == 1);
        /* Reusing the zeroized secnonce MUST fail! */
        CHECK(secp521r1_musig_partial_sign(ctx, &psig_rt, &secnonce[i], &kp[i], &cache, &session) == 0);

        CHECK(secp521r1_musig_partial_sig_serialize(ctx, psig_ser, &psig[i]) == 1);
        CHECK(secp521r1_musig_partial_sig_parse(ctx, &psig_rt, psig_ser) == 1);
        CHECK(secp521r1_musig_partial_sig_verify(ctx, &psig_rt, &pubnonce[i], &pk[i], &cache, &session) == 1);

        /* Corrupted partial sig fails verification */
        psig_ser[65] ^= 0x01;
        CHECK(secp521r1_musig_partial_sig_parse(ctx, &psig_rt, psig_ser) == 1);
        CHECK(secp521r1_musig_partial_sig_verify(ctx, &psig_rt, &pubnonce[i], &pk[i], &cache, &session) == 0);
        psigs[i] = &psig[i];
    }

    CHECK(secp521r1_musig_partial_sig_agg(ctx, final_sig, &session, psigs, 3) == 1);
    /* Final aggregated signature must verify as a standard BIP-340-analog Schnorr signature! */
    CHECK(secp521r1_schnorrsig_verify(ctx, final_sig, msg, 64, &final_xpk) == 1);

    printf("[PASS] MuSig2 (BIP-327 analog)\n");
}
#endif

#ifdef ENABLE_MODULE_SILENTPAYMENTS
static void test_silentpayments(const secp521r1_context *ctx) {
    unsigned char in_sk[2][66], scan_sk[66], spend_sk[66], decoy_sk[66];
    unsigned char label_tweak0[66], label_tweak7[66], outpoint[36];
    secp521r1_pubkey in_pk[2], scan_pk, spend_pk, lbl_spend7, lbl_pt0, lbl_pt7, shared_secret;
    secp521r1_xonly_pubkey out_buf[2], decoy_xpk, expected_xpk;
    secp521r1_xonly_pubkey *out_ptrs[2];
    secp521r1_silentpayments_recipient recip[2];
    const secp521r1_silentpayments_recipient *recip_ptrs[2];
    const unsigned char *seckey_ptrs[2];
    const secp521r1_pubkey *in_pk_ptrs[2];
    const secp521r1_pubkey *label_ptrs[2];
    const secp521r1_xonly_pubkey *tx_outputs[3];
    size_t found_idx[4], n_found = 4;
    uint32_t found_k[4];
    int found_lbl[4];
    size_t m;

    fill_seckey(ctx, in_sk[0]);
    fill_seckey(ctx, in_sk[1]);
    fill_seckey(ctx, scan_sk);
    fill_seckey(ctx, spend_sk);
    fill_seckey(ctx, decoy_sk);
    fill_random(outpoint, sizeof(outpoint));

    CHECK(secp521r1_ec_pubkey_create(ctx, &in_pk[0], in_sk[0]) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &in_pk[1], in_sk[1]) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &scan_pk, scan_sk) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &spend_pk, spend_sk) == 1);
    {
        secp521r1_pubkey dpk;
        CHECK(secp521r1_ec_pubkey_create(ctx, &dpk, decoy_sk) == 1);
        CHECK(secp521r1_xonly_pubkey_from_pubkey(ctx, &decoy_xpk, NULL, &dpk) == 1);
    }

    /* Create two labels (0 and 7); send k=0 unlabeled and k=1 to label 7. */
    CHECK(secp521r1_silentpayments_recipient_create_label_tweak(ctx, label_tweak0, scan_sk, 0) == 1);
    CHECK(secp521r1_silentpayments_recipient_create_label_tweak(ctx, label_tweak7, scan_sk, 7) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &lbl_pt0, label_tweak0) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &lbl_pt7, label_tweak7) == 1);
    CHECK(secp521r1_silentpayments_recipient_create_labeled_spend_pubkey(ctx, &lbl_spend7, &spend_pk, label_tweak7) == 1);

    recip[0].scan_pubkey = scan_pk;
    recip[0].spend_pubkey = spend_pk;
    recip[0].index = 0;
    recip[1].scan_pubkey = scan_pk;
    recip[1].spend_pubkey = lbl_spend7;
    recip[1].index = 1;

    recip_ptrs[0] = &recip[0];
    recip_ptrs[1] = &recip[1];
    out_ptrs[0] = &out_buf[0];
    out_ptrs[1] = &out_buf[1];
    seckey_ptrs[0] = in_sk[0];
    seckey_ptrs[1] = in_sk[1];
    in_pk_ptrs[0] = &in_pk[0];
    in_pk_ptrs[1] = &in_pk[1];

    CHECK(secp521r1_silentpayments_sender_create_outputs(
        ctx, out_ptrs, recip_ptrs, 2, outpoint, sizeof(outpoint), seckey_ptrs, 2) == 1);

    /* Recipient derives shared secret and scans [decoy, out_buf[1], out_buf[0]]. */
    CHECK(secp521r1_silentpayments_recipient_create_shared_secret(
        ctx, &shared_secret, scan_sk, in_pk_ptrs, 2, outpoint, sizeof(outpoint)) == 1);

    /* Direct output pubkey derivation check for k=0. */
    CHECK(secp521r1_silentpayments_recipient_create_output_pubkey(
        ctx, &expected_xpk, &shared_secret, &spend_pk, 0) == 1);
    CHECK(secp521r1_xonly_pubkey_cmp(ctx, &expected_xpk, &out_buf[0]) == 0);

    tx_outputs[0] = &decoy_xpk;
    tx_outputs[1] = &out_buf[1];
    tx_outputs[2] = &out_buf[0];
    label_ptrs[0] = &lbl_pt0;
    label_ptrs[1] = &lbl_pt7;

    CHECK(secp521r1_silentpayments_recipient_scan_outputs(
        ctx, found_idx, found_k, found_lbl, &n_found,
        tx_outputs, 3, &shared_secret, &spend_pk, label_ptrs, 2) == 1);

    CHECK(n_found == 2);
    CHECK(found_idx[0] == 2 && found_k[0] == 0 && found_lbl[0] == -1);
    CHECK(found_idx[1] == 1 && found_k[1] == 1 && found_lbl[1] == 1);

    /* Derive spending secret keys and prove ownership with Schnorr signatures! */
    for (m = 0; m < n_found; m++) {
        unsigned char out_sk[66], msg[64], sig[132];
        const unsigned char *ltw = (found_lbl[m] == 1) ? label_tweak7 : NULL;
        secp521r1_keypair kp;
        secp521r1_xonly_pubkey derived_xpk;

        CHECK(secp521r1_silentpayments_recipient_create_spend_seckey(
            ctx, out_sk, &shared_secret, spend_sk, ltw, found_k[m]) == 1);
        CHECK(secp521r1_keypair_create(ctx, &kp, out_sk) == 1);
        CHECK(secp521r1_keypair_xonly_pub(ctx, &derived_xpk, NULL, &kp) == 1);
        CHECK(secp521r1_xonly_pubkey_cmp(ctx, &derived_xpk, tx_outputs[found_idx[m]]) == 0);

#ifdef ENABLE_MODULE_SCHNORRSIG
        fill_random(msg, 64);
        CHECK(secp521r1_schnorrsig_sign64(ctx, sig, msg, &kp, NULL) == 1);
        CHECK(secp521r1_schnorrsig_verify(ctx, sig, msg, 64, tx_outputs[found_idx[m]]) == 1);
#endif
    }

    printf("[PASS] Silent Payments (BIP-352 analog)\n");
}
#endif

#ifdef ENABLE_MODULE_ELLSWIFT
static void test_ellswift(const secp521r1_context *ctx) {
    unsigned char ska[66], skb[66], auxa[64], auxb[64], rnd[64];
    unsigned char ell_a[132], ell_b[132], ell_enc[132];
    unsigned char sec_a[64], sec_b[64];
    secp521r1_pubkey pka, pkb, dec_a, dec_b, dec_enc;
    int i, saw_high_bits = 0;

    fill_seckey(ctx, ska);
    fill_seckey(ctx, skb);
    fill_random(auxa, 64);
    fill_random(auxb, 64);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pka, ska) == 1);
    CHECK(secp521r1_ec_pubkey_create(ctx, &pkb, skb) == 1);

    CHECK(secp521r1_ellswift_create(ctx, ell_a, ska, auxa) == 1);
    CHECK(secp521r1_ellswift_create(ctx, ell_b, skb, auxb) == 1);

    CHECK(secp521r1_ellswift_decode(ctx, &dec_a, ell_a) == 1);
    CHECK(secp521r1_ellswift_decode(ctx, &dec_b, ell_b) == 1);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pka, &dec_a) == 0);
    CHECK(secp521r1_ec_pubkey_cmp(ctx, &pkb, &dec_b) == 0);

    /* XDH symmetry between party 0 and party 1 */
    CHECK(secp521r1_ellswift_xdh(ctx, sec_a, ell_a, ell_b, ska, 0, NULL, NULL) == 1);
    CHECK(secp521r1_ellswift_xdh(ctx, sec_b, ell_a, ell_b, skb, 1, NULL, NULL) == 1);
    CHECK(memcmp(sec_a, sec_b, 64) == 0);

    /* Encode arbitrary pubkeys and check uniformity of top 7 bits of u and t */
    for (i = 0; i < 8; i++) {
        fill_random(rnd, 64);
        CHECK(secp521r1_ellswift_encode(ctx, ell_enc, &pka, rnd) == 1);
        CHECK(secp521r1_ellswift_decode(ctx, &dec_enc, ell_enc) == 1);
        CHECK(secp521r1_ec_pubkey_cmp(ctx, &pka, &dec_enc) == 0);
        if ((ell_enc[0] & 0xfe) != 0 && (ell_enc[66] & 0xfe) != 0) {
            saw_high_bits = 1;
        }
    }
    CHECK(saw_high_bits == 1);

    printf("[PASS] ElligatorSwift (SWU-sum / BIP-324 analog)\n");
}
#endif

#ifdef ENABLE_MODULE_BIP32
static void test_bip32(const secp521r1_context *ctx) {
    static const unsigned char seed[16] = {
        0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07,
        0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f
    };
    secp521r1_bip32_xprv m, h, c_priv, alias_priv;
    secp521r1_bip32_xpub h_pub, c_pub, c_priv_pub, alias_pub;
    uint32_t norm_path[3] = { 0U, 42U, 7U };
    uint32_t mixed_path[2] = { 1U, SECP521R1_BIP32_HARDENED_OFFSET + 3U };
    unsigned char ser1[67], ser2[67];
    size_t len1 = sizeof(ser1), len2 = sizeof(ser2);

    CHECK(secp521r1_bip32_master(ctx, &m, seed, sizeof(seed)) == 1);
    CHECK(m.depth == 0 && m.child_num == 0);

    /* Hardened derivation succeeds on xprv, rejected on xpub. */
    CHECK(secp521r1_bip32_ckd_priv(ctx, &h, &m, SECP521R1_BIP32_HARDENED_OFFSET + 84U) == 1);
    CHECK(h.depth == 1 && h.child_num == SECP521R1_BIP32_HARDENED_OFFSET + 84U);
    CHECK(secp521r1_bip32_neuter(ctx, &h_pub, &h) == 1);
    CHECK(secp521r1_bip32_ckd_pub(ctx, &c_pub, &h_pub, SECP521R1_BIP32_HARDENED_OFFSET) == 0);
    CHECK(secp521r1_bip32_derive_path_pub(ctx, &c_pub, &h_pub, mixed_path, 2) == 0);

    /* Multi-level normal path: neuter(derive_priv(h, path)) == derive_pub(neuter(h), path). */
    CHECK(secp521r1_bip32_derive_path_priv(ctx, &c_priv, &h, norm_path, 3) == 1);
    CHECK(secp521r1_bip32_derive_path_pub(ctx, &c_pub, &h_pub, norm_path, 3) == 1);
    CHECK(secp521r1_bip32_neuter(ctx, &c_priv_pub, &c_priv) == 1);
    CHECK(c_priv.depth == 4 && c_pub.depth == 4);
    CHECK(memcmp(c_priv.chain_code, c_pub.chain_code, 64) == 0);
    CHECK(memcmp(c_priv.parent_fp, c_pub.parent_fp, 4) == 0);
    CHECK(secp521r1_ec_pubkey_serialize(ctx, ser1, &len1, &c_priv_pub.pubkey, SECP521R1_EC_COMPRESSED) == 1);
    CHECK(secp521r1_ec_pubkey_serialize(ctx, ser2, &len2, &c_pub.pubkey, SECP521R1_EC_COMPRESSED) == 1);
    CHECK(len1 == 67 && len2 == 67 && memcmp(ser1, ser2, 67) == 0);

    /* In-place aliasing (out == parent) must match non-aliased output. */
    alias_priv = h;
    alias_pub = h_pub;
    CHECK(secp521r1_bip32_ckd_priv(ctx, &alias_priv, &alias_priv, 0U) == 1);
    CHECK(secp521r1_bip32_ckd_pub(ctx, &alias_pub, &alias_pub, 0U) == 1);
    CHECK(memcmp(alias_priv.chain_code, alias_pub.chain_code, 64) == 0);

    /* Base58Check contract vectors (empty, leading zeros, invalid chars, checksum tamper, bounds). */
    {
        static const unsigned char lead_zeros[3] = { 0x00, 0x00, 0x01 };
        static const char *const bad_b58[5] = {
            "",
            "3QJmni",  /* 1-char checksum corruption of "3QJmnh" */
            "3QJmn0",  /* invalid char '0' */
            "3QJmnO",  /* invalid char 'O' */
            "11BwW2Il" /* invalid chars 'I', 'l' */
        };
        char enc[SECP521R1_BIP32_BASE58_MAX_LEN];
        unsigned char dec[SECP521R1_BASE58CHECK_MAX_PAYLOAD];
        unsigned char oversized[SECP521R1_BASE58CHECK_MAX_PAYLOAD + 1U];
        size_t enc_len, dec_len, k;

        enc_len = sizeof(enc);
        CHECK(secp521r1_base58check_encode(enc, &enc_len, NULL, 0U) == 1);
        CHECK(enc_len == 6U && strcmp(enc, "3QJmnh") == 0);
        dec_len = sizeof(dec);
        CHECK(secp521r1_base58check_decode(dec, &dec_len, enc) == 1);
        CHECK(dec_len == 0U);

        enc_len = sizeof(enc);
        CHECK(secp521r1_base58check_encode(enc, &enc_len, lead_zeros, sizeof(lead_zeros)) == 1);
        CHECK(enc_len == 8U && strcmp(enc, "11BwW2qR") == 0);
        dec_len = sizeof(dec);
        CHECK(secp521r1_base58check_decode(dec, &dec_len, enc) == 1);
        CHECK(dec_len == sizeof(lead_zeros) && memcmp(dec, lead_zeros, sizeof(lead_zeros)) == 0);

        /* Output buffer too small on encode and decode, and payload > 256 rejected. */
        enc_len = 8U;
        CHECK(secp521r1_base58check_encode(enc, &enc_len, lead_zeros, sizeof(lead_zeros)) == 0);
        dec_len = 2U;
        CHECK(secp521r1_base58check_decode(dec, &dec_len, "11BwW2qR") == 0);
        memset(oversized, 0xaa, sizeof(oversized));
        enc_len = sizeof(enc);
        CHECK(secp521r1_base58check_encode(enc, &enc_len, oversized, sizeof(oversized)) == 0);

        for (k = 0; k < sizeof(bad_b58) / sizeof(bad_b58[0]); k++) {
            dec_len = sizeof(dec);
            CHECK(secp521r1_base58check_decode(dec, &dec_len, bad_b58[k]) == 0);
        }
    }

    /* BIP-32 xprv5/xpub5/tprv5/tpub5 serialization, parsing, cross-type & metadata checks. */
    {
        static const uint32_t prv_vers[2] = {
            SECP521R1_BIP32_VERSION_MAINNET_PRV,
            SECP521R1_BIP32_VERSION_TESTNET_PRV
        };
        static const uint32_t pub_vers[2] = {
            SECP521R1_BIP32_VERSION_MAINNET_PUB,
            SECP521R1_BIP32_VERSION_TESTNET_PUB
        };
        static const char *const prv_pfx[2] = { "xprv5", "tprv5" };
        static const char *const pub_pfx[2] = { "xpub5", "tpub5" };
        const secp521r1_bip32_xprv *sample_prvs[2];
        char s_prv[SECP521R1_BIP32_BASE58_MAX_LEN];
        char s_pub[SECP521R1_BIP32_BASE58_MAX_LEN];
        secp521r1_bip32_xprv p_prv;
        secp521r1_bip32_xpub orig_pub, p_pub, neut_p_prv;
        uint32_t ver_out = 0;
        size_t s_len, n_idx, k_idx;

        sample_prvs[0] = &m;
        sample_prvs[1] = &c_priv;

        for (k_idx = 0; k_idx < 2; k_idx++) {
            CHECK(secp521r1_bip32_neuter(ctx, &orig_pub, sample_prvs[k_idx]) == 1);
            for (n_idx = 0; n_idx < 2; n_idx++) {
                s_len = sizeof(s_prv);
                CHECK(secp521r1_bip32_xprv_serialize(ctx, s_prv, &s_len, sample_prvs[k_idx], prv_vers[n_idx]) == 1);
                CHECK(s_len == 202U && memcmp(s_prv, prv_pfx[n_idx], 5U) == 0);

                s_len = sizeof(s_pub);
                CHECK(secp521r1_bip32_xpub_serialize(ctx, s_pub, &s_len, &orig_pub, pub_vers[n_idx]) == 1);
                CHECK(s_len == 202U && memcmp(s_pub, pub_pfx[n_idx], 5U) == 0);

                /* Roundtrip xprv and xpub + homomorphism neuter(parse(ser(xprv))) == parse(ser(neuter(xprv))). */
                CHECK(secp521r1_bip32_xprv_parse(ctx, &p_prv, &ver_out, s_prv) == 1);
                CHECK(ver_out == prv_vers[n_idx]);
                CHECK(memcmp(p_prv.key, sample_prvs[k_idx]->key, 66U) == 0);
                CHECK(memcmp(p_prv.chain_code, sample_prvs[k_idx]->chain_code, 64U) == 0);
                CHECK(p_prv.depth == sample_prvs[k_idx]->depth);
                CHECK(memcmp(p_prv.parent_fp, sample_prvs[k_idx]->parent_fp, 4U) == 0);
                CHECK(p_prv.child_num == sample_prvs[k_idx]->child_num);

                CHECK(secp521r1_bip32_xpub_parse(ctx, &p_pub, &ver_out, s_pub) == 1);
                CHECK(ver_out == pub_vers[n_idx]);
                CHECK(secp521r1_bip32_neuter(ctx, &neut_p_prv, &p_prv) == 1);
                CHECK(secp521r1_ec_pubkey_cmp(ctx, &neut_p_prv.pubkey, &p_pub.pubkey) == 0);
                CHECK(memcmp(neut_p_prv.chain_code, p_pub.chain_code, 64U) == 0);
                CHECK(neut_p_prv.depth == p_pub.depth && neut_p_prv.child_num == p_pub.child_num);

                /* Cross-type rejection: xpub5 rejected by xprv_parse and xprv5 rejected by xpub_parse. */
                CHECK(secp521r1_bip32_xprv_parse(ctx, &p_prv, NULL, s_pub) == 0);
                CHECK(secp521r1_bip32_xpub_parse(ctx, &p_pub, NULL, s_prv) == 0);
            }
        }

        /* Corrupted checksum rejected on parse. */
        s_prv[201] = (s_prv[201] == '1') ? '2' : '1';
        CHECK(secp521r1_bip32_xprv_parse(ctx, &p_prv, NULL, s_prv) == 0);
        s_pub[201] = (s_pub[201] == '1') ? '2' : '1';
        CHECK(secp521r1_bip32_xpub_parse(ctx, &p_pub, NULL, s_pub) == 0);

        /* Depth-0 non-zero parent_fp / child_num rejected on both serialize and parse. */
        {
            secp521r1_bip32_xprv bad_m = m;
            unsigned char bad_raw[SECP521R1_BIP32_SERIALIZED_LEN];
            char bad_b58[SECP521R1_BIP32_BASE58_MAX_LEN];
            size_t bad_len;

            bad_m.parent_fp[0] = 0x01U;
            s_len = sizeof(s_prv);
            CHECK(secp521r1_bip32_xprv_serialize(ctx, s_prv, &s_len, &bad_m, SECP521R1_BIP32_VERSION_MAINNET_PRV) == 0);
            bad_m = m;
            bad_m.child_num = 1U;
            s_len = sizeof(s_prv);
            CHECK(secp521r1_bip32_xprv_serialize(ctx, s_prv, &s_len, &bad_m, SECP521R1_BIP32_VERSION_MAINNET_PRV) == 0);

            /* Construct a valid-checksum Base58Check payload with depth=0, child_num=1 to hit parse metadata guard. */
            s_len = sizeof(s_prv);
            CHECK(secp521r1_bip32_xprv_serialize(ctx, s_prv, &s_len, &m, SECP521R1_BIP32_VERSION_MAINNET_PRV) == 1);
            bad_len = sizeof(bad_raw);
            CHECK(secp521r1_base58check_decode(bad_raw, &bad_len, s_prv) == 1 && bad_len == SECP521R1_BIP32_SERIALIZED_LEN);
            bad_raw[12] = 0x01U;
            s_len = sizeof(bad_b58);
            CHECK(secp521r1_base58check_encode(bad_b58, &s_len, bad_raw, sizeof(bad_raw)) == 1);
            CHECK(secp521r1_bip32_xprv_parse(ctx, &p_prv, NULL, bad_b58) == 0);
        }
    }

    printf("[PASS] BIP-32 over P-521 (master, hardened, homomorphic paths, aliasing, Base58Check xprv5/xpub5)\n");
}
#endif

#ifdef ENABLE_MODULE_P2MR
static void test_p2mr(const secp521r1_context *ctx) {
    static const unsigned char pqc_script[4] = { 0x51, 0x20, 0xde, 0xad };
    static const unsigned char ecc_script[4] = { 0x52, 0x20, 0xbe, 0xef };
    unsigned char h_pqc[32], h_ecc[32], root_ab[32], root_ba[32];
    unsigned char cb[1 + 32];
    size_t cb_len = sizeof(cb);
    uint8_t dec_ver = 0;
    const unsigned char *dec_sibs = NULL;
    size_t dec_num = 0;
    secp521r1_pubkey tw_pt;
    secp521r1_p2mr_tripwire_state st;
    unsigned char fake_d[66];

    CHECK(secp521r1_p2mr_leaf_hash(ctx, h_pqc, SECP521R1_P2MR_LEAF_VER_PQC, pqc_script, sizeof(pqc_script)) == 1);
    CHECK(secp521r1_p2mr_leaf_hash(ctx, h_ecc, SECP521R1_P2MR_LEAF_VER_ECC, ecc_script, sizeof(ecc_script)) == 1);
    CHECK(secp521r1_p2mr_branch_hash(ctx, root_ab, h_pqc, h_ecc) == 1);
    CHECK(secp521r1_p2mr_branch_hash(ctx, root_ba, h_ecc, h_pqc) == 1);
    CHECK(memcmp(root_ab, root_ba, 32) == 0);

    /* Merkle inclusion & tamper rejection */
    CHECK(secp521r1_p2mr_verify_merkle_proof(ctx, SECP521R1_P2MR_LEAF_VER_PQC, pqc_script, sizeof(pqc_script), h_ecc, 1, root_ab) == 1);
    CHECK(secp521r1_p2mr_verify_merkle_proof(ctx, SECP521R1_P2MR_LEAF_VER_ECC, ecc_script, sizeof(ecc_script), h_pqc, 1, root_ab) == 1);
    CHECK(secp521r1_p2mr_verify_merkle_proof(ctx, SECP521R1_P2MR_LEAF_VER_ECC, pqc_script, sizeof(pqc_script), h_ecc, 1, root_ab) == 0);

    /* Keyless BIP-360 control block roundtrip & invalid parity/length rejection */
    CHECK(secp521r1_p2mr_encode_control_block(cb, &cb_len, SECP521R1_P2MR_LEAF_VER_PQC, h_ecc, 1) == 1);
    CHECK(cb_len == 33 && (cb[0] & 1U) == 1U);
    CHECK(secp521r1_p2mr_decode_control_block(&dec_ver, &dec_sibs, &dec_num, cb, cb_len) == 1);
    CHECK(dec_ver == SECP521R1_P2MR_LEAF_VER_PQC && dec_num == 1 && memcmp(dec_sibs, h_ecc, 32) == 0);
    cb[0] &= (unsigned char)~1U;
    CHECK(secp521r1_p2mr_decode_control_block(&dec_ver, &dec_sibs, &dec_num, cb, cb_len) == 0);
    CHECK(secp521r1_p2mr_encode_control_block(cb, &cb_len, 0xc3U, h_ecc, 1) == 0);

    /* NUMS Tripwire point & state machine */
    CHECK(secp521r1_p2mr_tripwire_point(ctx, &tw_pt) == 1);
    memset(fake_d, 0, sizeof(fake_d));
    fake_d[65] = 1;
    CHECK(secp521r1_p2mr_tripwire_valid_witness(ctx, fake_d) == 0);

    secp521r1_p2mr_tripwire_init(&st, 100);
    CHECK(secp521r1_p2mr_leaf_allowed(&st, 500, SECP521R1_P2MR_LEAF_VER_PQC) == 1);
    CHECK(secp521r1_p2mr_leaf_allowed(&st, 500, SECP521R1_P2MR_LEAF_VER_ECC) == 1);
    CHECK(secp521r1_p2mr_leaf_allowed(&st, 500, 0xc0U) == 0);
    CHECK(secp521r1_p2mr_tripwire_step_block(ctx, &st, 500, fake_d) == 1);
    CHECK(st.triggered == 0);

    /* Simulate activated trigger state to verify delay boundary & unconditional PQC spendability */
    st.triggered = 1;
    st.has_trigger_height = 1;
    st.trigger_height = 1000;
    CHECK(secp521r1_p2mr_leaf_allowed(&st, 1099, SECP521R1_P2MR_LEAF_VER_ECC) == 1);
    CHECK(secp521r1_p2mr_leaf_allowed(&st, 1100, SECP521R1_P2MR_LEAF_VER_ECC) == 0);
    CHECK(secp521r1_p2mr_leaf_allowed(&st, 1100, SECP521R1_P2MR_LEAF_VER_PQC) == 1);
    CHECK(secp521r1_p2mr_tripwire_step_block(ctx, &st, 2000, NULL) == 1);
    CHECK(st.triggered == 1 && st.trigger_height == 1000);

    /* BIP-350 Bech32m official valid & invalid vectors. */
    {
        static const char *const valid_b32m[7] = {
            "A1LQFN3A",
            "a1lqfn3a",
            "an83characterlonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11sg7hg6",
            "abcdef1l7aum6echk45nj3s0wdvt2fg8x9yrzpqzd3ryx",
            "11llllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllllludsr8",
            "split1checkupstagehandshakeupstreamerranterredcaperredlc445v",
            "?1v759aa"
        };
        static const char *const invalid_b32m[17] = {
            "",
            "\x20" "1xj0phk",
            "\x7f" "1g6xzxy",
            "\x80" "1vctc34",
            "an84characterslonghumanreadablepartthatcontainsthetheexcludedcharactersbioandnumber11d6pts4",
            "qyrz8wqd2c9m",
            "1qyrz8wqd2c9m",
            "y1b0jsk6g",
            "lt1igcx5c0",
            "in1muywd",
            "mm1crxm3i",
            "au1s5cgom",
            "M1VUXWEZ",
            "16plkw9",
            "1p2gdwpf",
            "A1lqfn3a",  /* mixed case */
            "A12UEL5L"   /* Bech32 v1 constant (0x01) must fail Bech32m */
        };
        char hrp_buf[84];
        unsigned char d5[90];
        char reenc[128];
        size_t i, j, hrp_len, d5_len, reenc_len;

        for (i = 0; i < sizeof(valid_b32m) / sizeof(valid_b32m[0]); i++) {
            hrp_len = sizeof(hrp_buf);
            d5_len = sizeof(d5);
            CHECK(secp521r1_bech32m_decode(hrp_buf, &hrp_len, d5, &d5_len, valid_b32m[i]) == 1);
            reenc_len = sizeof(reenc);
            CHECK(secp521r1_bech32m_encode(reenc, &reenc_len, hrp_buf, d5, d5_len) == 1);
            CHECK(reenc_len == strlen(valid_b32m[i]));
            for (j = 0; j < reenc_len; j++) {
                unsigned char c = (unsigned char)valid_b32m[i][j];
                char exp_c = (char)((c >= 'A' && c <= 'Z') ? (unsigned char)(c + 32U) : c);
                CHECK(reenc[j] == exp_c);
            }
        }

        for (i = 0; i < sizeof(invalid_b32m) / sizeof(invalid_b32m[0]); i++) {
            hrp_len = sizeof(hrp_buf);
            d5_len = sizeof(d5);
            CHECK(secp521r1_bech32m_decode(hrp_buf, &hrp_len, d5, &d5_len, invalid_b32m[i]) == 0);
        }

        /* 1-char checksum flip and invalid encode inputs must fail. */
        {
            char flipped[128];
            unsigned char bad_d5[1] = { 32U };
            strcpy(flipped, valid_b32m[3]);
            flipped[strlen(flipped) - 1U] = (flipped[strlen(flipped) - 1U] == 'q') ? 'p' : 'q';
            hrp_len = sizeof(hrp_buf);
            d5_len = sizeof(d5);
            CHECK(secp521r1_bech32m_decode(hrp_buf, &hrp_len, d5, &d5_len, flipped) == 0);

            reenc_len = sizeof(reenc);
            CHECK(secp521r1_bech32m_encode(reenc, &reenc_len, "BC", d5, 0U) == 0);
            reenc_len = sizeof(reenc);
            CHECK(secp521r1_bech32m_encode(reenc, &reenc_len, "bc", bad_d5, 1U) == 0);
        }
    }

    /* BIP-360 P2MR witness-v2 address encode/decode contract (bc1z / tb1z / bcrt1z). */
    {
        static const char *const hrps[3] = { "bc", "tb", "bcrt" };
        static const char *const pfxs[3] = { "bc1z", "tb1z", "bcrt1z" };
        static const size_t exp_lens[3] = { 62U, 62U, 64U };
        char addr[SECP521R1_P2MR_ADDRESS_MAX_LEN];
        char addr_upper[SECP521R1_P2MR_ADDRESS_MAX_LEN];
        unsigned char dec_root[32];
        size_t addr_len, i, j;

        for (i = 0; i < 3; i++) {
            addr_len = sizeof(addr);
            CHECK(secp521r1_p2mr_address_encode(addr, &addr_len, hrps[i], root_ab) == 1);
            CHECK(addr_len == exp_lens[i]);
            CHECK(memcmp(addr, pfxs[i], strlen(pfxs[i])) == 0);
            CHECK(secp521r1_p2mr_address_decode(dec_root, hrps[i], addr) == 1);
            CHECK(memcmp(dec_root, root_ab, 32U) == 0);

            /* Uppercase decode accepted. */
            for (j = 0; j <= addr_len; j++) {
                unsigned char c = (unsigned char)addr[j];
                addr_upper[j] = (char)((c >= 'a' && c <= 'z') ? (unsigned char)(c - 32U) : c);
            }
            CHECK(secp521r1_p2mr_address_decode(dec_root, hrps[i], addr_upper) == 1);
            CHECK(memcmp(dec_root, root_ab, 32U) == 0);

            /* Wrong expected HRP rejected. */
            CHECK(secp521r1_p2mr_address_decode(dec_root, hrps[(i + 1U) % 3U], addr) == 0);
        }

        /* 1-char corruption rejected. */
        addr_len = sizeof(addr);
        CHECK(secp521r1_p2mr_address_encode(addr, &addr_len, "bc", root_ab) == 1);
        addr[addr_len - 1U] = (addr[addr_len - 1U] == 'q') ? 'p' : 'q';
        CHECK(secp521r1_p2mr_address_decode(dec_root, "bc", addr) == 0);

        /* Valid BIP-350 witness v1 (bc1p) address rejected by witness-v2 guard. */
        CHECK(secp521r1_p2mr_address_decode(
            dec_root, "bc", "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0") == 0);

        /* Valid Bech32m witness-v2 string with non-zero 4-bit padding rejected by strict 5->8 guard. */
        {
            unsigned char bad_pad_d5[53];
            char bad_pad_addr[SECP521R1_P2MR_ADDRESS_MAX_LEN];
            size_t bad_len = sizeof(bad_pad_addr);
            memset(bad_pad_d5, 0, sizeof(bad_pad_d5));
            bad_pad_d5[0] = (unsigned char)SECP521R1_P2MR_WITNESS_VERSION;
            bad_pad_d5[52] = 1U; /* non-zero padding bit */
            CHECK(secp521r1_bech32m_encode(bad_pad_addr, &bad_len, "bc", bad_pad_d5, 53U) == 1);
            CHECK(secp521r1_p2mr_address_decode(dec_root, "bc", bad_pad_addr) == 0);
        }

        /* Valid 91-char Bech32m string (31-char HRP + 60) rejected by 90-char BIP-350 limit. */
        {
            static const char hrp31[32] = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
            unsigned char d5_53[53];
            char addr91[92];
            size_t len91 = sizeof(addr91);
            memset(d5_53, 0, sizeof(d5_53));
            d5_53[0] = (unsigned char)SECP521R1_P2MR_WITNESS_VERSION;
            CHECK(secp521r1_bech32m_encode(addr91, &len91, hrp31, d5_53, 53U) == 1 && len91 == 91U);
            CHECK(secp521r1_p2mr_address_encode(addr, &addr_len, hrp31, root_ab) == 0);
            CHECK(secp521r1_p2mr_address_decode(dec_root, "bc", addr91) == 0);
            CHECK(secp521r1_p2mr_address_decode(dec_root, hrp31, addr91) == 0);
        }
    }

    printf("[PASS] P2MR script trees, control blocks, Tripwire, and Bech32m bc1z addresses\n");
}
#endif

#ifdef ENABLE_MODULE_SHRINCS
static void test_shrincs_and_hybrid(const secp521r1_context *ctx) {
    static const unsigned char sha256_abc_exp[32] = {
        0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
        0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
        0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad
    };
    unsigned char h32[32];
    unsigned char seed[48], sk[82], pk[48], pk2[48];
    unsigned char sig[SECP521R1_SHRINCS_SL_SIG_SIZE];
    unsigned char sig_sl[SECP521R1_SHRINCS_SL_SIG_SIZE];
    size_t sig_len, sl_len;
    static const unsigned char msg[] = "SHRINCS C99 contract test";
    static const unsigned char ctx_tag[] = "btc-p2mr";
    secp521r1_shrincs_signer_state st;
    size_t i;

    CHECK(secp521r1_sha256_hash(h32, (const unsigned char *)"abc", 3) == 1);
    CHECK(memcmp(h32, sha256_abc_exp, 32) == 0);

    for (i = 0; i < 48; i++) seed[i] = (unsigned char)i;
    CHECK(secp521r1_shrincs_keygen(sk, pk, seed, SECP521R1_SHRINCS_SHAPE_UNBALANCED, 2) == 1);
    CHECK(secp521r1_shrincs_pubkey_from_seckey(pk2, sk) == 1);
    CHECK(memcmp(pk, pk2, 48) == 0);

    /* UXMSS depth 2 has 3 stateful leaves (ctr = 0, 1, 2), then falls back to 5777B stateless. */
    CHECK(secp521r1_shrincs_signer_init(&st, SECP521R1_SHRINCS_SHAPE_UNBALANCED, 2) == 1);
    sig_len = sizeof(sig);
    CHECK(secp521r1_shrincs_signer_sign(&st, sig, &sig_len, msg, sizeof(msg) - 1, ctx_tag, sizeof(ctx_tag) - 1, sk, NULL) == 1);
    CHECK(sig_len == SECP521R1_SHRINCS_SF_SIG_MIN && st.next_ctr == 1);
    CHECK(secp521r1_shrincs_verify(msg, sizeof(msg) - 1, sig, sig_len, ctx_tag, sizeof(ctx_tag) - 1, pk) == 1);

    /* Tamper, wrong context, wrong message must fail */
    sig[sig_len - 1] ^= 1U;
    CHECK(secp521r1_shrincs_verify(msg, sizeof(msg) - 1, sig, sig_len, ctx_tag, sizeof(ctx_tag) - 1, pk) == 0);
    sig[sig_len - 1] ^= 1U;
    CHECK(secp521r1_shrincs_verify(msg, sizeof(msg) - 1, sig, sig_len, (const unsigned char *)"bad", 3, pk) == 0);

    /* Marking state lost forces irreversible stateless 5777-byte fallback */
    secp521r1_shrincs_signer_mark_lost(&st);
    sl_len = sizeof(sig_sl);
    CHECK(secp521r1_shrincs_signer_sign(&st, sig_sl, &sl_len, msg, sizeof(msg) - 1, ctx_tag, sizeof(ctx_tag) - 1, sk, NULL) == 1);
    CHECK(sl_len == SECP521R1_SHRINCS_SL_SIG_SIZE);
    CHECK(secp521r1_shrincs_verify(msg, sizeof(msg) - 1, sig_sl, sl_len, ctx_tag, sizeof(ctx_tag) - 1, pk) == 1);

    /* Hybrid SHRINCS + P-521 PQC leaf verification */
    {
        unsigned char p521_sk[66], p521_sig[132];
        unsigned char combined_msg[64];
        size_t cm_len = (sizeof(ctx_tag) - 1) + (sizeof(msg) - 1);
        secp521r1_keypair kp;
        secp521r1_xonly_pubkey xpk;

        fill_seckey(ctx, p521_sk);
        CHECK(secp521r1_keypair_create(ctx, &kp, p521_sk) == 1);
        CHECK(secp521r1_keypair_xonly_pub(ctx, &xpk, NULL, &kp) == 1);
        memcpy(combined_msg, ctx_tag, sizeof(ctx_tag) - 1);
        memcpy(combined_msg + (sizeof(ctx_tag) - 1), msg, sizeof(msg) - 1);
        CHECK(secp521r1_schnorrsig_sign_custom(ctx, p521_sig, combined_msg, cm_len, &kp, NULL) == 1);

        CHECK(secp521r1_hybrid_pqc_verify(ctx, pk, &xpk, msg, sizeof(msg) - 1, ctx_tag, sizeof(ctx_tag) - 1, sig, sig_len, p521_sig) == 1);
        CHECK(secp521r1_hybrid_pqc_verify(ctx, pk, &xpk, msg, sizeof(msg) - 1, ctx_tag, sizeof(ctx_tag) - 1, sig_sl, sl_len, p521_sig) == 1);

        /* Corrupting either component alone must reject */
        sig[sig_len - 1] ^= 1U;
        CHECK(secp521r1_hybrid_pqc_verify(ctx, pk, &xpk, msg, sizeof(msg) - 1, ctx_tag, sizeof(ctx_tag) - 1, sig, sig_len, p521_sig) == 0);
        sig[sig_len - 1] ^= 1U;
        p521_sig[131] ^= 1U;
        CHECK(secp521r1_hybrid_pqc_verify(ctx, pk, &xpk, msg, sizeof(msg) - 1, ctx_tag, sizeof(ctx_tag) - 1, sig, sig_len, p521_sig) == 0);
    }

    printf("[PASS] SHRINCS (SHA-256, UXMSS, SLH-DSA fallback, non-reuse) & Hybrid PQC leaf\n");
}
#endif

static void test_illegal_callback_handling(void) {
    secp521r1_context *ctx = secp521r1_context_create(SECP521R1_CONTEXT_NONE);
    unsigned char buf[66];
    memset(buf, 0, sizeof(buf));
    illegal_cb_fired = 0;
    secp521r1_context_set_illegal_callback(ctx, test_illegal_callback, NULL);
    /* Passing invalid flags to serialize should invoke illegal callback and return 0. */
    {
        secp521r1_pubkey pk;
        unsigned char sk[66];
        size_t len = 67;
        unsigned char out[67];
        fill_seckey(ctx, sk);
        CHECK(secp521r1_ec_pubkey_create(ctx, &pk, sk) == 1);
        CHECK(secp521r1_ec_pubkey_serialize(ctx, out, &len, &pk, 0xff) == 0);
        CHECK(illegal_cb_fired == 1);
    }
    secp521r1_context_destroy(ctx);
    printf("[PASS] illegal-argument callback\n");
}

int main(void) {
    secp521r1_context *ctx = secp521r1_context_create(SECP521R1_CONTEXT_SIGN | SECP521R1_CONTEXT_VERIFY);
    unsigned char seed[64];
    CHECK(ctx != NULL);
    fill_random(seed, 64);
    CHECK(secp521r1_context_randomize(ctx, seed) == 1);

    test_context_and_blinding();
    test_keys_serialization_and_tweaks(ctx);
    test_rfc6979_and_ecdsa(ctx);
#ifdef ENABLE_MODULE_ECDH
    test_ecdh(ctx);
#endif
#ifdef ENABLE_MODULE_RECOVERY
    test_recovery(ctx);
#endif
#ifdef ENABLE_MODULE_EXTRAKEYS
    test_extrakeys(ctx);
#endif
#ifdef ENABLE_MODULE_SCHNORRSIG
    test_schnorrsig(ctx);
#endif
#ifdef ENABLE_MODULE_MUSIG
    test_musig(ctx);
#endif
#ifdef ENABLE_MODULE_SILENTPAYMENTS
    test_silentpayments(ctx);
#endif
#ifdef ENABLE_MODULE_ELLSWIFT
    test_ellswift(ctx);
#endif
#ifdef ENABLE_MODULE_BIP32
    test_bip32(ctx);
#endif
#ifdef ENABLE_MODULE_P2MR
    test_p2mr(ctx);
#endif
#ifdef ENABLE_MODULE_SHRINCS
    test_shrincs_and_hybrid(ctx);
#endif
    test_illegal_callback_handling();

    secp521r1_context_destroy(ctx);
    printf("ALL SECP521R1 TESTS PASSED!\n");
    return 0;
}
