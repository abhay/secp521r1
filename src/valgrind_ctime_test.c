/*
 * Deterministic Valgrind constant-time taint test (ctgrind methodology, modeled
 * on Bitcoin Core's libsecp256k1 valgrind_ctime_test.c).
 *
 * Marks secret keys, blinding seeds, nonces, and SHRINCS secret seeds as
 * VALGRIND_MAKE_MEM_UNDEFINED before invoking constant-time library APIs. Any
 * secret-dependent branch or secret-indexed memory access immediately causes
 * Valgrind Memcheck to report an error and exit non-zero.
 */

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
#ifdef ENABLE_MODULE_ELLSWIFT
# include "secp521r1_ellswift.h"
#endif
#ifdef ENABLE_MODULE_BIP32
# include "secp521r1_bip32.h"
#endif
#ifdef ENABLE_MODULE_SHRINCS
# include "secp521r1_shrincs.h"
#endif

#include <valgrind/memcheck.h>

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(__GNUC__) && (__GNUC__ >= 3)
# define CT_EXT __extension__
#else
# define CT_EXT
#endif

#define CT_TAINT(p, len)   ((void)(CT_EXT VALGRIND_MAKE_MEM_UNDEFINED((p), (len))))
#define CT_UNTAINT(p, len) ((void)(CT_EXT VALGRIND_MAKE_MEM_DEFINED((p), (len))))
#define CT_ON_VALGRIND     (CT_EXT RUNNING_ON_VALGRIND)

#define CHECK(cond) do { \
    if (!(cond)) { \
        fprintf(stderr, "valgrind_ctime_test failed at %s:%d: %s\n", __FILE__, __LINE__, #cond); \
        exit(1); \
    } \
} while (0)

static void run_tests(secp521r1_context *ctx, unsigned char key[66]) {
    unsigned char msg64[64];
    unsigned char tweak[66];
    unsigned char key_copy[66];
    secp521r1_pubkey pubkey;
    secp521r1_ecdsa_signature sig;
    int ret;

    memset(msg64, 0xab, sizeof(msg64));
    memset(tweak, 0x33, sizeof(tweak));
    tweak[0] = 0x00;

    /* 1. Context blinding randomization with tainted 64-byte seed. */
    {
        unsigned char seed64[64];
        memset(seed64, 0x42, sizeof(seed64));
        CT_TAINT(seed64, sizeof(seed64));
        ret = secp521r1_context_randomize(ctx, seed64);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
    }

    /* 2. Secret key verification (both valid and invalid tainted keys). */
    CT_TAINT(key, 66);
    ret = secp521r1_ec_seckey_verify(ctx, key);
    CT_UNTAINT(&ret, sizeof(ret));
    CHECK(ret == 1);

    {
        unsigned char bad_key[66];
        memset(bad_key, 0xff, sizeof(bad_key));
        CT_TAINT(bad_key, sizeof(bad_key));
        ret = secp521r1_ec_seckey_verify(ctx, bad_key);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 0);
    }

    /* 3. Public key creation (blinded constant-time 8-tooth signed comb). */
    CT_TAINT(key, 66);
    ret = secp521r1_ec_pubkey_create(ctx, &pubkey, key);
    CT_UNTAINT(&ret, sizeof(ret));
    CT_UNTAINT(&pubkey, sizeof(pubkey));
    CHECK(ret == 1);

    /* 4. Secret key negate, tweak_add, and tweak_mul (tainted key + tweak). */
    memcpy(key_copy, key, 66);
    CT_TAINT(key_copy, 66);
    ret = secp521r1_ec_seckey_negate(ctx, key_copy);
    CT_UNTAINT(&ret, sizeof(ret));
    CHECK(ret == 1);

    memcpy(key_copy, key, 66);
    CT_TAINT(key_copy, 66);
    CT_TAINT(tweak, 66);
    ret = secp521r1_ec_seckey_tweak_add(ctx, key_copy, tweak);
    CT_UNTAINT(&ret, sizeof(ret));
    CHECK(ret == 1);

    memcpy(key_copy, key, 66);
    CT_TAINT(key_copy, 66);
    CT_TAINT(tweak, 66);
    ret = secp521r1_ec_seckey_tweak_mul(ctx, key_copy, tweak);
    CT_UNTAINT(&ret, sizeof(ret));
    CHECK(ret == 1);
    CT_UNTAINT(tweak, 66);

    /* 5. ECDSA signing (RFC 6979 HMAC-SHA-512 + comb + Fermat scalar_inverse). */
    CT_TAINT(key, 66);
    ret = secp521r1_ecdsa_sign(ctx, &sig, msg64, key, NULL, NULL);
    CT_UNTAINT(&ret, sizeof(ret));
    CT_UNTAINT(&sig, sizeof(sig));
    CHECK(ret == 1);
    CHECK(secp521r1_ecdsa_verify(ctx, &sig, msg64, &pubkey) == 1);

#ifdef ENABLE_MODULE_RECOVERY
    {
        secp521r1_ecdsa_recoverable_signature rsig;
        CT_TAINT(key, 66);
        ret = secp521r1_ecdsa_sign_recoverable(ctx, &rsig, msg64, key, NULL, NULL);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(&rsig, sizeof(rsig));
        CHECK(ret == 1);
    }
#endif

#ifdef ENABLE_MODULE_ECDH
    /* 6. ECDH (constant-time fixed-window ecmult_const + SHA-512, zero internal declassify). */
    {
        unsigned char shared[64];
        CT_TAINT(key, 66);
        ret = secp521r1_ecdh(ctx, shared, &pubkey, key, NULL, NULL);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(shared, sizeof(shared));
        CHECK(ret == 1);
    }
#endif

#ifdef ENABLE_MODULE_SCHNORRSIG
    /* 7. Keypair creation, secret extraction, and BIP-340-analog Schnorr signing. */
    {
        secp521r1_keypair kp;
        secp521r1_xonly_pubkey xpk;
        unsigned char aux64[64];
        unsigned char ssig[132];
        unsigned char out_sk[66];

        memset(aux64, 0x99, sizeof(aux64));
        CT_TAINT(key, 66);
        ret = secp521r1_keypair_create(ctx, &kp, key);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        ret = secp521r1_keypair_sec(ctx, out_sk, &kp);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        CT_TAINT(aux64, sizeof(aux64));
        ret = secp521r1_schnorrsig_sign64(ctx, ssig, msg64, &kp, aux64);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(ssig, sizeof(ssig));
        CHECK(ret == 1);

        CHECK(secp521r1_keypair_xonly_pub(ctx, &xpk, NULL, &kp) == 1);
        CHECK(secp521r1_schnorrsig_verify(ctx, ssig, msg64, 64, &xpk) == 1);
    }
#endif

#ifdef ENABLE_MODULE_ELLSWIFT
    /* 8. ElligatorSwift create & XDH (tainted key + auxrnd through comb, PRF, and ecmult_const). */
    {
        unsigned char ell_a[132], ell_b[132], xdh_out[64], rnd[64];
        memset(rnd, 0x55, sizeof(rnd));
        CT_TAINT(key, 66);
        CT_TAINT(rnd, sizeof(rnd));
        ret = secp521r1_ellswift_create(ctx, ell_a, key, rnd);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(ell_a, sizeof(ell_a));
        CHECK(ret == 1);

        CT_UNTAINT(rnd, sizeof(rnd));
        rnd[0] ^= 1U;
        CT_TAINT(tweak, 66);
        ret = secp521r1_ellswift_create(ctx, ell_b, tweak, rnd);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(ell_b, sizeof(ell_b));
        CT_UNTAINT(tweak, 66);
        CHECK(ret == 1);

        CT_TAINT(key, 66);
        ret = secp521r1_ellswift_xdh(ctx, xdh_out, ell_a, ell_b, key, 0, NULL, NULL);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(xdh_out, sizeof(xdh_out));
        CHECK(ret == 1);
    }
#endif

#ifdef ENABLE_MODULE_BIP32
    /* 9. BIP-32 master derivation, neuter, hardened CKD, and normal private CKD. */
    {
        unsigned char bip_seed[32];
        secp521r1_bip32_xprv master, child_h, child_n;
        secp521r1_bip32_xpub xpub;

        memset(bip_seed, 0x77, sizeof(bip_seed));
        CT_TAINT(bip_seed, sizeof(bip_seed));
        ret = secp521r1_bip32_master(ctx, &master, bip_seed, sizeof(bip_seed));
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        ret = secp521r1_bip32_neuter(ctx, &xpub, &master);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        ret = secp521r1_bip32_ckd_priv(ctx, &child_h, &master, SECP521R1_BIP32_HARDENED_OFFSET + 44U);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        ret = secp521r1_bip32_ckd_priv(ctx, &child_n, &child_h, 0U);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        /* Base58Check xprv serialization with tainted key & chain_code (public metadata defined). */
        {
            char xprv_str[SECP521R1_BIP32_BASE58_MAX_LEN];
            size_t xprv_len = sizeof(xprv_str);
            secp521r1_bip32_xprv rt;
            uint32_t ver_rt = 0U;

            CT_UNTAINT(&child_n.depth, sizeof(child_n.depth));
            CT_UNTAINT(child_n.parent_fp, sizeof(child_n.parent_fp));
            CT_UNTAINT(&child_n.child_num, sizeof(child_n.child_num));
            CT_TAINT(child_n.key, sizeof(child_n.key));
            CT_TAINT(child_n.chain_code, sizeof(child_n.chain_code));

            ret = secp521r1_bip32_xprv_serialize(
                ctx, xprv_str, &xprv_len, &child_n, SECP521R1_BIP32_VERSION_MAINNET_PRV);
            CT_UNTAINT(&ret, sizeof(ret));
            CT_UNTAINT(&xprv_len, sizeof(xprv_len));
            CT_UNTAINT(xprv_str, sizeof(xprv_str));
            CHECK(ret == 1);
            CHECK(xprv_len == 202U);

            CHECK(secp521r1_bip32_xprv_parse(ctx, &rt, &ver_rt, xprv_str) == 1);
            CHECK(ver_rt == SECP521R1_BIP32_VERSION_MAINNET_PRV);
            CT_UNTAINT(child_n.key, sizeof(child_n.key));
            CT_UNTAINT(child_n.chain_code, sizeof(child_n.chain_code));
            CHECK(memcmp(rt.key, child_n.key, sizeof(rt.key)) == 0);
            CHECK(memcmp(rt.chain_code, child_n.chain_code, sizeof(rt.chain_code)) == 0);
            CHECK(rt.depth == child_n.depth && rt.child_num == child_n.child_num);
            CHECK(memcmp(rt.parent_fp, child_n.parent_fp, sizeof(rt.parent_fp)) == 0);
        }
    }
#endif

#ifdef ENABLE_MODULE_SHRINCS
    /* 10. SHRINCS keygen + stateful (UXMSS) and stateless (SLH-DSA) signing with tainted sk_seed & sk_prf. */
    {
        unsigned char s_seed[48], s_sk[82], s_pk[48];
        unsigned char s_sig_sf[SECP521R1_SHRINCS_SF_SIG_MAX];
        unsigned char s_sig_sl[SECP521R1_SHRINCS_SL_SIG_SIZE];
        size_t sf_len = sizeof(s_sig_sf), sl_len = sizeof(s_sig_sl);
        uint64_t ctr0 = 0;

        memset(s_seed, 0x22, sizeof(s_seed));
        /* Taint secret sk_seed (0..15) and sk_prf (16..31); pk_seed (32..47) is public. */
        CT_TAINT(s_seed, 32);
        ret = secp521r1_shrincs_keygen(s_sk, s_pk, s_seed, SECP521R1_SHRINCS_SHAPE_UNBALANCED, 2);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(s_pk, sizeof(s_pk));
        /* Public fields of s_sk (pk_seed, sl_root, shape, depth, sf_root) are public; keep sk_seed/sk_prf tainted. */
        CT_UNTAINT(s_sk + 32, 50);
        CHECK(ret == 1);

        ret = secp521r1_shrincs_sign(s_sig_sf, &sf_len, msg64, 32, NULL, 0, s_sk, &ctr0, NULL);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(&sf_len, sizeof(sf_len));
        CT_UNTAINT(s_sig_sf, sf_len);
        CHECK(ret == 1);
        CHECK(secp521r1_shrincs_verify(msg64, 32, s_sig_sf, sf_len, NULL, 0, s_pk) == 1);

        ret = secp521r1_shrincs_sign(s_sig_sl, &sl_len, msg64, 32, NULL, 0, s_sk, NULL, NULL);
        CT_UNTAINT(&ret, sizeof(ret));
        CT_UNTAINT(&sl_len, sizeof(sl_len));
        CT_UNTAINT(s_sig_sl, sl_len);
        CHECK(ret == 1);
        CHECK(secp521r1_shrincs_verify(msg64, 32, s_sig_sl, sl_len, NULL, 0, s_pk) == 1);
    }
#endif

    CT_UNTAINT(key, 66);
}

int main(void) {
    secp521r1_context *ctx;
    unsigned char key[66];

    if (!CT_ON_VALGRIND) {
        fprintf(stderr, "ERROR: secp521r1_valgrind_ctime_test must be run under Valgrind!\n");
        return 1;
    }

    ctx = secp521r1_context_create(SECP521R1_CONTEXT_SIGN | SECP521R1_CONTEXT_VERIFY);
    CHECK(ctx != NULL);

    /* Test 1: regular random-looking key. */
    memset(key, 0x17, sizeof(key));
    key[0] = 0x00;
    run_tests(ctx, key);

    /* Test 2: extreme sparse key (scalar = 1) to maximize branch contrast. */
    memset(key, 0x00, sizeof(key));
    key[65] = 0x01;
    run_tests(ctx, key);

    secp521r1_context_destroy(ctx);
    printf("[PASS] Valgrind constant-time taint checks passed across all secret-key paths!\n");
    return 0;
}
