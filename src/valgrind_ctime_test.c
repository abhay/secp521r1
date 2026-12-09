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

    /* 5. ECDSA signing (RFC 6979 HMAC-SHA-512 + comb + safegcd scalar_inverse). */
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

#ifdef ENABLE_MODULE_MUSIG
    /* 11. MuSig2 2-of-2 flow with tainted signer key, session_secrand64, extra_input64, secnonce, and keypair. */
    {
        unsigned char sk1[66], tweak_xonly[66];
        unsigned char rand0[64], rand1[64], extra0[64], zero_rand[64];
        unsigned char final_sig[132];
        secp521r1_keypair kp0, kp1;
        secp521r1_pubkey pk0, pk1, final_pk;
        const secp521r1_pubkey *pks[2];
        secp521r1_xonly_pubkey agg_xpk, final_xpk;
        secp521r1_musig_keyagg_cache cache;
        secp521r1_musig_secnonce secnonce0, secnonce1, secnonce_bad;
        secp521r1_musig_pubnonce pubnonce0, pubnonce1, pubnonce_bad;
        const secp521r1_musig_pubnonce *pubnonces[2];
        secp521r1_musig_aggnonce aggnonce;
        secp521r1_musig_session session;
        secp521r1_musig_partial_sig psig0, psig1, psig_reuse;
        const secp521r1_musig_partial_sig *psigs[2];

        memset(sk1, 0x5c, sizeof(sk1));
        sk1[0] = 0x00;
        memset(tweak_xonly, 0x6d, sizeof(tweak_xonly));
        tweak_xonly[0] = 0x00;
        memset(rand0, 0x81, sizeof(rand0));
        memset(rand1, 0x82, sizeof(rand1));
        memset(extra0, 0x91, sizeof(extra0));
        memset(zero_rand, 0x00, sizeof(zero_rand));

        CT_TAINT(key, 66);
        ret = secp521r1_keypair_create(ctx, &kp0, key);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
        CHECK(secp521r1_keypair_pub(ctx, &pk0, &kp0) == 1);

        CHECK(secp521r1_keypair_create(ctx, &kp1, sk1) == 1);
        CHECK(secp521r1_keypair_pub(ctx, &pk1, &kp1) == 1);

        pks[0] = &pk0;
        pks[1] = &pk1;
        CHECK(secp521r1_musig_pubkey_agg(ctx, &agg_xpk, &cache, pks, 2) == 1);
        CHECK(secp521r1_musig_pubkey_ec_tweak_add(ctx, NULL, &cache, tweak) == 1);
        CHECK(secp521r1_musig_pubkey_xonly_tweak_add(ctx, &final_pk, &cache, tweak_xonly) == 1);
        CHECK(secp521r1_xonly_pubkey_from_pubkey(ctx, &final_xpk, NULL, &final_pk) == 1);

        /* Reject tainted all-zero session_secrand64 without leaking a branch. */
        CT_TAINT(zero_rand, sizeof(zero_rand));
        ret = secp521r1_musig_nonce_gen(ctx, &secnonce_bad, &pubnonce_bad, zero_rand, key, &pk0, msg64, &cache, extra0);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 0);

        /* Signer 0 nonce generation with tainted rand0, key, and extra0; pubnonce0 is public output. */
        CT_TAINT(rand0, sizeof(rand0));
        CT_TAINT(key, 66);
        CT_TAINT(extra0, sizeof(extra0));
        ret = secp521r1_musig_nonce_gen(ctx, &secnonce0, &pubnonce0, rand0, key, &pk0, msg64, &cache, extra0);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        CHECK(secp521r1_musig_nonce_gen(ctx, &secnonce1, &pubnonce1, rand1, sk1, &pk1, msg64, &cache, NULL) == 1);

        pubnonces[0] = &pubnonce0;
        pubnonces[1] = &pubnonce1;
        CHECK(secp521r1_musig_nonce_agg(ctx, &aggnonce, pubnonces, 2) == 1);
        CHECK(secp521r1_musig_nonce_process(ctx, &session, &aggnonce, msg64, &cache) == 1);

        /* Taint the entire opaque secnonce0 struct in addition to kp0's tainted secret scalar. */
        CT_TAINT(&secnonce0, sizeof(secnonce0));
        ret = secp521r1_musig_partial_sign(ctx, &psig0, &secnonce0, &kp0, &cache, &session);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
        /* Reusing the zeroized secnonce0 must fail. */
        CHECK(secp521r1_musig_partial_sign(ctx, &psig_reuse, &secnonce0, &kp0, &cache, &session) == 0);

        CHECK(secp521r1_musig_partial_sig_verify(ctx, &psig0, &pubnonce0, &pk0, &cache, &session) == 1);
        CHECK(secp521r1_musig_partial_sign(ctx, &psig1, &secnonce1, &kp1, &cache, &session) == 1);
        CHECK(secp521r1_musig_partial_sig_verify(ctx, &psig1, &pubnonce1, &pk1, &cache, &session) == 1);

        psigs[0] = &psig0;
        psigs[1] = &psig1;
        CHECK(secp521r1_musig_partial_sig_agg(ctx, final_sig, &session, psigs, 2) == 1);
        CHECK(secp521r1_schnorrsig_verify(ctx, final_sig, msg64, 64, &final_xpk) == 1);
    }
#endif

#ifdef ENABLE_MODULE_SILENTPAYMENTS
    /* 12. Silent Payments sender & recipient flow with tainted sender keys, scan/spend keys,
     *     label tweak, shared secret, and derived output spending secret keys. */
    {
        unsigned char in_sk1[66], scan_sk[66], spend_sk[66], label_tweak[66];
        unsigned char outpoint[36];
        secp521r1_pubkey in_pk0, in_pk1, scan_pk, spend_pk, label_pk, labeled_spend_pk, shared_secret;
        secp521r1_xonly_pubkey out_buf[2], expected_xpk;
        secp521r1_xonly_pubkey *out_ptrs[2];
        secp521r1_silentpayments_recipient recip[2];
        const secp521r1_silentpayments_recipient *recip_ptrs[2];
        const unsigned char *seckey_ptrs[2];
        const secp521r1_pubkey *in_pk_ptrs[2];
        const secp521r1_pubkey *label_ptrs[1];
        const secp521r1_xonly_pubkey *tx_outputs[2];
        size_t found_idx[2], n_found = 2, m;
        uint32_t found_k[2];
        int found_lbl[2];

        memset(in_sk1, 0x29, sizeof(in_sk1));
        in_sk1[0] = 0x00;
        memset(scan_sk, 0x3b, sizeof(scan_sk));
        scan_sk[0] = 0x00;
        memset(spend_sk, 0x4d, sizeof(spend_sk));
        spend_sk[0] = 0x00;
        memset(outpoint, 0x73, sizeof(outpoint));

        CT_TAINT(key, 66);
        CT_TAINT(in_sk1, sizeof(in_sk1));
        CT_TAINT(scan_sk, sizeof(scan_sk));
        CT_TAINT(spend_sk, sizeof(spend_sk));

        ret = secp521r1_ec_pubkey_create(ctx, &in_pk0, key);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
        ret = secp521r1_ec_pubkey_create(ctx, &in_pk1, in_sk1);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
        ret = secp521r1_ec_pubkey_create(ctx, &scan_pk, scan_sk);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
        ret = secp521r1_ec_pubkey_create(ctx, &spend_pk, spend_sk);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        /* Label tweak derived from tainted scan_sk remains tainted into ecmult_gen and spend_seckey. */
        ret = secp521r1_silentpayments_recipient_create_label_tweak(ctx, label_tweak, scan_sk, 7U);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        ret = secp521r1_ec_pubkey_create(ctx, &label_pk, label_tweak);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        ret = secp521r1_silentpayments_recipient_create_labeled_spend_pubkey(ctx, &labeled_spend_pk, &spend_pk, label_tweak);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        recip[0].scan_pubkey = scan_pk;
        recip[0].spend_pubkey = spend_pk;
        recip[0].index = 0;
        recip[1].scan_pubkey = scan_pk;
        recip[1].spend_pubkey = labeled_spend_pk;
        recip[1].index = 1;
        recip_ptrs[0] = &recip[0];
        recip_ptrs[1] = &recip[1];
        out_ptrs[0] = &out_buf[0];
        out_ptrs[1] = &out_buf[1];
        seckey_ptrs[0] = key;
        seckey_ptrs[1] = in_sk1;
        in_pk_ptrs[0] = &in_pk0;
        in_pk_ptrs[1] = &in_pk1;

        /* Sender derives unlabeled (k=0) and labeled (k=1) outputs from tainted seckeys. */
        ret = secp521r1_silentpayments_sender_create_outputs(
            ctx, out_ptrs, recip_ptrs, 2, outpoint, sizeof(outpoint), seckey_ptrs, 2);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        /* Recipient derives shared_secret from tainted scan_sk; shared_secret remains tainted. */
        ret = secp521r1_silentpayments_recipient_create_shared_secret(
            ctx, &shared_secret, scan_sk, in_pk_ptrs, 2, outpoint, sizeof(outpoint));
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);

        /* Output pubkey derivation and scanning operate on tainted shared_secret. */
        ret = secp521r1_silentpayments_recipient_create_output_pubkey(
            ctx, &expected_xpk, &shared_secret, &spend_pk, 0U);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
        CHECK(secp521r1_xonly_pubkey_cmp(ctx, &expected_xpk, &out_buf[0]) == 0);

        tx_outputs[0] = &out_buf[1];
        tx_outputs[1] = &out_buf[0];
        label_ptrs[0] = &label_pk;
        ret = secp521r1_silentpayments_recipient_scan_outputs(
            ctx, found_idx, found_k, found_lbl, &n_found,
            tx_outputs, 2, &shared_secret, &spend_pk, label_ptrs, 1);
        CT_UNTAINT(&ret, sizeof(ret));
        CHECK(ret == 1);
        CHECK(n_found == 2);
        CHECK(found_idx[0] == 1 && found_k[0] == 0 && found_lbl[0] == -1);
        CHECK(found_idx[1] == 0 && found_k[1] == 1 && found_lbl[1] == 0);

        /* Spend seckey derivation keeps output_seckey66 tainted; verify its x-only pubkey matches. */
        for (m = 0; m < n_found; m++) {
            unsigned char out_sk[66];
            const unsigned char *ltw = (found_lbl[m] == 0) ? label_tweak : NULL;
            secp521r1_pubkey out_full_pk;
            secp521r1_xonly_pubkey derived_xpk;

            ret = secp521r1_silentpayments_recipient_create_spend_seckey(
                ctx, out_sk, &shared_secret, spend_sk, ltw, found_k[m]);
            CT_UNTAINT(&ret, sizeof(ret));
            CHECK(ret == 1);

            ret = secp521r1_ec_pubkey_create(ctx, &out_full_pk, out_sk);
            CT_UNTAINT(&ret, sizeof(ret));
            CHECK(ret == 1);
            CHECK(secp521r1_xonly_pubkey_from_pubkey(ctx, &derived_xpk, NULL, &out_full_pk) == 1);
            CHECK(secp521r1_xonly_pubkey_cmp(ctx, &derived_xpk, tx_outputs[found_idx[m]]) == 0);
        }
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
