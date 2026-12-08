/*
 * Performance benchmark suite for libsecp521r1 covering core P-521, ECDH,
 * ECDSA, Schnorr, ElligatorSwift, BIP-32, P2MR, and SHRINCS (stateful & stateless).
 */

#define _POSIX_C_SOURCE 200809L

#include "secp521r1.h"
#ifdef ENABLE_MODULE_ECDH
# include "secp521r1_ecdh.h"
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
#include <time.h>

static uint64_t bench_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static void print_bench(const char *name, size_t iters, uint64_t elapsed_ns) {
    double us_per_op = ((double)elapsed_ns / (double)iters) / 1000.0;
    double ops_per_s = (us_per_op > 0.0) ? (1000000.0 / us_per_op) : 0.0;
    printf("%-28s | %5zu iters | %9.2f us/op | %10.1f ops/s\n",
           name, iters, us_per_op, ops_per_s);
}

int main(void) {
    secp521r1_context *ctx = secp521r1_context_create(SECP521R1_CONTEXT_SIGN | SECP521R1_CONTEXT_VERIFY);
    unsigned char seed64[64];
    unsigned char sk[66];
    unsigned char msg64[64];
    secp521r1_pubkey pk;
    secp521r1_ecdsa_signature esig;
    size_t i;
    uint64_t t0;

    memset(seed64, 0x42, sizeof(seed64));
    memset(sk, 0x17, sizeof(sk));
    sk[0] = 0x00;
    memset(msg64, 0xab, sizeof(msg64));
    if (!secp521r1_context_randomize(ctx, seed64)) return 1;
    if (!secp521r1_ec_pubkey_create(ctx, &pk, sk)) return 1;
    if (!secp521r1_ecdsa_sign(ctx, &esig, msg64, sk, NULL, NULL)) return 1;

    /* Warm up CPU frequency scaling before timing the first benchmark. */
    for (i = 0; i < 256; i++) {
        secp521r1_pubkey tmp;
        if (!secp521r1_ec_pubkey_create(ctx, &tmp, sk)) return 1;
    }

    printf("libsecp521r1 Benchmark Suite\n");
    printf("------------------------------------------------------------------------\n");

    t0 = bench_now_ns();
    for (i = 0; i < 200; i++) {
        secp521r1_pubkey tmp;
        if (!secp521r1_ec_pubkey_create(ctx, &tmp, sk)) return 1;
    }
    print_bench("ec_pubkey_create (comb)", 200, bench_now_ns() - t0);

    t0 = bench_now_ns();
    for (i = 0; i < 200; i++) {
        secp521r1_ecdsa_signature tmp;
        if (!secp521r1_ecdsa_sign(ctx, &tmp, msg64, sk, NULL, NULL)) return 1;
    }
    print_bench("ecdsa_sign (RFC 6979)", 200, bench_now_ns() - t0);

    t0 = bench_now_ns();
    for (i = 0; i < 200; i++) {
        if (!secp521r1_ecdsa_verify(ctx, &esig, msg64, &pk)) return 1;
    }
    print_bench("ecdsa_verify", 200, bench_now_ns() - t0);

#ifdef ENABLE_MODULE_ECDH
    {
        unsigned char out[64];
        t0 = bench_now_ns();
        for (i = 0; i < 100; i++) {
            if (!secp521r1_ecdh(ctx, out, &pk, sk, NULL, NULL)) return 1;
        }
        print_bench("ecdh (const-time)", 100, bench_now_ns() - t0);
    }
#endif

#ifdef ENABLE_MODULE_SCHNORRSIG
    {
        secp521r1_keypair kp;
        secp521r1_xonly_pubkey xpk;
        unsigned char ssig[132];
        if (!secp521r1_keypair_create(ctx, &kp, sk)) return 1;
        if (!secp521r1_keypair_xonly_pub(ctx, &xpk, NULL, &kp)) return 1;
        t0 = bench_now_ns();
        for (i = 0; i < 200; i++) {
            if (!secp521r1_schnorrsig_sign64(ctx, ssig, msg64, &kp, seed64)) return 1;
        }
        print_bench("schnorr_sign64", 200, bench_now_ns() - t0);

        t0 = bench_now_ns();
        for (i = 0; i < 200; i++) {
            if (!secp521r1_schnorrsig_verify(ctx, ssig, msg64, 64, &xpk)) return 1;
        }
        print_bench("schnorr_verify", 200, bench_now_ns() - t0);
    }
#endif

#ifdef ENABLE_MODULE_ELLSWIFT
    {
        unsigned char ell[132];
        secp521r1_pubkey dec;
        if (!secp521r1_ellswift_create(ctx, ell, sk, seed64)) return 1;
        t0 = bench_now_ns();
        for (i = 0; i < 100; i++) {
            if (!secp521r1_ellswift_decode(ctx, &dec, ell)) return 1;
        }
        print_bench("ellswift_decode (2x SWU)", 100, bench_now_ns() - t0);
    }
#endif

#ifdef ENABLE_MODULE_BIP32
    {
        secp521r1_bip32_xprv m, c;
        secp521r1_bip32_xpub mp, cp;
        if (!secp521r1_bip32_master(ctx, &m, seed64, 32)) return 1;
        if (!secp521r1_bip32_neuter(ctx, &mp, &m)) return 1;
        t0 = bench_now_ns();
        for (i = 0; i < 100; i++) {
            if (!secp521r1_bip32_ckd_priv(ctx, &c, &m, SECP521R1_BIP32_HARDENED_OFFSET + (uint32_t)i)) return 1;
        }
        print_bench("bip32_ckd_priv (hardened)", 100, bench_now_ns() - t0);

        t0 = bench_now_ns();
        for (i = 0; i < 100; i++) {
            if (!secp521r1_bip32_ckd_pub(ctx, &cp, &mp, (uint32_t)i)) return 1;
        }
        print_bench("bip32_ckd_pub (normal)", 100, bench_now_ns() - t0);
    }
#endif

#ifdef ENABLE_MODULE_P2MR
    {
        unsigned char leaf[32], sib[32], root[32];
        unsigned char script[32];
        memset(script, 0x51, sizeof(script));
        memset(sib, 0x33, sizeof(sib));
        if (!secp521r1_p2mr_leaf_hash(ctx, leaf, SECP521R1_P2MR_LEAF_VER_PQC, script, sizeof(script))) return 1;
        if (!secp521r1_p2mr_branch_hash(ctx, root, leaf, sib)) return 1;
        t0 = bench_now_ns();
        for (i = 0; i < 2000; i++) {
            if (!secp521r1_p2mr_verify_merkle_proof(ctx, SECP521R1_P2MR_LEAF_VER_PQC, script, sizeof(script), sib, 1, root)) return 1;
        }
        print_bench("p2mr_verify_merkle (d=1)", 2000, bench_now_ns() - t0);
    }
#endif

#ifdef ENABLE_MODULE_SHRINCS
    {
        unsigned char s_seed[48], s_sk[82], s_pk[48];
        unsigned char s_sig_sf[SECP521R1_SHRINCS_SF_SIG_MAX];
        unsigned char s_sig_sl[SECP521R1_SHRINCS_SL_SIG_SIZE];
        size_t sf_len = sizeof(s_sig_sf), sl_len = sizeof(s_sig_sl);
        uint64_t ctr0 = 0;
        memset(s_seed, 0x22, sizeof(s_seed));

        t0 = bench_now_ns();
        if (!secp521r1_shrincs_keygen(s_sk, s_pk, s_seed, SECP521R1_SHRINCS_SHAPE_UNBALANCED, 4)) return 1;
        print_bench("shrincs_keygen (UXMSS d=4)", 1, bench_now_ns() - t0);

        t0 = bench_now_ns();
        for (i = 0; i < 20; i++) {
            sf_len = sizeof(s_sig_sf);
            if (!secp521r1_shrincs_sign(s_sig_sf, &sf_len, msg64, 32, seed64, 8, s_sk, &ctr0, NULL)) return 1;
        }
        print_bench("shrincs_sign_sf (548B)", 20, bench_now_ns() - t0);

        t0 = bench_now_ns();
        for (i = 0; i < 200; i++) {
            if (!secp521r1_shrincs_verify(msg64, 32, s_sig_sf, sf_len, seed64, 8, s_pk)) return 1;
        }
        print_bench("shrincs_verify_sf (548B)", 200, bench_now_ns() - t0);

        t0 = bench_now_ns();
        sl_len = sizeof(s_sig_sl);
        if (!secp521r1_shrincs_sign(s_sig_sl, &sl_len, msg64, 32, seed64, 8, s_sk, NULL, NULL)) return 1;
        print_bench("shrincs_sign_sl (5777B)", 1, bench_now_ns() - t0);

        t0 = bench_now_ns();
        for (i = 0; i < 100; i++) {
            if (!secp521r1_shrincs_verify(msg64, 32, s_sig_sl, sl_len, seed64, 8, s_pk)) return 1;
        }
        print_bench("shrincs_verify_sl (5777B)", 100, bench_now_ns() - t0);
    }
#endif

    secp521r1_context_destroy(ctx);
    return 0;
}
