/*
 * Statistical constant-time timing check (dudect / Welch's t-test methodology)
 * comparing fixed-class vs random-class secret inputs across constant-time
 * libsecp521r1 operations (comb ecmult_gen, ECDH, ECDSA sign, BIP-32 hardened CKD).
 */

#define _POSIX_C_SOURCE 200809L

#include "secp521r1.h"
#include "secp521r1_ecdh.h"
#include "secp521r1_bip32.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static uint64_t ct_rng_state = 0x71a2b3c4d5e6f701ULL;

static uint64_t ct_rng_next(void) {
    uint64_t z = (ct_rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}

static void ct_fill_random(unsigned char *out, size_t len) {
    size_t i = 0;
    while (i < len) {
        uint64_t v = ct_rng_next();
        size_t j;
        for (j = 0; j < 8 && i < len; j++, i++) {
            out[i] = (unsigned char)((v >> (8 * j)) & 0xffU);
        }
    }
}

static void ct_random_seckey(const secp521r1_context *ctx, unsigned char sk[66]) {
    do {
        ct_fill_random(sk, 66);
        sk[0] &= 0x01U;
    } while (!secp521r1_ec_seckey_verify(ctx, sk));
}

static uint64_t ct_now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t va = *(const uint64_t *)a;
    uint64_t vb = *(const uint64_t *)b;
    return (va > vb) - (va < vb);
}

typedef struct {
    double mean0, mean1;
    double t_stat;
    size_t n0, n1;
} ct_result;

static ct_result welch_t_trimmed(const uint64_t *t0, size_t c0, const uint64_t *t1, size_t c1) {
    uint64_t *s0 = (uint64_t *)malloc(c0 * sizeof(uint64_t));
    uint64_t *s1 = (uint64_t *)malloc(c1 * sizeof(uint64_t));
    size_t cut0, cut1, i;
    double m0 = 0.0, m1 = 0.0, v0 = 0.0, v1 = 0.0;
    ct_result r;

    memcpy(s0, t0, c0 * sizeof(uint64_t));
    memcpy(s1, t1, c1 * sizeof(uint64_t));
    qsort(s0, c0, sizeof(uint64_t), cmp_u64);
    qsort(s1, c1, sizeof(uint64_t), cmp_u64);

    /* Crop top 10% OS-interrupt outliers (standard dudect percentile crop). */
    cut0 = (c0 * 90) / 100;
    cut1 = (c1 * 90) / 100;
    if (cut0 < 2) cut0 = c0;
    if (cut1 < 2) cut1 = c1;

    for (i = 0; i < cut0; i++) m0 += (double)s0[i];
    for (i = 0; i < cut1; i++) m1 += (double)s1[i];
    m0 /= (double)cut0;
    m1 /= (double)cut1;

    for (i = 0; i < cut0; i++) {
        double d = (double)s0[i] - m0;
        v0 += d * d;
    }
    for (i = 0; i < cut1; i++) {
        double d = (double)s1[i] - m1;
        v1 += d * d;
    }
    v0 /= (double)(cut0 - 1);
    v1 /= (double)(cut1 - 1);

    free(s0);
    free(s1);

    r.mean0 = m0;
    r.mean1 = m1;
    r.n0 = cut0;
    r.n1 = cut1;
    {
        double denom = sqrt(v0 / (double)cut0 + v1 / (double)cut1);
        r.t_stat = (denom > 0.0) ? ((m0 - m1) / denom) : 0.0;
    }
    return r;
}

typedef void (*ct_op_fn)(const secp521r1_context *ctx, const unsigned char sk[66], void *aux);

static int run_ct_check(const char *name, const secp521r1_context *ctx, ct_op_fn fn, void *aux, size_t samples) {
    unsigned char fixed_sk[66];
    unsigned char *rand_sks = (unsigned char *)malloc(samples * 66);
    uint64_t *t0 = (uint64_t *)malloc(samples * sizeof(uint64_t));
    uint64_t *t1 = (uint64_t *)malloc(samples * sizeof(uint64_t));
    size_t i;
    ct_result res;

    /* Class 0: extreme sparse key (1 = 0x00..01, maximum Hamming-weight contrast against random). */
    memset(fixed_sk, 0, sizeof(fixed_sk));
    fixed_sk[65] = 1;

    for (i = 0; i < samples; i++) {
        ct_random_seckey(ctx, rand_sks + i * 66);
    }

    /* Warmup */
    for (i = 0; i < 32; i++) {
        fn(ctx, fixed_sk, aux);
        fn(ctx, rand_sks + (i % samples) * 66, aux);
    }

    /* Interleaved randomized order to cancel thermal/scheduling drift. */
    for (i = 0; i < samples; i++) {
        if (ct_rng_next() & 1ULL) {
            uint64_t a = ct_now_ns();
            fn(ctx, fixed_sk, aux);
            t0[i] = ct_now_ns() - a;

            a = ct_now_ns();
            fn(ctx, rand_sks + i * 66, aux);
            t1[i] = ct_now_ns() - a;
        } else {
            uint64_t a = ct_now_ns();
            fn(ctx, rand_sks + i * 66, aux);
            t1[i] = ct_now_ns() - a;

            a = ct_now_ns();
            fn(ctx, fixed_sk, aux);
            t0[i] = ct_now_ns() - a;
        }
    }

    res = welch_t_trimmed(t0, samples, t1, samples);
    free(rand_sks);
    free(t0);
    free(t1);

    printf("[CT] %-22s | mean0=%8.1f ns | mean1=%8.1f ns | t=%+6.2f | %s\n",
           name, res.mean0, res.mean1, res.t_stat,
           (fabs(res.t_stat) < 4.5) ? "PASS" : "WARN (|t| >= 4.5)");
    return fabs(res.t_stat) < 4.5 ? 1 : 0;
}

static void op_pubkey_create(const secp521r1_context *ctx, const unsigned char sk[66], void *aux) {
    secp521r1_pubkey pk;
    volatile int ok = secp521r1_ec_pubkey_create(ctx, &pk, sk);
    (void)aux;
    (void)ok;
}

static void op_ecdh(const secp521r1_context *ctx, const unsigned char sk[66], void *aux) {
    const secp521r1_pubkey *peer = (const secp521r1_pubkey *)aux;
    unsigned char out[64];
    volatile int ok = secp521r1_ecdh(ctx, out, peer, sk, NULL, NULL);
    (void)ok;
}

static void op_ecdsa_sign(const secp521r1_context *ctx, const unsigned char sk[66], void *aux) {
    const unsigned char *msg64 = (const unsigned char *)aux;
    secp521r1_ecdsa_signature sig;
    volatile int ok = secp521r1_ecdsa_sign(ctx, &sig, msg64, sk, NULL, NULL);
    (void)ok;
}

static void op_bip32_hardened(const secp521r1_context *ctx, const unsigned char sk[66], void *aux) {
    secp521r1_bip32_xprv parent, child;
    volatile int ok;
    (void)aux;
    memset(&parent, 0, sizeof(parent));
    memcpy(parent.key, sk, 66);
    memset(parent.chain_code, 0x5a, 64);
    ok = secp521r1_bip32_ckd_priv(ctx, &child, &parent, SECP521R1_BIP32_HARDENED_OFFSET);
    (void)ok;
}

int main(int argc, char **argv) {
    size_t samples = 400;
    unsigned char seed64[64];
    unsigned char peer_sk[66];
    unsigned char msg64[64];
    secp521r1_pubkey peer_pk;
    secp521r1_context *ctx;
    int pass = 1;

    if (argc > 1) {
        long v = strtol(argv[1], NULL, 10);
        if (v >= 50 && v <= 50000) {
            samples = (size_t)v;
        }
    }

    ctx = secp521r1_context_create(SECP521R1_CONTEXT_SIGN | SECP521R1_CONTEXT_VERIFY);
    ct_fill_random(seed64, sizeof(seed64));
    if (!secp521r1_context_randomize(ctx, seed64)) {
        fprintf(stderr, "context_randomize failed\n");
        return 1;
    }
    ct_random_seckey(ctx, peer_sk);
    if (!secp521r1_ec_pubkey_create(ctx, &peer_pk, peer_sk)) {
        fprintf(stderr, "peer pubkey failed\n");
        return 1;
    }
    ct_fill_random(msg64, sizeof(msg64));

    printf("Running Welch's t-test constant-time checks (%zu samples/class, |t| < 4.5)...\n", samples);
    pass &= run_ct_check("ec_pubkey_create", ctx, op_pubkey_create, NULL, samples);
    pass &= run_ct_check("ecdh", ctx, op_ecdh, &peer_pk, samples);
    pass &= run_ct_check("ecdsa_sign", ctx, op_ecdsa_sign, msg64, samples);
    pass &= run_ct_check("bip32_ckd_hardened", ctx, op_bip32_hardened, NULL, samples);

    secp521r1_context_destroy(ctx);
    return pass ? 0 : 1;
}
