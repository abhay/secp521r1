#ifndef SECP521R1_ECMULT_IMPL_H
#define SECP521R1_ECMULT_IMPL_H

#include "ecmult.h"
#include "group.h"
#include "hash.h"
#include "scalar.h"
#include "spec_generated.h"
#include "util.h"

/* Packed affine point (no infinity flag) for the 8-tooth signed comb table. */
typedef struct {
    secp521r1_fe x;
    secp521r1_fe y;
} secp521r1_ge_xy;

/* 8-tooth signed comb and 5-bit signed-odd ecmult_const recoding constants emitted from Lean 4:
 * COMB8_OFFSET = (2^528 - 1) mod n, ECMULT_CONST5_OFFSET = (2^525 - 1) mod n, INV2 = (n + 1) / 2. */
static const secp521r1_scalar secp521r1_comb8_offset = {{ SECP521R1_SPEC_COMB8_OFFSET_LIMBS }};
static const secp521r1_scalar secp521r1_comb8_inv2   = {{ SECP521R1_SPEC_COMB8_INV2_LIMBS }};
static const secp521r1_scalar secp521r1_ecmult_const5_offset = {{ SECP521R1_SPEC_ECMULT_CONST5_OFFSET_LIMBS }};

/* 128 kernel-verified 8-tooth signed comb points (d = 66, indices 0..127), emitted from Lean 4.
 * comb8[idx] = T_7 + sum_{j=0..6} ((idx >> j) & 1 ? +T_j : -T_j), where T_j = 2^(66*j) * G. */
static const secp521r1_ge_xy secp521r1_ecmult_gen_comb8[128] = {
    SECP521R1_SPEC_COMB8_TABLE_INIT
};

/* 32 kernel-verified affine odd multiples of G (1G, 3G, ..., 63G) for wNAF verify, emitted from Lean 4. */
static const secp521r1_ge secp521r1_ecmult_pre_g[32] = {
    SECP521R1_SPEC_PREG_TABLE_INIT
};

/* Unblinded constant-time 8-tooth signed comb evaluation: r = a * G.
 * Uses scalar recoding s = ((a + (2^528 - 1)) / 2) mod n so 2*s - (2^528 - 1) == a (mod n),
 * requiring only 65 doublings and 66 complete mixed additions with zero infinity lookups. */
static void secp521r1_ecmult_gen_raw(secp521r1_gep *r, const secp521r1_scalar *a) {
    secp521r1_scalar s;
    secp521r1_gep acc;
    secp521r1_ge addend;
    secp521r1_fe neg_y;
    int k, m, j;

    secp521r1_scalar_add(&s, a, &secp521r1_comb8_offset);
    secp521r1_scalar_mul(&s, &s, &secp521r1_comb8_inv2);

    secp521r1_gep_set_infinity(&acc);
    addend.infinity = 0;

    for (k = 65; k >= 0; k--) {
        unsigned int b0 = secp521r1_scalar_get_bits(&s, (unsigned int)k, 1);
        unsigned int b1 = secp521r1_scalar_get_bits(&s, (unsigned int)(k + 66), 1);
        unsigned int b2 = secp521r1_scalar_get_bits(&s, (unsigned int)(k + 132), 1);
        unsigned int b3 = secp521r1_scalar_get_bits(&s, (unsigned int)(k + 198), 1);
        unsigned int b4 = secp521r1_scalar_get_bits(&s, (unsigned int)(k + 264), 1);
        unsigned int b5 = secp521r1_scalar_get_bits(&s, (unsigned int)(k + 330), 1);
        unsigned int b6 = secp521r1_scalar_get_bits(&s, (unsigned int)(k + 396), 1);
        unsigned int b7 = (k + 462 < 521) ? secp521r1_scalar_get_bits(&s, (unsigned int)(k + 462), 1) : 0U;
        unsigned int low7 = b0 | (b1 << 1) | (b2 << 2) | (b3 << 3) | (b4 << 4) | (b5 << 5) | (b6 << 6);
        unsigned int neg = b7 ^ 1U;
        unsigned int idx = (low7 ^ (0U - neg)) & 0x7fU;

        addend.x = secp521r1_ecmult_gen_comb8[0].x;
        addend.y = secp521r1_ecmult_gen_comb8[0].y;
        for (m = 1; m < 128; m++) {
            uint64_t mask = secp521r1_ct_eq_mask_u64((uint64_t)idx, (uint64_t)m);
            for (j = 0; j < 9; j++) {
                addend.x.n[j] = (addend.x.n[j] & ~mask) | (secp521r1_ecmult_gen_comb8[m].x.n[j] & mask);
                addend.y.n[j] = (addend.y.n[j] & ~mask) | (secp521r1_ecmult_gen_comb8[m].y.n[j] & mask);
            }
        }
        secp521r1_fe_negate(&neg_y, &addend.y);
        secp521r1_fe_cmov(&addend.y, &neg_y, (int)neg);

        if (k == 65) {
            secp521r1_gep_set_ge(&acc, &addend);
        } else {
            secp521r1_gep_double(&acc, &acc);
            secp521r1_gep_add_ge(&acc, &acc, &addend);
        }
    }

    *r = acc;
    secp521r1_scalar_clear(&s);
    secp521r1_memclear_explicit(&neg_y, sizeof(neg_y));
    secp521r1_ge_clear(&addend);
    secp521r1_gep_clear(&acc);
}

static void secp521r1_ecmult_gen_context_init(secp521r1_ecmult_gen_context *ctx) {
    secp521r1_scalar_set_int(&ctx->blind, 0);
    secp521r1_gep_set_infinity(&ctx->initial);
    ctx->blinded = 0;
    ctx->built = 0;
}

static void secp521r1_ecmult_gen_context_build(secp521r1_ecmult_gen_context *ctx) {
    secp521r1_scalar_set_int(&ctx->blind, 0);
    secp521r1_gep_set_infinity(&ctx->initial);
    ctx->blinded = 0;
    ctx->built = 1;
}

static void secp521r1_ecmult_gen_context_clear(secp521r1_ecmult_gen_context *ctx) {
    secp521r1_scalar_clear(&ctx->blind);
    secp521r1_gep_clear(&ctx->initial);
    ctx->blinded = 0;
    ctx->built = 0;
}

static void secp521r1_ecmult_gen_blind(secp521r1_ecmult_gen_context *ctx, const unsigned char *seed64) {
    secp521r1_scalar b;
    secp521r1_gep bg;
    unsigned char keybuf[130];
    unsigned char out[128];
    secp521r1_rfc6979_hmac_sha512 rng;

    if (seed64 == NULL) {
        secp521r1_scalar_set_int(&ctx->blind, 0);
        secp521r1_gep_set_infinity(&ctx->initial);
        ctx->blinded = 0;
        return;
    }

    secp521r1_scalar_get_b66(keybuf, &ctx->blind);
    memcpy(keybuf + 66, seed64, 64);

    secp521r1_rfc6979_hmac_sha512_initialize(&rng, keybuf, sizeof(keybuf));
    secp521r1_rfc6979_hmac_sha512_generate(&rng, out, sizeof(out));
    secp521r1_rfc6979_hmac_sha512_finalize(&rng);

    secp521r1_scalar_set_b128_mod(&b, out);
    secp521r1_ecmult_gen_raw(&bg, &b);
    secp521r1_gep_neg(&ctx->initial, &bg);
    ctx->blind = b;
    ctx->blinded = 1;

    secp521r1_scalar_clear(&b);
    secp521r1_gep_clear(&bg);
    secp521r1_memclear_explicit(keybuf, sizeof(keybuf));
    secp521r1_memclear_explicit(out, sizeof(out));
}

static void secp521r1_ecmult_gen(const secp521r1_ecmult_gen_context *ctx, secp521r1_gep *r, const secp521r1_scalar *a) {
    secp521r1_scalar sa;
    secp521r1_gep acc;

    if (ctx != NULL && ctx->blinded) {
        secp521r1_scalar_add(&sa, a, &ctx->blind);
        secp521r1_ecmult_gen_raw(&acc, &sa);
        secp521r1_gep_add(r, &acc, &ctx->initial);
    } else {
        secp521r1_ecmult_gen_raw(r, a);
    }

    secp521r1_scalar_clear(&sa);
    secp521r1_gep_clear(&acc);
}

/* Constant-time lookup of signed odd multiple +-pre_a[idx] from a 16-entry affine table. */
static void secp521r1_ecmult_const5_lookup(secp521r1_ge *out, const secp521r1_ge_xy pre_a[16], unsigned int u) {
    unsigned int neg = (u >> 4) ^ 1U;
    unsigned int idx = ((u & 15U) ^ (0U - neg)) & 15U;
    secp521r1_fe neg_y;
    int m, j;

    out->x = pre_a[0].x;
    out->y = pre_a[0].y;
    out->infinity = 0;
    for (m = 1; m < 16; m++) {
        uint64_t mask = secp521r1_ct_eq_mask_u64((uint64_t)idx, (uint64_t)m);
        for (j = 0; j < 9; j++) {
            out->x.n[j] = (out->x.n[j] & ~mask) | (pre_a[m].x.n[j] & mask);
            out->y.n[j] = (out->y.n[j] & ~mask) | (pre_a[m].y.n[j] & mask);
        }
    }
    secp521r1_fe_negate(&neg_y, &out->y);
    secp521r1_fe_cmov(&out->y, &neg_y, (int)neg);
    secp521r1_memclear_explicit(&neg_y, sizeof(neg_y));
}

/* Constant-time arbitrary-point scalar multiplication: r = q * a.
 * Uses 5-bit signed-odd recoding s = ((q + (2^525 - 1)) / 2) mod n with 16 batch-affine
 * odd multiples (1a, 3a, ..., 31a) and branchless Jacobian a = -3 arithmetic (3M+5S dbl,
 * 7M+4S mixed add) across windows k = 103..1, projecting to complete RCB only for the
 * final window k = 0 (universally collision-free per Secp521r1.EcmultConst5). */
static void secp521r1_ecmult_const(secp521r1_gep *r, const secp521r1_ge *a, const secp521r1_scalar *q) {
    secp521r1_ge a_safe = *a;
    int a_inf = a->infinity;
    secp521r1_gej pre_j[16];
    secp521r1_ge_xy pre_a[16];
    secp521r1_fe prod[16];
    secp521r1_fe inv, zi, zi2, zi3;
    secp521r1_gej d, acc_j;
    secp521r1_gep acc_p, inf_p;
    secp521r1_ge addend;
    secp521r1_scalar s;
    int i, w;

    /* Replace infinity input with G branchlessly; result is masked back to infinity at the end. */
    secp521r1_ge_cmov(&a_safe, &secp521r1_ge_const_g, a_inf);
    a_safe.infinity = 0;

    /* Precompute odd multiples pre_j[i] = (2i + 1) * a_safe for i = 0..15. */
    pre_j[0].x = a_safe.x;
    pre_j[0].y = a_safe.y;
    secp521r1_fe_set_int(&pre_j[0].z, 1);
    pre_j[0].infinity = 0;
    secp521r1_gej_double_nonzero(&d, &pre_j[0]);
    for (i = 1; i < 16; i++) {
        secp521r1_gej_add_nonzero(&pre_j[i], &pre_j[i - 1], &d);
    }

    /* Constant-time Montgomery batch inversion of Z coordinates for pre_j[1..15] (all Z_i != 0). */
    pre_a[0].x = a_safe.x;
    pre_a[0].y = a_safe.y;
    prod[1] = pre_j[1].z;
    for (i = 2; i < 16; i++) {
        secp521r1_fe_mul(&prod[i], &prod[i - 1], &pre_j[i].z);
    }
    secp521r1_fe_inv(&inv, &prod[15]);
    for (i = 15; i >= 1; i--) {
        if (i == 1) {
            zi = inv;
        } else {
            secp521r1_fe_mul(&zi, &inv, &prod[i - 1]);
            secp521r1_fe_mul(&inv, &inv, &pre_j[i].z);
        }
        secp521r1_fe_sqr(&zi2, &zi);
        secp521r1_fe_mul(&zi3, &zi2, &zi);
        secp521r1_fe_mul(&pre_a[i].x, &pre_j[i].x, &zi2);
        secp521r1_fe_mul(&pre_a[i].y, &pre_j[i].y, &zi3);
    }

    /* Recode q -> s = ((q + (2^525 - 1)) / 2) mod n so 2*s - (2^525 - 1) == q (mod n). */
    secp521r1_scalar_add(&s, q, &secp521r1_ecmult_const5_offset);
    secp521r1_scalar_mul(&s, &s, &secp521r1_comb8_inv2);

    /* Top window k = 104 (bit 520, u in {0, 1} -> d_104 in {-31, -29}). */
    {
        unsigned int u104 = secp521r1_scalar_get_bits(&s, 520, 1);
        secp521r1_ecmult_const5_lookup(&addend, pre_a, u104);
        acc_j.x = addend.x;
        acc_j.y = addend.y;
        secp521r1_fe_set_int(&acc_j.z, 1);
        acc_j.infinity = 0;
    }

    /* Windows k = 103 down to 1: strictly collision-free branchless Jacobian a = -3. */
    for (w = 103; w >= 1; w--) {
        unsigned int u = secp521r1_scalar_get_bits(&s, (unsigned int)(w * 5), 5);
        secp521r1_gej_double_nonzero(&acc_j, &acc_j);
        secp521r1_gej_double_nonzero(&acc_j, &acc_j);
        secp521r1_gej_double_nonzero(&acc_j, &acc_j);
        secp521r1_gej_double_nonzero(&acc_j, &acc_j);
        secp521r1_gej_double_nonzero(&acc_j, &acc_j);
        secp521r1_ecmult_const5_lookup(&addend, pre_a, u);
        secp521r1_gej_add_ge_nonzero(&acc_j, &acc_j, &addend);
    }

    /* Final window k = 0: 5 non-infinity Jacobian doublings, project to complete RCB, add d_0 * A. */
    secp521r1_gej_double_nonzero(&acc_j, &acc_j);
    secp521r1_gej_double_nonzero(&acc_j, &acc_j);
    secp521r1_gej_double_nonzero(&acc_j, &acc_j);
    secp521r1_gej_double_nonzero(&acc_j, &acc_j);
    secp521r1_gej_double_nonzero(&acc_j, &acc_j);
    secp521r1_gep_set_gej_nonzero(&acc_p, &acc_j);
    {
        unsigned int u0 = secp521r1_scalar_get_bits(&s, 0, 5);
        secp521r1_ecmult_const5_lookup(&addend, pre_a, u0);
        secp521r1_gep_add_ge(&acc_p, &acc_p, &addend);
    }

    secp521r1_gep_set_infinity(&inf_p);
    secp521r1_gep_cmov(&acc_p, &inf_p, a_inf);
    *r = acc_p;

    secp521r1_scalar_clear(&s);
    secp521r1_ge_clear(&a_safe);
    secp521r1_ge_clear(&addend);
    secp521r1_gep_clear(&acc_p);
    secp521r1_memclear_explicit(pre_j, sizeof(pre_j));
    secp521r1_memclear_explicit(pre_a, sizeof(pre_a));
    secp521r1_memclear_explicit(prod, sizeof(prod));
    secp521r1_memclear_explicit(&d, sizeof(d));
    secp521r1_memclear_explicit(&acc_j, sizeof(acc_j));
    secp521r1_memclear_explicit(&inv, sizeof(inv));
    secp521r1_memclear_explicit(&zi, sizeof(zi));
    secp521r1_memclear_explicit(&zi2, sizeof(zi2));
    secp521r1_memclear_explicit(&zi3, sizeof(zi3));
}

/* Convert scalar to wNAF representation (signed odd digits in [-(2^(w-1)-1), 2^(w-1)-1]).
 * Returns highest nonzero bit index + 1 (0 if scalar is zero). */
static int secp521r1_ecmult_wnaf(int *wnaf, int len, const secp521r1_scalar *a, int w) {
    secp521r1_scalar s = *a;
    int last_set_bit = -1;
    int bit = 0;
    int sign = 1;
    int carry = 0;
    int i;

    for (i = 0; i < len; i++) {
        wnaf[i] = 0;
    }

    if (secp521r1_scalar_get_bits_var(&s, 520, 1)) {
        secp521r1_scalar_negate(&s, &s);
        sign = -1;
    }

    while (bit < len) {
        int now;
        int word;
        if (secp521r1_scalar_get_bits_var(&s, (unsigned int)bit, 1) == (unsigned int)carry) {
            bit++;
            continue;
        }
        now = w;
        if (now > len - bit) {
            now = len - bit;
        }
        word = (int)secp521r1_scalar_get_bits_var(&s, (unsigned int)bit, (unsigned int)now) + carry;
        carry = (word >> (w - 1)) & 1;
        word -= carry << w;
        wnaf[bit] = sign * word;
        last_set_bit = bit;
        bit += now;
    }
    return last_set_bit + 1;
}

/* Batch-convert n non-infinity Jacobian points to affine using a single field inversion
 * (Montgomery's trick). Any point at infinity is preserved cleanly. */
static void secp521r1_ge_set_all_gej_var(secp521r1_ge *r, const secp521r1_gej *a, size_t len) {
    secp521r1_fe prod[16];
    secp521r1_fe inv, zi, zi2, zi3;
    size_t i;

    VERIFY_CHECK(len > 0 && len <= 16);

    /* Forward prefix products of non-infinity Z coordinates. */
    for (i = 0; i < len; i++) {
        secp521r1_fe zi_cur;
        if (a[i].infinity) {
            secp521r1_fe_set_int(&zi_cur, 1);
        } else {
            zi_cur = a[i].z;
        }
        if (i == 0) {
            prod[0] = zi_cur;
        } else {
            secp521r1_fe_mul(&prod[i], &prod[i - 1], &zi_cur);
        }
    }

    secp521r1_fe_inv_var(&inv, &prod[len - 1]);

    /* Backward sweep recovers each Z_i^-1 and converts (X_i, Y_i, Z_i) -> (X_i/Z_i^2, Y_i/Z_i^3). */
    for (i = len; i > 0; i--) {
        size_t idx = i - 1;
        if (a[idx].infinity) {
            secp521r1_ge_set_infinity(&r[idx]);
            continue;
        }
        if (idx == 0) {
            zi = inv;
        } else {
            secp521r1_fe_mul(&zi, &inv, &prod[idx - 1]);
            secp521r1_fe_mul(&inv, &inv, &a[idx].z);
        }
        secp521r1_fe_sqr(&zi2, &zi);
        secp521r1_fe_mul(&zi3, &zi2, &zi);
        secp521r1_fe_mul(&r[idx].x, &a[idx].x, &zi2);
        secp521r1_fe_mul(&r[idx].y, &a[idx].y, &zi3);
        r[idx].infinity = 0;
    }
}

/* Variable-time Jacobian Shamir's trick: r = na * a + ng * G.
 * Uses Jacobian a=-3 doublings (3M+5S), batch-affine odd multiples of a (w=6, 16 pts),
 * and Lean-emitted precomputed affine odd multiples of G (w=7, 32 pts) so every addition
 * in the main loop is a fast 7M+4S mixed Jacobian-affine addition. */
static void secp521r1_ecmult_gej_var(secp521r1_gej *r, const secp521r1_gej *a, const secp521r1_scalar *na, const secp521r1_scalar *ng) {
    int wnaf_na[522];
    int wnaf_ng[522];
    int bits_na = 0, bits_ng = 0, bits;
    secp521r1_gej pre_aj[16];
    secp521r1_ge pre_a[16]; /* batch-affine odd multiples: 1a, 3a, ..., 31a */
    secp521r1_gej d;
    secp521r1_ge neg_pt;
    int i;

    if (na != NULL && a != NULL && !secp521r1_scalar_is_zero(na) && !secp521r1_gej_is_infinity(a)) {
        bits_na = secp521r1_ecmult_wnaf(wnaf_na, 522, na, 6);
        pre_aj[0] = *a;
        secp521r1_gej_double_var(&d, a);
        for (i = 1; i < 16; i++) {
            secp521r1_gej_add_var(&pre_aj[i], &pre_aj[i - 1], &d);
        }
        secp521r1_ge_set_all_gej_var(pre_a, pre_aj, 16);
    }

    if (ng != NULL && !secp521r1_scalar_is_zero(ng)) {
        /* 32 precomputed odd multiples cover signed odd digits in [-63, +63] -> width 7. */
        bits_ng = secp521r1_ecmult_wnaf(wnaf_ng, 522, ng, 7);
    }

    bits = bits_na > bits_ng ? bits_na : bits_ng;
    secp521r1_gej_set_infinity(r);

    for (i = bits - 1; i >= 0; i--) {
        int n;
        secp521r1_gej_double_var(r, r);
        if (i < bits_na && (n = wnaf_na[i]) != 0) {
            if (n > 0) {
                secp521r1_gej_add_ge_var(r, r, &pre_a[(n - 1) >> 1]);
            } else {
                secp521r1_ge_neg(&neg_pt, &pre_a[(-n - 1) >> 1]);
                secp521r1_gej_add_ge_var(r, r, &neg_pt);
            }
        }
        if (i < bits_ng && (n = wnaf_ng[i]) != 0) {
            if (n > 0) {
                secp521r1_gej_add_ge_var(r, r, &secp521r1_ecmult_pre_g[(n - 1) >> 1]);
            } else {
                secp521r1_ge_neg(&neg_pt, &secp521r1_ecmult_pre_g[(-n - 1) >> 1]);
                secp521r1_gej_add_ge_var(r, r, &neg_pt);
            }
        }
    }
}

/* Variable-time: r = na * a + ng * G (projects Jacobian result back to RCB gep). */
static void secp521r1_ecmult(secp521r1_gep *r, const secp521r1_gep *a, const secp521r1_scalar *na, const secp521r1_scalar *ng) {
    secp521r1_gej aj, rj;
    if (a != NULL) {
        secp521r1_gej_set_gep_var(&aj, a);
        secp521r1_ecmult_gej_var(&rj, &aj, na, ng);
    } else {
        secp521r1_ecmult_gej_var(&rj, NULL, na, ng);
    }
    secp521r1_gep_set_gej_var(r, &rj);
}

#endif /* SECP521R1_ECMULT_IMPL_H */
