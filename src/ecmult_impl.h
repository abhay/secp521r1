#ifndef SECP521R1_ECMULT_IMPL_H
#define SECP521R1_ECMULT_IMPL_H

#include "ecmult.h"
#include "group.h"
#include "hash.h"
#include "scalar.h"
#include "spec_generated.h"
#include "util.h"

/* Precomputed 4-tooth comb table for generator G (tooth spacing d = 131), emitted from Lean 4. */
static const secp521r1_ge secp521r1_ecmult_gen_comb[16] = {
    { SECP521R1_FE_CONST(0,0,0,0,0,0,0,0,0), SECP521R1_FE_CONST(0,0,0,0,0,0,0,0,0), 1 },
    SECP521R1_SPEC_COMB_TABLE_INIT
};

/* Unblinded constant-time comb evaluation: r = a * G. */
static void secp521r1_ecmult_gen_raw(secp521r1_gep *r, const secp521r1_scalar *a) {
    secp521r1_gep acc;
    secp521r1_ge addend;
    int k, m;

    secp521r1_gep_set_infinity(&acc);
    for (k = 130; k >= 0; k--) {
        unsigned int b0 = secp521r1_scalar_get_bits(a, (unsigned int)k, 1);
        unsigned int b1 = secp521r1_scalar_get_bits(a, (unsigned int)(k + 131), 1);
        unsigned int b2 = secp521r1_scalar_get_bits(a, (unsigned int)(k + 262), 1);
        unsigned int b3 = (k + 393 < 521) ? secp521r1_scalar_get_bits(a, (unsigned int)(k + 393), 1) : 0U;
        unsigned int idx = b0 | (b1 << 1) | (b2 << 2) | (b3 << 3);

        if (k < 130) {
            secp521r1_gep_double(&acc, &acc);
        }

        addend = secp521r1_ecmult_gen_comb[0];
        for (m = 1; m < 16; m++) {
            secp521r1_ge_cmov(&addend, &secp521r1_ecmult_gen_comb[m], idx == (unsigned int)m);
        }
        secp521r1_gep_add_ge(&acc, &acc, &addend);
    }

    *r = acc;
    secp521r1_ge_clear(&addend);
    secp521r1_gep_clear(&acc);
}

static void secp521r1_ecmult_gen_context_init(secp521r1_ecmult_gen_context *ctx) {
    secp521r1_scalar_set_int(&ctx->blind, 0);
    secp521r1_gep_set_infinity(&ctx->initial);
    ctx->built = 0;
}

static void secp521r1_ecmult_gen_context_build(secp521r1_ecmult_gen_context *ctx) {
    secp521r1_scalar_set_int(&ctx->blind, 0);
    secp521r1_gep_set_infinity(&ctx->initial);
    ctx->built = 1;
}

static void secp521r1_ecmult_gen_context_clear(secp521r1_ecmult_gen_context *ctx) {
    secp521r1_scalar_clear(&ctx->blind);
    secp521r1_gep_clear(&ctx->initial);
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

    secp521r1_scalar_clear(&b);
    secp521r1_gep_clear(&bg);
    secp521r1_memclear_explicit(keybuf, sizeof(keybuf));
    secp521r1_memclear_explicit(out, sizeof(out));
}

static void secp521r1_ecmult_gen(const secp521r1_ecmult_gen_context *ctx, secp521r1_gep *r, const secp521r1_scalar *a) {
    secp521r1_scalar sa;
    secp521r1_gep acc;

    if (ctx != NULL && !secp521r1_scalar_is_zero(&ctx->blind)) {
        secp521r1_scalar_add(&sa, a, &ctx->blind);
        secp521r1_ecmult_gen_raw(&acc, &sa);
        secp521r1_gep_add(r, &acc, &ctx->initial);
    } else {
        secp521r1_ecmult_gen_raw(r, a);
    }

    secp521r1_scalar_clear(&sa);
    secp521r1_gep_clear(&acc);
}

/* Constant-time arbitrary-point scalar multiplication: r = q * a (4-bit fixed window). */
static void secp521r1_ecmult_const(secp521r1_gep *r, const secp521r1_ge *a, const secp521r1_scalar *q) {
    secp521r1_gep tbl[16];
    secp521r1_gep acc, cur;
    int i, w;

    secp521r1_gep_set_infinity(&tbl[0]);
    secp521r1_gep_set_ge(&tbl[1], a);
    for (i = 2; i < 16; i++) {
        secp521r1_gep_add_ge(&tbl[i], &tbl[i - 1], a);
    }

    /* Top bit (bit 520) */
    {
        unsigned int top = secp521r1_scalar_get_bits(q, 520, 1);
        acc = tbl[0];
        secp521r1_gep_cmov(&acc, &tbl[1], (int)top);
    }

    /* Remaining 520 bits = 130 4-bit windows (bits 519..0) */
    for (w = 129; w >= 0; w--) {
        unsigned int nib = secp521r1_scalar_get_bits(q, (unsigned int)(w * 4), 4);
        secp521r1_gep_double(&acc, &acc);
        secp521r1_gep_double(&acc, &acc);
        secp521r1_gep_double(&acc, &acc);
        secp521r1_gep_double(&acc, &acc);

        cur = tbl[0];
        for (i = 1; i < 16; i++) {
            secp521r1_gep_cmov(&cur, &tbl[i], nib == (unsigned int)i);
        }
        secp521r1_gep_add(&acc, &acc, &cur);
    }

    *r = acc;
    secp521r1_memclear_explicit(tbl, sizeof(tbl));
    secp521r1_gep_clear(&acc);
    secp521r1_gep_clear(&cur);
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

/* Variable-time Shamir's trick with wNAF (width 5): r = na * a + ng * G. */
static void secp521r1_ecmult(secp521r1_gep *r, const secp521r1_gep *a, const secp521r1_scalar *na, const secp521r1_scalar *ng) {
    int wnaf_na[522];
    int wnaf_ng[522];
    int bits_na = 0, bits_ng = 0, bits;
    secp521r1_gep pre_a[8]; /* odd multiples: 1a, 3a, 5a, ..., 15a */
    secp521r1_gep pre_g[8]; /* odd multiples: 1G, 3G, 5G, ..., 15G */
    secp521r1_gep d, g_proj, tmp;
    int i;

    if (na != NULL && a != NULL && !secp521r1_scalar_is_zero(na) && !secp521r1_gep_is_infinity(a)) {
        bits_na = secp521r1_ecmult_wnaf(wnaf_na, 522, na, 5);
        pre_a[0] = *a;
        secp521r1_gep_double(&d, a);
        for (i = 1; i < 8; i++) {
            secp521r1_gep_add(&pre_a[i], &pre_a[i - 1], &d);
        }
    }

    if (ng != NULL && !secp521r1_scalar_is_zero(ng)) {
        bits_ng = secp521r1_ecmult_wnaf(wnaf_ng, 522, ng, 5);
        secp521r1_gep_set_ge(&g_proj, &secp521r1_ge_const_g);
        pre_g[0] = g_proj;
        secp521r1_gep_double(&d, &g_proj);
        for (i = 1; i < 8; i++) {
            secp521r1_gep_add(&pre_g[i], &pre_g[i - 1], &d);
        }
    }

    bits = bits_na > bits_ng ? bits_na : bits_ng;
    secp521r1_gep_set_infinity(r);

    for (i = bits - 1; i >= 0; i--) {
        int n;
        secp521r1_gep_double(r, r);
        if (i < bits_na && (n = wnaf_na[i]) != 0) {
            if (n > 0) {
                secp521r1_gep_add(r, r, &pre_a[(n - 1) >> 1]);
            } else {
                secp521r1_gep_neg(&tmp, &pre_a[(-n - 1) >> 1]);
                secp521r1_gep_add(r, r, &tmp);
            }
        }
        if (i < bits_ng && (n = wnaf_ng[i]) != 0) {
            if (n > 0) {
                secp521r1_gep_add(r, r, &pre_g[(n - 1) >> 1]);
            } else {
                secp521r1_gep_neg(&tmp, &pre_g[(-n - 1) >> 1]);
                secp521r1_gep_add(r, r, &tmp);
            }
        }
    }
}

#endif /* SECP521R1_ECMULT_IMPL_H */
