#ifndef SECP521R1_MODINV64_IMPL_H
#define SECP521R1_MODINV64_IMPL_H

/*
 * Constant-time and variable-time Bernstein-Yang (2019) safegcd modular
 * inversion (`modinv64`) in 9x62-bit signed limbs for 521-bit odd moduli
 * (P = 2^521 - 1 and the P-521 group order N).
 *
 * Formally verified in Lean 4: proofs/Secp521r1Proofs/SafeGCD.lean.
 * Requires 128-bit signed integer support; falls back to Fermat/binary-GCD
 * when SECP521R1_NO_INT128 is defined or __SIZEOF_INT128__ is unavailable.
 */

#include "util.h"

#if defined(__SIZEOF_INT128__) && !defined(SECP521R1_NO_INT128)

#define SECP521R1_MODINV64_AVAILABLE 1

SECP521R1_GNUC_EXT typedef __int128 secp521r1_int128;

/* 9x62-bit signed integer: sum_{i=0}^{8} v[i] * 2^(62*i),
 * with canonical lower limbs v[0..7] in [0, 2^62 - 1] and signed top limb v[8]. */
typedef struct {
    int64_t v[9];
} secp521r1_modinv64_signed62;

typedef struct {
    secp521r1_modinv64_signed62 modulus;
    uint64_t modulus_inv62;
} secp521r1_modinv64_modinfo;

typedef struct {
    int64_t u, v, q, r;
} secp521r1_modinv64_trans2x2;

/* 25 * 62 = 1550 divsteps >= 1505 = floor((49 * 521 + 57) / 17). */
#define SECP521R1_MODINV64_BATCHES 25
#define SECP521R1_MODINV64_M62_U 0x3fffffffffffffffULL

/* Count trailing zero bits of a nonzero uint64_t (variable-time helper). */
static SECP521R1_INLINE int secp521r1_modinv64_ctz64_var(uint64_t x) {
    VERIFY_CHECK(x != 0);
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_ctzll(x);
#else
    int n = 0;
    while ((x & 1ULL) == 0ULL) {
        x >>= 1;
        n++;
    }
    return n;
#endif
}

/* Constant-time 62-step Bernstein-Yang divstep batch.
 * Uses unsigned two's-complement arithmetic throughout to avoid signed shift/overflow UB.
 * Mirror of Secp521r1.SafeGCD.divstepsN 62. */
static int64_t secp521r1_modinv64_divsteps_62(int64_t zeta, uint64_t f, uint64_t g, secp521r1_modinv64_trans2x2 *t) {
    uint64_t u = 1, v = 0, q = 0, r = 1;
    uint64_t uz = (uint64_t)zeta;
    int i;

    for (i = 0; i < 62; i++) {
        uint64_t c1 = (uint64_t)0 - (uz >> 63);
        uint64_t c2 = (uint64_t)0 - (g & 1ULL);
        uint64_t x, y, z;

        c1 &= c2;
        uz = (uz ^ c1) - 1ULL;

        x = (f ^ c1) - c1;
        y = (u ^ c1) - c1;
        z = (v ^ c1) - c1;

        g += x & c2;
        q += y & c2;
        r += z & c2;

        f += g & c1;
        u += q & c1;
        v += r & c1;

        g >>= 1;
        u <<= 1;
        v <<= 1;
    }

    t->u = (int64_t)u;
    t->v = (int64_t)v;
    t->q = (int64_t)q;
    t->r = (int64_t)r;
    return (int64_t)uz;
}

/* Variable-time 62-step Bernstein-Yang divstep batch with multi-bit elimination (up to 6 bits/iter). */
static int64_t secp521r1_modinv64_divsteps_62_var(int64_t eta, uint64_t f, uint64_t g, secp521r1_modinv64_trans2x2 *t) {
    uint64_t u = 1, v = 0, q = 0, r = 1;
    int i = 62;

    for (;;) {
        int zeros;
        int limit;
        int64_t w;
        uint64_t wu;

        zeros = (g == 0ULL) ? i : secp521r1_modinv64_ctz64_var(g);
        if (zeros > i) {
            zeros = i;
        }
        g >>= zeros;
        u <<= zeros;
        v <<= zeros;
        eta -= zeros;
        i -= zeros;

        if (i == 0) {
            break;
        }

        if (eta < 0) {
            uint64_t tmp;
            eta = -eta;
            tmp = f; f = g; g = (uint64_t)0 - tmp;
            tmp = u; u = q; q = (uint64_t)0 - tmp;
            tmp = v; v = r; r = (uint64_t)0 - tmp;
        }

        limit = (eta + 1 < (int64_t)i) ? (int)(eta + 1) : i;
        if (limit > 6) {
            limit = 6;
        }

        /* For odd f, f * (f * (2 - f * f)) == 1 (mod 64), so
         * g + (g * f * (f * f - 2)) * f == 0 (mod 2^limit). */
        w = (int64_t)((g * f * (f * f - 2ULL)) & ((1ULL << limit) - 1ULL));
        if (limit > 1 && w >= ((int64_t)1 << (limit - 1))) {
            w -= ((int64_t)1 << limit);
        }
        wu = (uint64_t)w;
        g += wu * f;
        q += wu * u;
        r += wu * v;
    }

    t->u = (int64_t)u;
    t->v = (int64_t)v;
    t->q = (int64_t)q;
    t->r = (int64_t)r;
    return eta;
}

/* Constant-time (d, e) update:
 *   d' = (u*d + v*e + M*md) / 2^62
 *   e' = (q*d + r*e + M*me) / 2^62
 * Maintains -2*M < d', e' < M and d'*a == f', e'*a == g' (mod M).
 * Mirror of Secp521r1.SafeGCD.updateDE62. */
static void secp521r1_modinv64_update_de_62(secp521r1_modinv64_signed62 *d, secp521r1_modinv64_signed62 *e, const secp521r1_modinv64_trans2x2 *t, const secp521r1_modinv64_modinfo *modinfo) {
    const int64_t u = t->u, v = t->v, q = t->q, r = t->r;
    const uint64_t sd = (uint64_t)0 - ((uint64_t)d->v[8] >> 63);
    const uint64_t se = (uint64_t)0 - ((uint64_t)e->v[8] >> 63);
    const uint64_t md0 = ((uint64_t)u & sd) + ((uint64_t)v & se);
    const uint64_t me0 = ((uint64_t)q & sd) + ((uint64_t)r & se);
    const uint64_t cd_lo = (uint64_t)u * (uint64_t)d->v[0] + (uint64_t)v * (uint64_t)e->v[0];
    const uint64_t ce_lo = (uint64_t)q * (uint64_t)d->v[0] + (uint64_t)r * (uint64_t)e->v[0];
    const int64_t md = (int64_t)(md0 - ((modinfo->modulus_inv62 * cd_lo + md0) & SECP521R1_MODINV64_M62_U));
    const int64_t me = (int64_t)(me0 - ((modinfo->modulus_inv62 * ce_lo + me0) & SECP521R1_MODINV64_M62_U));
    secp521r1_int128 cd, ce;
    int i;

    cd = (secp521r1_int128)u * d->v[0] + (secp521r1_int128)v * e->v[0] + (secp521r1_int128)modinfo->modulus.v[0] * md;
    ce = (secp521r1_int128)q * d->v[0] + (secp521r1_int128)r * e->v[0] + (secp521r1_int128)modinfo->modulus.v[0] * me;
    VERIFY_CHECK(((uint64_t)cd & SECP521R1_MODINV64_M62_U) == 0ULL);
    VERIFY_CHECK(((uint64_t)ce & SECP521R1_MODINV64_M62_U) == 0ULL);
    cd >>= 62;
    ce >>= 62;

    for (i = 1; i < 9; i++) {
        cd += (secp521r1_int128)u * d->v[i] + (secp521r1_int128)v * e->v[i] + (secp521r1_int128)modinfo->modulus.v[i] * md;
        ce += (secp521r1_int128)q * d->v[i] + (secp521r1_int128)r * e->v[i] + (secp521r1_int128)modinfo->modulus.v[i] * me;
        d->v[i - 1] = (int64_t)((uint64_t)cd & SECP521R1_MODINV64_M62_U);
        e->v[i - 1] = (int64_t)((uint64_t)ce & SECP521R1_MODINV64_M62_U);
        cd >>= 62;
        ce >>= 62;
    }

    d->v[8] = (int64_t)cd;
    e->v[8] = (int64_t)ce;
}

/* Constant-time (f, g) update:
 *   f' = (u*f + v*g) / 2^62
 *   g' = (q*f + r*g) / 2^62
 * Mirror of Secp521r1.SafeGCD.updateFG62. */
static void secp521r1_modinv64_update_fg_62(secp521r1_modinv64_signed62 *f, secp521r1_modinv64_signed62 *g, const secp521r1_modinv64_trans2x2 *t) {
    const int64_t u = t->u, v = t->v, q = t->q, r = t->r;
    secp521r1_int128 cf, cg;
    int i;

    cf = (secp521r1_int128)u * f->v[0] + (secp521r1_int128)v * g->v[0];
    cg = (secp521r1_int128)q * f->v[0] + (secp521r1_int128)r * g->v[0];
    VERIFY_CHECK(((uint64_t)cf & SECP521R1_MODINV64_M62_U) == 0ULL);
    VERIFY_CHECK(((uint64_t)cg & SECP521R1_MODINV64_M62_U) == 0ULL);
    cf >>= 62;
    cg >>= 62;

    for (i = 1; i < 9; i++) {
        cf += (secp521r1_int128)u * f->v[i] + (secp521r1_int128)v * g->v[i];
        cg += (secp521r1_int128)q * f->v[i] + (secp521r1_int128)r * g->v[i];
        f->v[i - 1] = (int64_t)((uint64_t)cf & SECP521R1_MODINV64_M62_U);
        g->v[i - 1] = (int64_t)((uint64_t)cg & SECP521R1_MODINV64_M62_U);
        cf >>= 62;
        cg >>= 62;
    }

    f->v[8] = (int64_t)cf;
    g->v[8] = (int64_t)cg;
}

/* Variable-time (f, g) update over only the active `len` limbs (1 <= len <= 9). */
static void secp521r1_modinv64_update_fg_62_var(int len, secp521r1_modinv64_signed62 *f, secp521r1_modinv64_signed62 *g, const secp521r1_modinv64_trans2x2 *t) {
    const int64_t u = t->u, v = t->v, q = t->q, r = t->r;
    secp521r1_int128 cf, cg;
    int i;

    cf = (secp521r1_int128)u * f->v[0] + (secp521r1_int128)v * g->v[0];
    cg = (secp521r1_int128)q * f->v[0] + (secp521r1_int128)r * g->v[0];
    VERIFY_CHECK(((uint64_t)cf & SECP521R1_MODINV64_M62_U) == 0ULL);
    VERIFY_CHECK(((uint64_t)cg & SECP521R1_MODINV64_M62_U) == 0ULL);
    cf >>= 62;
    cg >>= 62;

    for (i = 1; i < len; i++) {
        cf += (secp521r1_int128)u * f->v[i] + (secp521r1_int128)v * g->v[i];
        cg += (secp521r1_int128)q * f->v[i] + (secp521r1_int128)r * g->v[i];
        f->v[i - 1] = (int64_t)((uint64_t)cf & SECP521R1_MODINV64_M62_U);
        g->v[i - 1] = (int64_t)((uint64_t)cg & SECP521R1_MODINV64_M62_U);
        cf >>= 62;
        cg >>= 62;
    }

    f->v[len - 1] = (int64_t)cf;
    g->v[len - 1] = (int64_t)cg;
}

/* Constant-time 3-pass normalization: maps r in (-2*M, M) with sign of f into [0, M).
 * Mirror of Secp521r1.SafeGCD.normalize62. */
static void secp521r1_modinv64_normalize_62(secp521r1_modinv64_signed62 *r, int64_t sign, const secp521r1_modinv64_modinfo *modinfo) {
    int64_t tmp[9];
    uint64_t cond_add, cond_neg;
    int64_t c;
    int i;

    for (i = 0; i < 9; i++) {
        tmp[i] = r->v[i];
    }

    /* Pass 1: if r < 0, add M so -M < r < M. */
    cond_add = (uint64_t)0 - ((uint64_t)tmp[8] >> 63);
    c = 0;
    for (i = 0; i < 8; i++) {
        c += tmp[i] + (int64_t)((uint64_t)modinfo->modulus.v[i] & cond_add);
        tmp[i] = (int64_t)((uint64_t)c & SECP521R1_MODINV64_M62_U);
        c >>= 62;
    }
    tmp[8] += (int64_t)((uint64_t)modinfo->modulus.v[8] & cond_add) + c;

    /* Pass 2: if sign < 0, negate r (stays in (-M, M)). */
    cond_neg = (uint64_t)0 - ((uint64_t)sign >> 63);
    c = 0;
    for (i = 0; i < 8; i++) {
        c += (int64_t)(((uint64_t)tmp[i] ^ cond_neg) - cond_neg);
        tmp[i] = (int64_t)((uint64_t)c & SECP521R1_MODINV64_M62_U);
        c >>= 62;
    }
    tmp[8] = (int64_t)(((uint64_t)tmp[8] ^ cond_neg) - cond_neg) + c;

    /* Pass 3: if r < 0, add M so 0 <= r < M. */
    cond_add = (uint64_t)0 - ((uint64_t)tmp[8] >> 63);
    c = 0;
    for (i = 0; i < 8; i++) {
        c += tmp[i] + (int64_t)((uint64_t)modinfo->modulus.v[i] & cond_add);
        r->v[i] = (int64_t)((uint64_t)c & SECP521R1_MODINV64_M62_U);
        c >>= 62;
    }
    r->v[8] = tmp[8] + (int64_t)((uint64_t)modinfo->modulus.v[8] & cond_add) + c;

    secp521r1_memclear_explicit(tmp, sizeof(tmp));
}

/* Constant-time modular inversion of x in [0, M) modulo odd M < 2^521.
 * Maps 0 -> 0 and nonzero coprime x -> x^(-1) mod M. Zero secret-dependent branches. */
static void secp521r1_modinv64(secp521r1_modinv64_signed62 *x, const secp521r1_modinv64_modinfo *modinfo) {
    secp521r1_modinv64_signed62 d = {{ 0, 0, 0, 0, 0, 0, 0, 0, 0 }};
    secp521r1_modinv64_signed62 e = {{ 1, 0, 0, 0, 0, 0, 0, 0, 0 }};
    secp521r1_modinv64_signed62 f = modinfo->modulus;
    secp521r1_modinv64_signed62 g = *x;
    secp521r1_modinv64_trans2x2 t;
    int64_t zeta = -1;
    int i;

    for (i = 0; i < SECP521R1_MODINV64_BATCHES; i++) {
        zeta = secp521r1_modinv64_divsteps_62(zeta, (uint64_t)f.v[0], (uint64_t)g.v[0], &t);
        secp521r1_modinv64_update_de_62(&d, &e, &t, modinfo);
        secp521r1_modinv64_update_fg_62(&f, &g, &t);
    }

    VERIFY_CHECK((g.v[0] | g.v[1] | g.v[2] | g.v[3] | g.v[4] | g.v[5] | g.v[6] | g.v[7] | g.v[8]) == 0);
    secp521r1_modinv64_normalize_62(&d, f.v[8], modinfo);
    *x = d;

    secp521r1_memclear_explicit(&d, sizeof(d));
    secp521r1_memclear_explicit(&e, sizeof(e));
    secp521r1_memclear_explicit(&f, sizeof(f));
    secp521r1_memclear_explicit(&g, sizeof(g));
    secp521r1_memclear_explicit(&t, sizeof(t));
    secp521r1_memclear_explicit(&zeta, sizeof(zeta));
}

/* Variable-time modular inversion of public x in [0, M) modulo odd M < 2^521.
 * Maps 0 -> 0 and nonzero coprime x -> x^(-1) mod M. */
static void secp521r1_modinv64_var(secp521r1_modinv64_signed62 *x, const secp521r1_modinv64_modinfo *modinfo) {
    secp521r1_modinv64_signed62 d = {{ 0, 0, 0, 0, 0, 0, 0, 0, 0 }};
    secp521r1_modinv64_signed62 e = {{ 1, 0, 0, 0, 0, 0, 0, 0, 0 }};
    secp521r1_modinv64_signed62 f = modinfo->modulus;
    secp521r1_modinv64_signed62 g = *x;
    secp521r1_modinv64_trans2x2 t;
    int64_t eta = -1;
    int len = 9;
    int i;

    for (;;) {
        uint64_t g_or = 0;
        for (i = 0; i < len; i++) {
            g_or |= (uint64_t)g.v[i];
        }
        if (g_or == 0ULL) {
            break;
        }

        eta = secp521r1_modinv64_divsteps_62_var(eta, (uint64_t)f.v[0], (uint64_t)g.v[0], &t);
        secp521r1_modinv64_update_de_62(&d, &e, &t, modinfo);
        secp521r1_modinv64_update_fg_62_var(len, &f, &g, &t);

        while (len > 1 &&
               (f.v[len - 1] == 0 || f.v[len - 1] == -1) &&
               (g.v[len - 1] == 0 || g.v[len - 1] == -1)) {
            if (f.v[len - 1] < 0) {
                f.v[len - 2] -= ((int64_t)1 << 62);
            }
            if (g.v[len - 1] < 0) {
                g.v[len - 2] -= ((int64_t)1 << 62);
            }
            len--;
        }
    }

    secp521r1_modinv64_normalize_62(&d, f.v[len - 1], modinfo);
    *x = d;
}

/* Kernel-verified 9x62-bit modulus descriptors for P = 2^521 - 1 and N
 * (Secp521r1.SafeGCD.{limbs62_P_exact, p_inv62_exact, limbs62_N_exact, n_inv62_exact}). */
static const secp521r1_modinv64_modinfo secp521r1_const_modinfo_fe = {
    {{
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x0000000001ffffffLL
    }},
    0x3fffffffffffffffULL
};

static const secp521r1_modinv64_modinfo secp521r1_const_modinfo_scalar = {
    {{
        0x3b6fb71e91386409LL,
        0x2ed726e226711ebaLL,
        0x3cc0148f709a5d03LL,
        0x21a1e0efcbe59adfLL,
        0x3ffffffffffffa51LL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x3fffffffffffffffLL,
        0x0000000001ffffffLL
    }},
    0x22d0a33286566a39ULL
};

#endif /* defined(__SIZEOF_INT128__) && !defined(SECP521R1_NO_INT128) */

#endif /* SECP521R1_MODINV64_IMPL_H */
