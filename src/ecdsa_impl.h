#ifndef SECP521R1_ECDSA_IMPL_H
#define SECP521R1_ECDSA_IMPL_H

#include "ecdsa.h"
#include "ecmult.h"
#include "field.h"
#include "group.h"
#include "scalar.h"
#include "util.h"

static int secp521r1_der_read_len(size_t *len, const unsigned char **sigp, const unsigned char *sigend) {
    size_t lenleft;
    unsigned char b1;

    if (*sigp >= sigend) {
        return 0;
    }
    b1 = *(*sigp)++;
    if (b1 == 0x80) {
        /* Indefinite length is not allowed in DER. */
        return 0;
    }
    if ((b1 & 0x80) == 0) {
        *len = b1;
    } else {
        size_t nbytes = b1 & 0x7f;
        size_t v = 0;
        size_t i;
        if (nbytes == 0 || nbytes > 2 || (size_t)(sigend - *sigp) < nbytes) {
            return 0;
        }
        /* Minimal DER length: leading byte of multi-byte length must be nonzero. */
        if ((*sigp)[0] == 0x00) {
            return 0;
        }
        for (i = 0; i < nbytes; i++) {
            v = (v << 8) | *(*sigp)++;
        }
        if (v < 0x80) {
            /* Long form used where short form was required. */
            return 0;
        }
        *len = v;
    }
    lenleft = (size_t)(sigend - *sigp);
    if (*len > lenleft) {
        return 0;
    }
    return 1;
}

static int secp521r1_der_parse_integer(secp521r1_scalar *r, const unsigned char **sig, const unsigned char *sigend) {
    int overflow = 0;
    unsigned char ra[66];
    size_t rlen;

    if (*sig >= sigend || **sig != 0x02) {
        return 0;
    }
    (*sig)++;
    if (!secp521r1_der_read_len(&rlen, sig, sigend)) {
        return 0;
    }
    if (rlen == 0) {
        return 0;
    }
    /* Negative integer not allowed. */
    if (((*sig)[0] & 0x80) != 0) {
        return 0;
    }
    /* Non-minimal leading zero byte not allowed in strict DER. */
    if (rlen > 1 && (*sig)[0] == 0x00 && (((*sig)[1] & 0x80) == 0)) {
        return 0;
    }

    /* Skip single sign-padding zero byte if present. */
    if (rlen > 0 && (*sig)[0] == 0x00) {
        (*sig)++;
        rlen--;
    }

    if (rlen > 66) {
        overflow = 1;
        *sig += rlen;
    } else {
        memset(ra, 0, sizeof(ra));
        if (rlen > 0) {
            memcpy(ra + (66 - rlen), *sig, rlen);
            *sig += rlen;
        }
        secp521r1_scalar_set_b66(r, ra, &overflow);
    }

    if (overflow) {
        secp521r1_scalar_set_int(r, 0);
    }
    return 1;
}

static int secp521r1_ecdsa_sig_parse(secp521r1_scalar *rr, secp521r1_scalar *rs, const unsigned char *sig, size_t size) {
    const unsigned char *sigend = sig + size;
    size_t rlen;

    if (sig == sigend || *(sig++) != 0x30) {
        return 0;
    }
    if (!secp521r1_der_read_len(&rlen, &sig, sigend)) {
        return 0;
    }
    if (rlen != (size_t)(sigend - sig)) {
        return 0;
    }
    if (!secp521r1_der_parse_integer(rr, &sig, sigend)) {
        return 0;
    }
    if (!secp521r1_der_parse_integer(rs, &sig, sigend)) {
        return 0;
    }
    if (sig != sigend) {
        return 0;
    }
    return 1;
}

/* Encode 66-byte big-endian unsigned integer into minimal DER INTEGER payload. */
static size_t secp521r1_der_encode_int(unsigned char *out, const unsigned char in[66]) {
    size_t start = 0;
    size_t len;
    while (start < 65 && in[start] == 0x00) {
        start++;
    }
    len = 66 - start;
    if ((in[start] & 0x80) != 0) {
        out[0] = 0x00;
        memcpy(out + 1, in + start, len);
        return len + 1;
    }
    memcpy(out, in + start, len);
    return len;
}

static int secp521r1_ecdsa_sig_serialize(unsigned char *sig, size_t *size, const secp521r1_scalar *ar, const secp521r1_scalar *as) {
    unsigned char rbuf[66], sbuf[66];
    unsigned char rder[67], sder[67];
    size_t rlen, slen, seq_content_len, hdr_len, total_len;
    unsigned char *p;

    secp521r1_scalar_get_b66(rbuf, ar);
    secp521r1_scalar_get_b66(sbuf, as);

    rlen = secp521r1_der_encode_int(rder, rbuf);
    slen = secp521r1_der_encode_int(sder, sbuf);

    seq_content_len = (2 + rlen) + (2 + slen);
    /* P-521 DER sequences can exceed 127 bytes (up to 136 bytes), requiring 0x81 long-form length. */
    hdr_len = (seq_content_len >= 128) ? 3 : 2;
    total_len = hdr_len + seq_content_len;

    if (*size < total_len) {
        *size = total_len;
        return 0;
    }

    *size = total_len;
    p = sig;
    *p++ = 0x30;
    if (seq_content_len >= 128) {
        *p++ = 0x81;
    }
    *p++ = (unsigned char)seq_content_len;

    *p++ = 0x02;
    *p++ = (unsigned char)rlen;
    memcpy(p, rder, rlen);
    p += rlen;

    *p++ = 0x02;
    *p++ = (unsigned char)slen;
    memcpy(p, sder, slen);
    return 1;
}

static int secp521r1_ecdsa_sig_verify(const secp521r1_scalar *sigr, const secp521r1_scalar *sigs, const secp521r1_ge *pubkey, const secp521r1_scalar *message) {
    unsigned char c[66];
    secp521r1_scalar sn, u1, u2;
    secp521r1_gej pubkeyj, pr;
    secp521r1_fe rx;
    uint64_t sum[9];
    uint64_t carry = 0;
    int i;

    if (secp521r1_scalar_is_zero(sigr) || secp521r1_scalar_is_zero(sigs)) {
        return 0;
    }
    if (secp521r1_ge_is_infinity(pubkey)) {
        return 0;
    }

    secp521r1_scalar_inverse_var(&sn, sigs);
    secp521r1_scalar_mul(&u1, &sn, message);
    secp521r1_scalar_mul(&u2, &sn, sigr);

    secp521r1_gej_set_ge(&pubkeyj, pubkey);
    secp521r1_ecmult_gej_var(&pr, &pubkeyj, &u2, &u1);
    if (secp521r1_gej_is_infinity(&pr)) {
        return 0;
    }

    /* Zero-inversion check matching Secp521r1.Jacobian.ecdsa_jac_x_check_iff:
     * (X / Z^2) mod n == r  iff  X == r * Z^2  or  (r + n < p and X == (r + n) * Z^2). */
    secp521r1_scalar_get_b66(c, sigr);
    if (secp521r1_fe_set_b66_limit(&rx, c) && secp521r1_gej_eq_x_var(&rx, &pr)) {
        return 1;
    }

    /* Rare overflow case: r + n < p (probability ~2^-261 on NIST P-521). */
    for (i = 0; i < 9; i++) {
        secp521r1_uint128 acc = secp521r1_u128_from_u64(sigr->d[i]);
        acc = secp521r1_u128_add_u64(acc, SECP521R1_N[i]);
        acc = secp521r1_u128_add_u64(acc, carry);
        sum[i] = secp521r1_u128_lo(acc);
        carry = secp521r1_u128_hi(acc);
    }
    if (carry == 0 && sum[8] <= 0x1ffULL) {
        c[0] = (unsigned char)(sum[8] >> 8);
        c[1] = (unsigned char)(sum[8] & 0xffU);
        for (i = 0; i < 8; i++) {
            secp521r1_write_be64(c + 2 + (size_t)(7 - i) * 8, sum[i]);
        }
        if (secp521r1_fe_set_b66_limit(&rx, c) && secp521r1_gej_eq_x_var(&rx, &pr)) {
            return 1;
        }
    }
    return 0;
}

static int secp521r1_ecdsa_sig_sign(const secp521r1_ecmult_gen_context *ctx, secp521r1_scalar *sigr, secp521r1_scalar *sigs, const secp521r1_scalar *seckey, const secp521r1_scalar *message, const secp521r1_scalar *nonce, int *recid) {
    unsigned char b[66];
    secp521r1_gep rp;
    secp521r1_ge r;
    secp521r1_scalar n;
    int overflow = 0;
    int high;

    secp521r1_ecmult_gen(ctx, &rp, nonce);
    secp521r1_ge_set_gep(&r, &rp);
    secp521r1_fe_normalize(&r.x);
    secp521r1_fe_normalize(&r.y);
    secp521r1_fe_get_b66(b, &r.x);
    secp521r1_scalar_set_b66(sigr, b, &overflow);

    /* sigr (R.x mod n) and recid are public signature outputs. */
    SECP521R1_VALGRIND_DECLASSIFY(sigr, sizeof(*sigr));
    SECP521R1_VALGRIND_DECLASSIFY(&overflow, sizeof(overflow));
    if (secp521r1_scalar_is_zero(sigr)) {
        secp521r1_gep_clear(&rp);
        secp521r1_ge_clear(&r);
        return 0;
    }

    if (recid != NULL) {
        *recid = (overflow ? 2 : 0) | (secp521r1_fe_is_odd(&r.y) ? 1 : 0);
        SECP521R1_VALGRIND_DECLASSIFY(recid, sizeof(*recid));
    }

    secp521r1_scalar_mul(&n, sigr, seckey);
    secp521r1_scalar_add(&n, &n, message);
    secp521r1_scalar_inverse(sigs, nonce);
    secp521r1_scalar_mul(sigs, sigs, &n);
    secp521r1_scalar_clear(&n);
    secp521r1_gep_clear(&rp);
    secp521r1_ge_clear(&r);

    /* sigs is a public signature output. */
    SECP521R1_VALGRIND_DECLASSIFY(sigs, sizeof(*sigs));
    if (secp521r1_scalar_is_zero(sigs)) {
        return 0;
    }

    high = secp521r1_scalar_is_high(sigs);
    secp521r1_scalar_cond_negate(sigs, high);
    if (recid != NULL) {
        *recid ^= high;
    }
    return 1;
}

#endif /* SECP521R1_ECDSA_IMPL_H */
