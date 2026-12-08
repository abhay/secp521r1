#ifndef SECP521R1_ECKEY_IMPL_H
#define SECP521R1_ECKEY_IMPL_H

#include "eckey.h"
#include "ecmult.h"
#include "field.h"
#include "group.h"
#include "scalar.h"

static int secp521r1_eckey_pubkey_parse(secp521r1_ge *elem, const unsigned char *pub, size_t size) {
    if (size == 67 && (pub[0] == 0x02 || pub[0] == 0x03)) {
        secp521r1_fe x;
        if (!secp521r1_fe_set_b66_limit(&x, pub + 1)) {
            return 0;
        }
        return secp521r1_ge_set_xo_var(elem, &x, pub[0] == 0x03);
    } else if (size == 133 && (pub[0] == 0x04 || pub[0] == 0x06 || pub[0] == 0x07)) {
        secp521r1_fe x, y;
        if (!secp521r1_fe_set_b66_limit(&x, pub + 1) ||
            !secp521r1_fe_set_b66_limit(&y, pub + 67)) {
            return 0;
        }
        secp521r1_ge_set_xy(elem, &x, &y);
        if ((pub[0] == 0x06 || pub[0] == 0x07) && secp521r1_fe_is_odd(&y) != (pub[0] == 0x07)) {
            return 0;
        }
        return secp521r1_ge_is_valid_var(elem);
    }
    return 0;
}

static int secp521r1_eckey_pubkey_serialize(secp521r1_ge *elem, unsigned char *pub, size_t *size, int compressed) {
    if (secp521r1_ge_is_infinity(elem)) {
        return 0;
    }
    secp521r1_fe_normalize(&elem->x);
    secp521r1_fe_normalize(&elem->y);
    secp521r1_fe_get_b66(pub + 1, &elem->x);
    if (compressed) {
        *size = 67;
        pub[0] = secp521r1_fe_is_odd(&elem->y) ? 0x03 : 0x02;
    } else {
        *size = 133;
        pub[0] = 0x04;
        secp521r1_fe_get_b66(pub + 67, &elem->y);
    }
    return 1;
}

static int secp521r1_eckey_privkey_tweak_add(secp521r1_scalar *key, const secp521r1_scalar *tweak) {
    secp521r1_scalar_add(key, key, tweak);
    return !secp521r1_scalar_is_zero(key);
}

static int secp521r1_eckey_pubkey_tweak_add(secp521r1_ge *key, const secp521r1_scalar *tweak) {
    secp521r1_gep pt;
    secp521r1_scalar one;
    secp521r1_gep_set_ge(&pt, key);
    secp521r1_scalar_set_int(&one, 1);
    secp521r1_ecmult(&pt, &pt, &one, tweak);
    if (secp521r1_gep_is_infinity(&pt)) {
        return 0;
    }
    secp521r1_ge_set_gep(key, &pt);
    return 1;
}

static int secp521r1_eckey_privkey_tweak_mul(secp521r1_scalar *key, const secp521r1_scalar *tweak) {
    if (secp521r1_scalar_is_zero(tweak)) {
        return 0;
    }
    secp521r1_scalar_mul(key, key, tweak);
    return !secp521r1_scalar_is_zero(key);
}

static int secp521r1_eckey_pubkey_tweak_mul(secp521r1_ge *key, const secp521r1_scalar *tweak) {
    secp521r1_gep pt;
    if (secp521r1_scalar_is_zero(tweak)) {
        return 0;
    }
    secp521r1_ecmult_const(&pt, key, tweak);
    if (secp521r1_gep_is_infinity(&pt)) {
        return 0;
    }
    secp521r1_ge_set_gep(key, &pt);
    return 1;
}

#endif /* SECP521R1_ECKEY_IMPL_H */
