#ifndef SECP521R1_ECKEY_H
#define SECP521R1_ECKEY_H

#include <stddef.h>
#include "ecmult.h"
#include "group.h"
#include "scalar.h"

static int secp521r1_eckey_pubkey_parse(secp521r1_ge *elem, const unsigned char *pub, size_t size);
static int secp521r1_eckey_pubkey_serialize(secp521r1_ge *elem, unsigned char *pub, size_t *size, int compressed);
static int secp521r1_eckey_privkey_tweak_add(secp521r1_scalar *key, const secp521r1_scalar *tweak);
static int secp521r1_eckey_pubkey_tweak_add(secp521r1_ge *key, const secp521r1_scalar *tweak);
static int secp521r1_eckey_privkey_tweak_mul(secp521r1_scalar *key, const secp521r1_scalar *tweak);
static int secp521r1_eckey_pubkey_tweak_mul(secp521r1_ge *key, const secp521r1_scalar *tweak);

#endif /* SECP521R1_ECKEY_H */
