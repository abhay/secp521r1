#ifndef SECP521R1_ECDSA_H
#define SECP521R1_ECDSA_H

#include <stddef.h>
#include "ecmult.h"
#include "group.h"
#include "scalar.h"

static int secp521r1_ecdsa_sig_parse(secp521r1_scalar *r, secp521r1_scalar *s, const unsigned char *sig, size_t size);
static int secp521r1_ecdsa_sig_serialize(unsigned char *sig, size_t *size, const secp521r1_scalar *r, const secp521r1_scalar *s);
static int secp521r1_ecdsa_sig_verify(const secp521r1_scalar *r, const secp521r1_scalar *s, const secp521r1_ge *pubkey, const secp521r1_scalar *message);
static int secp521r1_ecdsa_sig_sign(const secp521r1_ecmult_gen_context *ctx, secp521r1_scalar *r, secp521r1_scalar *s, const secp521r1_scalar *seckey, const secp521r1_scalar *message, const secp521r1_scalar *nonce, int *recid);

#endif /* SECP521R1_ECDSA_H */
