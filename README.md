# secp521r1

Lean 4 formal specification and executable reference model for NIST P-521 (`secp521r1`) paired with SHA-512 (~260-bit classical security).

This repo lays the verified cryptographic ground for the proposed Bitcoin Cryptography Upgrade: a Merkle tree of Tapscript-like scripts (P2MR), SHRINCS post-quantum signatures as the permanent floor, P-521 ECC leaves (plus hybrid SHRINCS+P-521 leaves and BIP-32/xpub derivation) to ease adoption, and a Tripwire that disables P-521-only leaves without confiscating funds.

Everything here starts as a machine-checked Lean 4 proof before we emit or verify C99 code against it.

## Parameters

- Curve: NIST P-521 (`secp521r1`, SEC 2 v2 / FIPS 186-4), $p = 2^{521} - 1$ ($p \equiv 3 \pmod 4$), $y^2 = x^3 - 3x + b \pmod p$, prime order $n$ (`0x01ff...91386409`), cofactor $h = 1$.
- Hash: FIPS 180-4 SHA-512 (64-byte digest, 128-byte block). Tagged hashes follow `SHA512(SHA512(tag) || SHA512(tag) || msg)` so the double tag digest fills 1 block cleanly.
- Nonces: RFC 6979 HMAC-SHA-512 for ECDSA, and 128-byte counter-expanded tagged SHA-512 mod $n$ for Schnorr and MuSig2 (keeps statistical bias under $2^{-503}$).
- Sizes: 66 bytes for field elements, scalars, and x-only pubkeys (top 7 bits 0); 67 bytes compressed pubkey (`0x02`/`0x03`); 133 bytes uncompressed (`0x04`); 132 bytes compact ECDSA/Schnorr signatures; up to 139 bytes strict ASN.1 DER; 132 bytes ElligatorSwift ($u \parallel t$ decoded via RFC 9380 Simplified SWU with $Z = -4$ as $\text{SWU}(u) + \text{SWU}(t)$).

## What's Proven Today

The Lean 4 package in `proofs/` depends only on standard Lean 4 core. It compiles with **0 `sorry`, 0 custom axioms, and 0 `native_decide`**.

- `proofs/Secp521r1Proofs/Field.lean`: $p = 2^{521} - 1$ arithmetic in 9x58-bit limbs ($8 \times 58 + 57 = 521$). Proves carry-chain bounds, weak and canonical normalization, `uint128_t` overflow freedom for multiplication columns, `feMul`/`feSqr` equivalence mod $p$, halving, canonical negation, Fermat inversion ($2^{521} - 3$) and square-root ($2^{519}$) exponents, portable 64x64→128 multiplication, and 66-byte word pack/unpack roundtrips.
- `proofs/Secp521r1Proofs/Scalar.lean`: $\mathbb{Z}_n$ arithmetic in 9x64-bit limbs using $c = 2^{521} - n < 2^{259}$. Proves limb encodings for $n$, $c$, and $\lfloor n/2 \rfloor$, double-fold 1042-bit reduction (`reduce1042_correct`, `scalarMul_reduce1042_exact`), 66-byte and 64-byte decoding, modular add/neg, low-$s$ canonicalization, Fermat inversion, generator blinding cancellation, and RFC 6979 `bits2int` for P-521.
- `proofs/Secp521r1Proofs/Group.lean`: P-521 curve constants ($b, G_x, G_y$) and generator membership, Renes-Costello-Batina (2015) complete projective formulas (`rcbAdd`, `rcbAddMixed`, `rcbDbl`) on identity/negation/doubling/closure cases for $G$ and $2G$, 4-tooth comb decomposition and 15-point table subset-sum consistency, 4-bit fixed-window and 5-bit wNAF step invariants, RFC 9380 SWU ($Z = -4$) constants and inversion algebra, and ElligatorSwift top-7-bit roundtrips.
- `proofs/Secp521r1Proofs/Protocols.lean`: algebraic completeness over $\mathbb{Z}_n$ for ECDSA sign/verify, ECDSA key recovery, strict DER length bounds, ECDH commutativity, x-only tweaking, Schnorr sign/verify, MuSig2 plain and x-only tweak chains plus partial sign/verify and Schnorr aggregation equivalence, and Silent Payments shared-secret symmetry and labeled scanning.
- `proofs/Main.lean`: executable stdin/stdout reference oracle (`secp521r1_spec`) for differential testing against future implementations.

## Build & Verify

Install the Lean 4 version pinned in `proofs/lean-toolchain` (`leanprover/lean4:v4.36.0`), then build:

```sh
cd proofs
lake build
```

Check that no placeholders or extra axioms slipped in:

```sh
grep -rnE '\b(sorry|admit|axiom|native_decide)\b' proofs/Secp521r1Proofs proofs/Main.lean
```

Run a quick check against the compiled oracle (`proofs/.lake/build/bin/secp521r1_spec`, lowercase 132-hex-char big-endian inputs):

```sh
printf 'pubkey 000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001\n' \
  | proofs/.lake/build/bin/secp521r1_spec
```

Supported oracle commands: `pubkey`, `ecdh`, `tweak_add`, `tweak_mul`, `rcb_add`, `rcb_add_mixed`, `xonly_tweak_add`, `ecdsa_recover`, `ellswift_decode`, `fe_mul`, `scalar_reduce1042`, `ecdsa_verify`, and `schnorr_verify`.

## What's Next

1. **Close the remaining core P-521 proof gaps**: universal `∀ P Q` group-law equivalence for `rcbAdd`, `rcbAddMixed`, and `rcbDbl`; universal curve membership and preimage completeness for `swuMap`; pure Lean 4 SHA-512, HMAC-SHA-512, tagged hashes, and RFC 6979 DRBG; canonical ASN.1 DER encode/decode proofs; kernel verification of the 3 basis comb tooth points (`comb[2]`, `comb[4]`, `comb[8]`).
2. **Formalize the Bitcoin Cryptography Upgrade stack**: BIP-32/xpub homomorphic derivation over P-521 (HMAC-SHA-512), SHRINCS (FIPS 205 stateless fallback plus stateful path and index non-reuse invariants), hybrid SHRINCS+P-521 PQC leaf verification, and P2MR Merkle script trees with PQC/ECC leaf dispatch and Tripwire disabling rules ($d \cdot G = P_{\text{tripwire}}$ shuts off ECC leaves permanently while leaving PQC leaves spendable).
3. **Build and verify C99 against the spec**: generate or verify constant-time C99 field and scalar kernels directly from the Lean 4 limb specs, rebuild the full library modules against `secp521r1_spec` with differential fuzzing, OpenSSL/RFC 6979 cross-checks, benchmarks, and `dudect`/valgrind-ct timing checks.

## Status & License

This is an experimental formal-verification and research project. Don't use it to secure real funds.

Licensed under the [MIT License](LICENSE).
