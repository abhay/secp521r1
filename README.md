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
- `proofs/Secp521r1Proofs/Prime.lean`: 519-step Lucas-Lehmer primality proof for $p = 2^{521} - 1$ (`P_prime`), Fermat's Little Theorem and `feInvNat` inverse correctness, Euler's criterion mod $p$, non-squareness of $Z = -4$, and soundness/completeness of `feSqrtNat`.
- `proofs/Secp521r1Proofs/Group.lean`: P-521 curve constants ($b, G_x, G_y$) and generator membership, Renes-Costello-Batina (2015) complete projective formulas (`rcbAdd`, `rcbAddMixed`, `rcbDbl`), 4-tooth comb decomposition and 15-point table subset-sum consistency, 4-bit fixed-window and 5-bit wNAF step invariants, RFC 9380 SWU ($Z = -4$) constants and inversion algebra, and ElligatorSwift top-7-bit roundtrips.
- `proofs/Secp521r1Proofs/RCB.lean` and `proofs/Secp521r1Proofs/CombWitness.lean`: universal `∀ P Q` equivalence for `rcbAdd`, `rcbAddMixed`, and `rcbDbl` (curve closure, projective congruence, infinity/negation/doubling cases, and agreement with the affine P-521 group law), plus kernel verification of the 3 non-trivial comb basis points (`comb[2] = 2^131 * G`, `comb[4] = 2^262 * G`, `comb[8] = 2^393 * G`).
- `proofs/Secp521r1Proofs/SWU.lean`: universal `∀ u` soundness (`swuMap_onCurve`) and preimage completeness (`swuMap_preimage_complete`) for RFC 9380 Simplified SWU over P-521 with $Z = -4$.
- `proofs/Secp521r1Proofs/DER.lean`: canonical ASN.1 DER encode/decode for P-521 ECDSA signatures (both short-form `< 128` and long-form `0x81 <len>` SEQUENCE lengths), with universal length bounds (`8..139`), roundtrip (`derDecode_derEncode`), and non-malleability (`derEncode_derDecode`).
- `proofs/Secp521r1Proofs/Hash.lean`: pure Lean 4 SHA-512, tagged SHA-512, HMAC-SHA-512, and RFC 6979 P-521 deterministic nonce generation, with length/range proofs and kernel-checked NIST FIPS 180-4, RFC 4231, and RFC 6979 Appendix A.2.7 vectors.
- `proofs/Secp521r1Proofs/SHA256.lean`: pure Lean 4 SHA-256, HMAC-SHA-256, and MGF1-SHA-256, with padding/length proofs and kernel-checked NIST FIPS 180-4 and RFC 4231 vectors.
- `proofs/Secp521r1Proofs/BIP32.lean`: BIP-32-analog HD key derivation over P-521 using 67-byte compressed pubkeys and wide-output HMAC-SHA-512 tweaks (128 bytes mod $n$, 64-byte chain codes), proving length/range bounds, hardened rejection on public CKD, shared normal derivation between `ckdPriv` and `ckdPub`, and additive homomorphism over $\mathbb{Z}_n$.
- `proofs/Secp521r1Proofs/P2MR.lean`: BIP-360-analog Pay-to-Merkle-Root script trees, keyless control blocks, and the P-521 quantum Tripwire state machine. Proves 32-byte tagged-hash branch commutativity, Merkle proof completeness, control-block roundtrips, NUMS `P_TRIPWIRE` curve membership via SWU, monotone ECC-leaf disabling after trigger + delay, and unconditional PQC-leaf spendability (`p2mr_no_confiscation`).
- `proofs/Secp521r1Proofs/SHRINCS.lean`: SHA-256 SHRINCS post-quantum signatures matching the draft `SHRINCS/shrincs-bip` specification (48-byte public keys, stateful FXMSS + WOTS+C `w = 16` from 548 to 4,619 bytes, stateless FIPS 205 SLH-DSA fallback `h = 45, d = 5, k = 10, a = 13, w = 16` at 5,777 bytes) plus concatenated hybrid SHRINCS + P-521 PQC leaf verification. Proves parameter/length disjointness, `base2b` bounds, universal WOTS-TW and WOTS+C sign-then-verify completeness, WOTS+C constant-sum enforcement (240), FXMSS leaf-selection injectivity, stateful leaf non-reuse with irreversible stateless fallback, and hybrid leaf Tripwire immunity.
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

Supported oracle commands: `pubkey`, `ecdh`, `tweak_add`, `tweak_mul`, `rcb_add`, `rcb_add_mixed`, `xonly_tweak_add`, `ecdsa_sign`, `ecdsa_verify`, `ecdsa_recover`, `schnorr_verify`, `ellswift_decode`, `fe_mul`, `scalar_reduce1042`, `sha512`, `tagged_sha512`, `hmac_sha512`, `rfc6979_k`, `der_encode`, `der_decode`, `bip32_master`, `bip32_ckd_priv`, `bip32_ckd_pub`, `p2mr_leaf_hash`, `p2mr_branch_hash`, `sha256`, `hmac_sha256`, `shrincs_sf_root`, `shrincs_keygen`, `shrincs_sign`, `shrincs_verify`, and `hybrid_pqc_verify`.

## What's Next

- **Build and verify C99 against the spec**: generate or verify constant-time C99 field, scalar, P-521 group, BIP-32, P2MR/Tripwire, and SHRINCS kernels directly from the Lean 4 specs, with differential fuzzing against `secp521r1_spec`, OpenSSL/RFC 6979/SHRINCS cross-checks, benchmarks, and `dudect`/valgrind-ct timing checks.

## Status & License

This is an experimental formal-verification and research project. Don't use it to secure real funds.

Licensed under the [MIT License](LICENSE).
