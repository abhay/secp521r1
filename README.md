# secp521r1

Lean 4 formal specification, executable reference oracle, and verified constant-time C99 library (`libsecp521r1`) for NIST P-521 (`secp521r1`) paired with SHA-512 (~260-bit classical security) and SHA-256 SHRINCS post-quantum signatures.

This repo lays the verified cryptographic ground for the proposed Bitcoin Cryptography Upgrade: a Merkle tree of Tapscript-like scripts (P2MR), SHRINCS post-quantum signatures as the permanent floor, P-521 ECC leaves (plus hybrid SHRINCS+P-521 leaves and BIP-32/xpub derivation) to ease adoption, and a Tripwire that disables P-521-only leaves without confiscating funds.

Everything here starts as a machine-checked Lean 4 proof. Verified curve, scalar, comb, SWU, Tripwire, and SHRINCS constants are emitted directly from Lean into C99, and every C99 module is differentially fuzzed against the Lean oracle.

## Parameters

- Curve: NIST P-521 (`secp521r1`, SEC 2 v2 / FIPS 186-4), $p = 2^{521} - 1$ ($p \equiv 3 \pmod 4$), $y^2 = x^3 - 3x + b \pmod p$, prime order $n$ (`0x01ff...91386409`), cofactor $h = 1$.
- Hash: FIPS 180-4 SHA-512 (64-byte digest, 128-byte block) for P-521 protocols, plus FIPS 180-4 SHA-256 for SHRINCS. Tagged hashes follow `SHA512(SHA512(tag) || SHA512(tag) || msg)` so the double tag digest fills 1 block cleanly.
- Nonces: RFC 6979 HMAC-SHA-512 for ECDSA, and 128-byte counter-expanded tagged SHA-512 mod $n$ for Schnorr, MuSig2, and BIP-32 tweaks (keeps statistical bias under $2^{-503}$).
- Sizes: 66 bytes for field elements, scalars, and x-only pubkeys (top 7 bits 0); 67 bytes compressed pubkey (`0x02`/`0x03`); 133 bytes uncompressed (`0x04`); 132 bytes compact ECDSA/Schnorr signatures; up to 139 bytes strict ASN.1 DER; 132 bytes ElligatorSwift ($u \parallel t$ decoded via RFC 9380 Simplified SWU with $Z = -4$ as $\text{SWU}(u) + \text{SWU}(t)$); 48-byte SHRINCS pubkeys with 548 to 4,619-byte stateful signatures and 5,777-byte stateless fallback signatures.

## What's Proven in Lean 4

The Lean 4 package in `proofs/` depends only on standard Lean 4 core. It compiles with **0 `sorry`, 0 custom axioms, and 0 `native_decide`**.

- `proofs/Secp521r1Proofs/Field.lean`: $p = 2^{521} - 1$ arithmetic in 9x58-bit limbs ($8 \times 58 + 57 = 521$). Proves carry-chain bounds, weak and canonical normalization, `uint128_t` overflow freedom for multiplication columns, `feMul`/`feSqr` equivalence mod $p$, halving, canonical negation, Fermat inversion ($2^{521} - 3$) and square-root ($2^{519}$) exponents, portable 64x64→128 multiplication, and 66-byte word pack/unpack roundtrips.
- `proofs/Secp521r1Proofs/Scalar.lean`, `proofs/Secp521r1Proofs/ScalarInvVar.lean`, and `proofs/Secp521r1Proofs/SafeGCD.lean`: $\mathbb{Z}_n$ arithmetic in 9x64-bit limbs using $c = 2^{521} - n < 2^{259}$, plus constant-time and variable-time Bernstein-Yang `safegcd` (`modinv64` in 9x62-bit signed limbs) over both $p = 2^{521} - 1$ and $n$. Proves limb encodings, double-fold 1042-bit reduction (`reduce1042_correct`, `scalarMul_reduce1042_exact`), 66-byte and 64-byte decoding, modular add/neg, low-$s$ canonicalization, Fermat and binary-GCD inversion, `divsteps62` divisibility/bounds (`divsteps62_divisible`), `updateDE62` modular invariance and `(-2M, M)` range preservation (`updateDE62_sound`, `updateDE62_bounds`), exact `modinv64` soundness (`modinv64_sound_P`, `modinv64_sound_N`), generator blinding cancellation, and RFC 6979 `bits2int` for P-521.
- `proofs/Secp521r1Proofs/ArithIR.lean`: Fiat-Crypto-style verified straight-line arithmetic IR and C99 emitter. Universally proves modular soundness, canonical/weak limb bounds, and `uint64_t`/`uint128_t` overflow freedom for the exact schedules mechanically emitted into `src/arith_generated.h` (`fe_normalize_weak`, `fe_normalize`, `fe_negate`, `fe_sub`, `fe_mul`, symmetric `fe_sqr`, Comba `scalar_reduce_1042`, `scalar_mul`, symmetric `scalar_sqr`, `scalar_add`, and `scalar_negate`).
- `proofs/Secp521r1Proofs/Prime.lean`: 519-step Lucas-Lehmer primality proof for $p = 2^{521} - 1$ (`P_prime`), Fermat's Little Theorem and `feInvNat` inverse correctness, Euler's criterion mod $p$, non-squareness of $Z = -4$, and soundness/completeness of `feSqrtNat`.
- `proofs/Secp521r1Proofs/Group.lean`: P-521 curve constants ($b, G_x, G_y$) and generator membership, Renes-Costello-Batina (2015) complete projective formulas (`rcbAdd`, `rcbAddMixed`, `rcbDbl`), 4-tooth comb decomposition and 15-point table subset-sum consistency, 4-bit fixed-window and 5-bit wNAF step invariants, RFC 9380 SWU ($Z = -4$) constants and inversion algebra, and ElligatorSwift top-7-bit roundtrips.
- `proofs/Secp521r1Proofs/RCB.lean` and `proofs/Secp521r1Proofs/CombWitness.lean`: universal `∀ P Q` equivalence for `rcbAdd`, `rcbAddMixed`, and `rcbDbl` (curve closure, projective congruence, infinity/negation/doubling cases, and agreement with the affine P-521 group law), plus kernel verification of the 4-tooth comb basis points.
- `proofs/Secp521r1Proofs/Comb8.lean` and `proofs/Secp521r1Proofs/Comb8Witness.lean`: 8-tooth signed comb (`d = 66`, 128 precomputed points) scalar recoding (`2s - (2^528 - 1) ≡ a mod n`), 462-step doubling chain for all 7 non-trivial tooth basis points (`2^{66j} G`), kernel verification of all 128 signed comb entries, and all 32 precomputed affine odd multiples of `G` (`1G, 3G, ..., 63G`) for width-7 wNAF verification.
- `proofs/Secp521r1Proofs/Jacobian.lean` and `proofs/Secp521r1Proofs/EcmultConst5.lean`: non-existence of 2-torsion on NIST P-521 via 521-step Frobenius polynomial reduction, universal `∀ P Q` equivalence of Jacobian `a = -3` doubling (`dbl-2001-b`, 3M+5S), mixed addition (`madd-2007-bl`, 7M+4S), full addition (`add-2007-bl`, 11M+5S), and global-Z rescaling against RCB projective formulas, soundness/completeness of zero-inversion ECDSA Jacobian X-coordinate verification (`ecdsa_jac_x_check_iff`), and universal recoding + zero-collision proofs (`ecmultConst5_recode_mod`, `ecmultConst5_no_collision`, `ecmultConst5_precomp_no_collision`, `jacDblBranchless_sound`, `jacAddMixedBranchless_sound`) for constant-time 5-bit signed-odd Jacobian `ecmult_const`.
- `proofs/Secp521r1Proofs/SWU.lean`: universal `∀ u` soundness (`swuMap_onCurve`) and preimage completeness (`swuMap_preimage_complete`) for RFC 9380 Simplified SWU over P-521 with $Z = -4$.
- `proofs/Secp521r1Proofs/DER.lean`: canonical ASN.1 DER encode/decode for P-521 ECDSA signatures (both short-form `< 128` and long-form `0x81 <len>` SEQUENCE lengths), with universal length bounds (`8..139`), roundtrip (`derDecode_derEncode`), and non-malleability (`derEncode_derDecode`).
- `proofs/Secp521r1Proofs/Bech32m.lean`: BIP-350 Bech32m codec and BIP-360 P2MR witness-v2 (`bc1z`/`tb1z`/`bcrt1z`) address encoding/decoding, proving checksum soundness (`bech32mVerifyChecksum_createChecksum`), universal encode/decode roundtrips (`bech32mDecode_encode`, `convertBits5to8_8to5`, `p2mrAddressDecode_encode`), universal single-symbol substitution error detection (`bech32m_detects_single_error`), and exact 62-character `"bc1z"` mainnet format (`p2mrAddressEncode_mainnet_format`).
- `proofs/Secp521r1Proofs/Base58.lean`: Bitcoin Base58, double-SHA-256 Base58Check, and 144-byte P-521 BIP-32 extended key (`xprv5`/`xpub5`/`tprv5`/`tpub5`) serialization/parsing, proving universal roundtrips and canonicity (`base58Decode_encode`, `base58Encode_decode`, `base58CheckDecode_encode`, `base58CheckEncode_decode`, `xprvDecode_encode`) plus exact 202-character `"xprv5"`/`"xpub5"` mainnet prefix and length bounds (`xprv_mainnet_prefix_and_len`, `xpub_mainnet_prefix_and_len`).
- `proofs/Secp521r1Proofs/Hash.lean`: pure Lean 4 SHA-512, tagged SHA-512, HMAC-SHA-512, and RFC 6979 P-521 deterministic nonce generation, with length/range proofs and kernel-checked NIST FIPS 180-4, RFC 4231, and RFC 6979 Appendix A.2.7 vectors.
- `proofs/Secp521r1Proofs/SHA256.lean`: pure Lean 4 SHA-256, HMAC-SHA-256, and MGF1-SHA-256, with padding/length proofs and kernel-checked NIST FIPS 180-4 and RFC 4231 vectors.
- `proofs/Secp521r1Proofs/BIP32.lean`: BIP-32-analog HD key derivation over P-521 using 67-byte compressed pubkeys and wide-output HMAC-SHA-512 tweaks (128 bytes mod $n$, 64-byte chain codes), proving length/range bounds, hardened rejection on public CKD, shared normal derivation between `ckdPriv` and `ckdPub`, and additive homomorphism over $\mathbb{Z}_n$.
- `proofs/Secp521r1Proofs/P2MR.lean`: BIP-360-analog Pay-to-Merkle-Root script trees, keyless control blocks, and the P-521 quantum Tripwire state machine. Proves 32-byte tagged-hash branch commutativity, Merkle proof completeness, control-block roundtrips, NUMS `P_TRIPWIRE` curve membership via SWU, monotone ECC-leaf disabling after trigger + delay, and unconditional PQC-leaf spendability (`p2mr_no_confiscation`).
- `proofs/Secp521r1Proofs/SHRINCS.lean`: SHA-256 SHRINCS post-quantum signatures matching the draft `SHRINCS/shrincs-bip` specification (48-byte public keys, stateful FXMSS + WOTS+C `w = 16` from 548 to 4,619 bytes, stateless FIPS 205 SLH-DSA fallback `h = 45, d = 5, k = 10, a = 13, w = 16` at 5,777 bytes) plus concatenated hybrid SHRINCS + P-521 PQC leaf verification. Proves parameter/length disjointness, `base2b` bounds, universal WOTS-TW and WOTS+C sign-then-verify completeness, WOTS+C constant-sum enforcement (240), FXMSS leaf-selection injectivity, stateful leaf non-reuse with irreversible stateless fallback, and hybrid leaf Tripwire immunity.
- `proofs/Secp521r1Proofs/Protocols.lean`: algebraic completeness over $\mathbb{Z}_n$ for ECDSA sign/verify, ECDSA key recovery, strict DER length bounds, ECDH commutativity, x-only tweaking, Schnorr sign/verify, MuSig2 plain and x-only tweak chains plus partial sign/verify and Schnorr aggregation equivalence, and Silent Payments shared-secret symmetry and labeled scanning.
- `proofs/Main.lean` and `proofs/EmitC.lean`: executable stdin/stdout reference oracle (`secp521r1_spec`) and verified C99 codegen (`emit_c` → `src/spec_generated.h` and `emit_c --arith` → `src/arith_generated.h`).

## C99 Library (`libsecp521r1`)

Zero-dependency strict ISO C99 library built with `-Wall -Wextra -Wpedantic -Wshadow -Wcast-qual -Wstrict-prototypes -Wmissing-prototypes -Werror`. All curve, scalar, comb, SWU, Tripwire, and SHRINCS constants emit from Lean into `src/spec_generated.h`, and the core 9x58 field and 9x64 scalar arithmetic routines emit directly from `ArithIR.lean` into `src/arith_generated.h`.

Modules in `include/` and `src/`:

- **Core P-521 & ECDSA** (`secp521r1.h`): 9x58-bit field arithmetic (parallel-column Lean-extracted `fe_mul`/`fe_sqr`), 9x64-bit scalar arithmetic, constant-time & variable-time 9x62-bit Bernstein-Yang `safegcd` (`modinv64`) field and scalar inversion, blinded constant-time 8-tooth signed comb `ecmult_gen` (128 Lean-emitted points), constant-time 5-bit signed-odd Jacobian `a = -3` `ecmult_const` (16 batch-affine odd multiples + complete RCB final window), variable-time Jacobian `a = -3` Shamir verification (3M+5S doublings, 7M+4S mixed adds, 16 batch-affine multiples of `A` + 32 Lean-emitted affine odd multiples of `G`, zero-inversion ECDSA verification), RFC 6979 HMAC-SHA-512 signing, low-$s$ canonicalization, strict ASN.1 DER codec, and hardware-accelerated SHA-256/SHA-512 (ARMv8 Crypto Extensions with 2-way/4-way interleaved SHA-256 and x86_64 SHA-NI with runtime CPUID dispatch, plus pure C99 fallback via `-DSECP521R1_ENABLE_HW_SHA=OFF`).
- **P-521 protocol modules**: ECDH (`secp521r1_ecdh.h`), ECDSA recovery (`secp521r1_recovery.h`), x-only keys & keypairs (`secp521r1_extrakeys.h`), Schnorr (`secp521r1_schnorrsig.h`), MuSig2 (`secp521r1_musig.h`), Silent Payments (`secp521r1_silentpayments.h`), and ElligatorSwift (`secp521r1_ellswift.h`).
- **Bitcoin Cryptography Upgrade modules**: BIP-32 over P-521 with constant-time Base58Check `xprv5`/`xpub5`/`tprv5`/`tpub5` serialization (`secp521r1_bip32.h`), P2MR script trees, BIP-350 Bech32m `bc1z`/`tb1z`/`bcrt1z` address encoding, & quantum Tripwire (`secp521r1_p2mr.h`), and SHRINCS + concatenated hybrid SHRINCS/P-521 PQC leaf verification (`secp521r1_shrincs.h`).

## Build & Verify

Build the Lean 4 proofs, reference oracle, and C99 constants emitter (requires the Lean 4 version in `proofs/lean-toolchain`, `v4.36.0`):

```sh
cd proofs
lake build
```

Audit zero placeholders, custom axioms, and oracle parity:

```sh
python3 scripts/audit_proofs.py
python3 scripts/check_generated.py
```

Build the C99 library, tests, benchmarks, and constant-time timing harness, then run CTest and check codegen sync:

```sh
cmake -S . -B build -DCMAKE_BUILD_TYPE=Release
cmake --build build -j
ctest --test-dir build --output-on-failure
python3 scripts/check_generated.py
```

Run the Lean 4 differential fuzzer, OpenSSL/RFC 6979/Python cross-verification, benchmarks, Welch's t-test constant-time checks, and (on Linux with `valgrind`) deterministic `ctgrind` taint analysis:

```sh
python3 scripts/diff_fuzz.py
python3 scripts/cross_verify.py
./build/secp521r1_bench
./build/secp521r1_ct_test

# Linux deterministic Valgrind constant-time taint check (also run in CI):
cmake -S . -B build-ctgrind -DCMAKE_BUILD_TYPE=Release -DSECP521R1_ENABLE_VALGRIND_CT=ON
cmake --build build-ctgrind --target secp521r1_valgrind_ctime_test
valgrind --error-exitcode=42 ./build-ctgrind/secp521r1_valgrind_ctime_test
```

## Status & License

This is an experimental formal-verification and research project. Don't use it to secure real funds.

Licensed under the [MIT License](LICENSE).
