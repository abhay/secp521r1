# Security Policy

## Reporting a Vulnerability

Please **do not** open public GitHub issues for security vulnerabilities, side-channel leaks, soundness bugs in Lean 4 proofs, or cryptographic implementation flaws.

Report suspected vulnerabilities privately using [GitHub Security Advisories](https://github.com/abhay/secp521r1/security/advisories/new).

When reporting, please include:

- Affected component (`libsecp521r1` module, header, or `proofs/` file) and commit hash.
- A minimal reproducer or proof of concept (inputs, build flags, platform/compiler).
- Impact assessment (e.g., key recovery, signature forgery, secret-dependent branch/memory access, undefined behavior, or proof/codegen mismatch).

## Scope & Security Model

`secp521r1` is a zero-dependency C99 cryptographic library and Lean 4 formal specification covering NIST P-521 (`secp521r1`), SHA-512/SHA-256, ECDSA, Schnorr, MuSig2, Silent Payments, ElligatorSwift, BIP-32, P2MR/Tripwire, and SHRINCS post-quantum signatures.

Security invariants in scope include:

- **Constant-time secret handling:** secret keys, nonces, seeds, and private derivations must execute without secret-dependent branches or secret-indexed memory accesses (verified continuously via Valgrind `ctgrind` taint analysis and Welch's t-test timing checks).
- **Memory safety & strict ISO C99:** zero undefined behavior, buffer overflows, or missing secret zeroization (`secp521r1_memclear_explicit`).
- **Formal proof & codegen integrity:** `proofs/` must compile against standard Lean 4 core with zero `sorry`, `admit`, custom `axiom`, or `native_decide`, and `src/spec_generated.h` / `src/arith_generated.h` must match `emit_c` output byte-for-byte.

## Deployment Status

This repository has not yet undergone an independent third-party cryptographic audit. Do not use it to secure high-value production funds without independent review.
