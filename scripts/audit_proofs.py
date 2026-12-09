#!/usr/bin/env python3
"""Audit Lean 4 proof sources, theorem axioms, and the compiled oracle binary."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
PROOFS_DIR = REPO_ROOT / "proofs"

FORBIDDEN_TOKENS = ("sorry", "admit", "axiom", "native_decide")
FORBIDDEN_AXIOMS = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")

ROOT_LEAN_FILES = (
    PROOFS_DIR / "Secp521r1Proofs.lean",
    PROOFS_DIR / "Main.lean",
    PROOFS_DIR / "EmitC.lean",
)

FLAGSHIP_THEOREMS = (
    "Secp521r1.Prime.P_prime",
    "Secp521r1.ArithIR.feNormWeakIR_correct",
    "Secp521r1.ArithIR.feNormIR_correct",
    "Secp521r1.ArithIR.feNegateIR_correct",
    "Secp521r1.ArithIR.feSubIR_correct",
    "Secp521r1.ArithIR.feMulIR_correct",
    "Secp521r1.ArithIR.feSqrIR_correct",
    "Secp521r1.ArithIR.scalarAddIR_correct",
    "Secp521r1.ArithIR.scalarNegateIR_correct",
    "Secp521r1.ArithIR.scalarReduce1042IR_exact",
    "Secp521r1.ArithIR.scalarMulReduceIR_correct",
    "Secp521r1.ArithIR.scalarSqrReduceIR_correct",
    "Secp521r1.ScalarInvVar.binGcdInvLoop_sound",
    "Secp521r1.ScalarInvVar.scalarInvVar_sound",
    "Secp521r1.ScalarInvVar.scalarInvVar_unique",
    "Secp521r1.ScalarInvVar.modHalfNIter_sound",
    "Secp521r1.SafeGCD.p_inv62_exact",
    "Secp521r1.SafeGCD.n_inv62_exact",
    "Secp521r1.SafeGCD.divsteps62_divisible",
    "Secp521r1.SafeGCD.updateDE62_sound",
    "Secp521r1.SafeGCD.updateDE62_bounds",
    "Secp521r1.SafeGCD.modinv64_sound_P",
    "Secp521r1.SafeGCD.modinv64_sound_N",
    "Secp521r1.RCB.rcbAdd_matches_affAdd_distinct",
    "Secp521r1.RCB.comb_basis_8_exact",
    "Secp521r1.Comb8.comb8_horner_recode_mod",
    "Secp521r1.Comb8.comb8_basis_exact",
    "Secp521r1.Comb8.comb8_entry_step_exact",
    "Secp521r1.Comb8.preG_entry_step_exact",
    "Secp521r1.Jacobian.curve_no_2torsion",
    "Secp521r1.Jacobian.jacDbl_sound",
    "Secp521r1.Jacobian.jacAdd_sound",
    "Secp521r1.Jacobian.jacAddMixed_sound",
    "Secp521r1.Jacobian.ecdsa_jac_x_check_iff",
    "Secp521r1.EcmultConst5.ecmultConst5_recode_mod",
    "Secp521r1.EcmultConst5.ecmultConst5_no_collision",
    "Secp521r1.EcmultConst5.ecmultConst5_precomp_no_collision",
    "Secp521r1.EcmultConst5.jacDblBranchless_sound",
    "Secp521r1.EcmultConst5.jacAddMixedBranchless_sound",
    "Secp521r1.SWU.swuMap_onCurve",
    "Secp521r1.DER.derDecode_derEncode",
    "Secp521r1.Bech32m.bech32mVerifyChecksum_createChecksum",
    "Secp521r1.Bech32m.bech32mDecode_encode",
    "Secp521r1.Bech32m.bech32m_detects_single_error",
    "Secp521r1.Bech32m.convertBits5to8_8to5",
    "Secp521r1.Bech32m.p2mrAddressDecode_encode",
    "Secp521r1.Bech32m.p2mrAddressEncode_mainnet_format",
    "Secp521r1.Base58.base58Decode_encode",
    "Secp521r1.Base58.base58Encode_decode",
    "Secp521r1.Base58.base58CheckDecode_encode",
    "Secp521r1.Base58.base58CheckEncode_decode",
    "Secp521r1.Base58.xprvDecode_encode",
    "Secp521r1.Base58.xprv_mainnet_prefix_and_len",
    "Secp521r1.Base58.xpub_mainnet_prefix_and_len",
    "Secp521r1.P2MR.p2mr_no_confiscation",
    "Secp521r1.SHRINCS.wotsC_pubkey_from_sign",
    "Secp521r1.SHRINCS.hybrid_pqc_leaf_immune_to_tripwire",
)

# NIST FIPS 180-4 empty-message digests for oracle binary smoke verification.
EMPTY_SHA256_HEX = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
EMPTY_SHA512_HEX = (
    "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce"
    "47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
)
ORACLE_SMOKE_VECTORS = (
    ("sha256", EMPTY_SHA256_HEX),
    ("sha512", EMPTY_SHA512_HEX),
)


def strip_lean_comments_and_strings(src: str) -> str:
    """Replace Lean comments (`--`, nested `/- ... -/`) and string literals with spaces."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                out.append("  ")
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif src[i] == '"':
                in_str = False
                out.append('"')
                i += 1
            else:
                out.append("\n" if src[i] == "\n" else " ")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                out.append("  ")
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    out.append(" ")
                    i += 1
            elif src[i] == '"':
                in_str = True
                out.append('"')
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def audit_source_tokens() -> None:
    pattern = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")
    files = sorted((PROOFS_DIR / "Secp521r1Proofs").glob("*.lean")) + list(ROOT_LEAN_FILES)
    violations: list[str] = []
    for path in files:
        stripped = strip_lean_comments_and_strings(path.read_text(encoding="utf-8"))
        for lineno, line in enumerate(stripped.splitlines(), 1):
            for match in pattern.finditer(line):
                rel = path.relative_to(REPO_ROOT)
                violations.append(f"{rel}:{lineno}: forbidden token `{match.group(0)}`")
    if violations:
        raise SystemExit("\n".join(violations))
    print(f"[PASS] Source audit ({len(files)} Lean files): 0 {', 0 '.join(FORBIDDEN_TOKENS)}")


def audit_theorem_axioms() -> None:
    snippet = "import Secp521r1Proofs\n" + "\n".join(
        f"#print axioms {thm}" for thm in FLAGSHIP_THEOREMS
    ) + "\n"
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        cwd=PROOFS_DIR,
        input=snippet,
        text=True,
        capture_output=True,
        check=True,
    )
    output = proc.stdout + proc.stderr
    print(output.strip())
    for bad in FORBIDDEN_AXIOMS:
        if bad in output:
            raise SystemExit(f"ERROR: Forbidden axiom `{bad}` detected in theorem axioms")
    print(f"[PASS] Axiom audit ({len(FLAGSHIP_THEOREMS)} flagship theorems): clean")


def audit_oracle_smoke() -> None:
    stdin_payload = "".join(f"{cmd}\n" for cmd, _ in ORACLE_SMOKE_VECTORS)
    proc = subprocess.run(
        ["lake", "exe", "secp521r1_spec"],
        cwd=PROOFS_DIR,
        input=stdin_payload,
        text=True,
        capture_output=True,
        check=True,
    )
    lines = [line.strip() for line in proc.stdout.splitlines() if line.strip()]
    expected = [digest for _, digest in ORACLE_SMOKE_VECTORS]
    if lines != expected:
        raise SystemExit(f"ERROR: Oracle smoke mismatch:\n  got:      {lines}\n  expected: {expected}")
    print(f"[PASS] Oracle smoke ({len(ORACLE_SMOKE_VECTORS)} FIPS 180-4 empty vectors): exact match")


def main() -> int:
    audit_source_tokens()
    audit_theorem_axioms()
    audit_oracle_smoke()
    return 0


if __name__ == "__main__":
    sys.exit(main())
