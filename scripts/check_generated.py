#!/usr/bin/env python3
"""Verify src/spec_generated.h matches proofs/.lake/build/bin/emit_c byte-for-byte."""

import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EMIT_BIN = os.path.join(ROOT, "proofs", ".lake", "build", "bin", "emit_c")
GEN_HDR = os.path.join(ROOT, "src", "spec_generated.h")


def main() -> int:
    if not os.path.exists(EMIT_BIN):
        print(f"ERROR: {EMIT_BIN} not found; run `lake --dir=proofs build emit_c` first.", file=sys.stderr)
        return 1
    expected = subprocess.check_output([EMIT_BIN])
    with open(GEN_HDR, "rb") as f:
        actual = f.read()
    if actual != expected:
        print("ERROR: src/spec_generated.h is out of sync with Lean 4 `emit_c`!", file=sys.stderr)
        return 1
    print("[PASS] src/spec_generated.h matches Lean 4 `emit_c` byte-for-byte.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
