#!/usr/bin/env python3
"""Verify src/spec_generated.h and src/arith_generated.h match Lean 4 `emit_c` byte-for-byte."""

import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EMIT_BIN = os.path.join(ROOT, "proofs", ".lake", "build", "bin", "emit_c")

GENERATED_TARGETS = (
    ([], os.path.join(ROOT, "src", "spec_generated.h"), "src/spec_generated.h"),
    (["--arith"], os.path.join(ROOT, "src", "arith_generated.h"), "src/arith_generated.h"),
)


def main() -> int:
    if not os.path.exists(EMIT_BIN):
        print(f"ERROR: {EMIT_BIN} not found; run `cd proofs && lake build emit_c` first.", file=sys.stderr)
        return 1
    for args, path, label in GENERATED_TARGETS:
        expected = subprocess.check_output([EMIT_BIN, *args])
        if not os.path.exists(path):
            print(f"ERROR: {label} missing!", file=sys.stderr)
            return 1
        with open(path, "rb") as f:
            actual = f.read()
        if actual != expected:
            print(f"ERROR: {label} is out of sync with Lean 4 `emit_c {' '.join(args)}`!", file=sys.stderr)
            return 1
        print(f"[PASS] {label} matches Lean 4 `emit_c` byte-for-byte.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
