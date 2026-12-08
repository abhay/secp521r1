/-
  Executable Lean 4 reference specification oracle (`secp521r1_spec`) for
  differential testing against P-521 implementations.
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Group

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group

def hexDigitVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

def parseHex (s : String) : Nat :=
  s.toList.foldl (fun acc c => acc * 16 + hexDigitVal c) 0

def hexChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def toHexFixed (n : Nat) (nibbles : Nat) : String :=
  go nibbles n []
where
  go : Nat → Nat → List Char → String
  | 0, _, acc => String.ofList acc
  | k + 1, v, acc => go k (v / 16) (hexChar (v % 16) :: acc)

def natToFe (x : Nat) : Fe :=
  ⟨ x % B58,
    (x / 2 ^ 58) % B58,
    (x / 2 ^ 116) % B58,
    (x / 2 ^ 174) % B58,
    (x / 2 ^ 232) % B58,
    (x / 2 ^ 290) % B58,
    (x / 2 ^ 348) % B58,
    (x / 2 ^ 406) % B58,
    (x / 2 ^ 464) % B57 ⟩

def fmtPoint : AffPoint → String
  | .inf => "inf"
  | .pt x y => s!"{toHexFixed x 132} {toHexFixed y 132}"

def handleLine (line : String) : String :=
  let parts := (line.trimAscii.toString.splitOn " ").filter (fun s => !s.isEmpty)
  match parts with
  | ["pubkey", skHex] =>
    let sk := parseHex skHex
    fmtPoint (affScalarMul sk G)
  | ["ecdh", skHex, pxHex, pyHex] =>
    let sk := parseHex skHex
    let pt := AffPoint.pt (parseHex pxHex) (parseHex pyHex)
    fmtPoint (affScalarMul sk pt)
  | ["tweak_add", pxHex, pyHex, twHex] =>
    let pt := AffPoint.pt (parseHex pxHex) (parseHex pyHex)
    let tw := parseHex twHex
    fmtPoint (affAdd pt (affScalarMul tw G))
  | ["tweak_mul", pxHex, pyHex, twHex] =>
    let pt := AffPoint.pt (parseHex pxHex) (parseHex pyHex)
    let tw := parseHex twHex
    fmtPoint (affScalarMul tw pt)
  | ["rcb_add", x1Hex, y1Hex, x2Hex, y2Hex] =>
    let p1 : ProjPoint := ⟨parseHex x1Hex, parseHex y1Hex, 1⟩
    let p2 : ProjPoint := ⟨parseHex x2Hex, parseHex y2Hex, 1⟩
    fmtPoint (projToAff (rcbAdd p1 p2))
  | ["rcb_add_mixed", x1Hex, y1Hex, x2Hex, y2Hex] =>
    let p1 : ProjPoint := ⟨parseHex x1Hex, parseHex y1Hex, 1⟩
    fmtPoint (projToAff (rcbAddMixed p1 (parseHex x2Hex) (parseHex y2Hex)))
  | ["xonly_tweak_add", pxHex, twHex] =>
    let px := parseHex pxHex
    let tw := parseHex twHex
    if px >= P || tw >= N then "err"
    else
      let rhs := fAdd (fSub (fMul (fMul px px) px) (fMul 3 px)) CURVE_B
      match feSqrtNat rhs with
      | none => "err"
      | some py0 =>
        let py := if py0 % 2 == 0 then py0 else fNeg py0
        match affAdd (AffPoint.pt px py) (affScalarMul tw G) with
        | .inf => "inf"
        | .pt ox oy => s!"{toHexFixed ox 132} {toHexFixed oy 132} {oy % 2}"
  | ["ecdsa_recover", rHex, sHex, recidStr, mHex] =>
    let r := parseHex rHex
    let s := parseHex sHex
    let recid := recidStr.toNat!
    let m := parseHex mHex
    if r == 0 || r >= N || s == 0 || s >= N || recid >= 4 then "inf"
    else
      let rx := if recid >= 2 then r + N else r
      if rx >= P then "inf"
      else
        let rhs := fAdd (fSub (fMul (fMul rx rx) rx) (fMul 3 rx)) CURVE_B
        match feSqrtNat rhs with
        | none => "inf"
        | some ry0 =>
          let wantOdd := recid % 2 == 1
          let ry := if (ry0 % 2 == 1) == wantOdd then ry0 else fNeg ry0
          let rInv := modPow r (N - 2) N
          let u1 := (N - (rInv * m) % N) % N
          let u2 := (rInv * s) % N
          fmtPoint (affAdd (affScalarMul u2 (AffPoint.pt rx ry)) (affScalarMul u1 G))
  | ["ellswift_decode", uHex, tHex] =>
    let u := parseHex uHex
    let t := parseHex tHex
    fmtPoint (ellswiftDecode u t)
  | ["fe_mul", aHex, bHex] =>
    let a := parseHex aHex % P
    let b := parseHex bHex % P
    let r := feNormalize (feMul (natToFe a) (natToFe b))
    toHexFixed r.toNat 132
  | ["scalar_reduce1042", pHex] =>
    let p := parseHex pHex
    toHexFixed (reduce1042 p) 132
  | ["ecdsa_verify", rHex, sHex, mHex, pxHex, pyHex] =>
    let r := parseHex rHex
    let s := parseHex sHex
    let m := parseHex mHex
    let pk := AffPoint.pt (parseHex pxHex) (parseHex pyHex)
    if r == 0 || r >= N || s == 0 || s > N_HALF then "0"
    else
      let sInv := modPow s (N - 2) N
      let u1 := (m * sInv) % N
      let u2 := (r * sInv) % N
      match affAdd (affScalarMul u1 G) (affScalarMul u2 pk) with
      | .inf => "0"
      | .pt rx _ => if rx % N == r then "1" else "0"
  | ["schnorr_verify", rxHex, sHex, eHex, pxHex] =>
    let rx := parseHex rxHex
    let s := parseHex sHex
    let e := parseHex eHex
    let px := parseHex pxHex
    if rx >= P || s >= N || px >= P then "0"
    else
      let rhs := fAdd (fSub (fMul (fMul px px) px) (fMul 3 px)) CURVE_B
      match feSqrtNat rhs with
      | none => "0"
      | some py0 =>
        let py := if py0 % 2 == 0 then py0 else fNeg py0
        let pk := AffPoint.pt px py
        let negE := (N - e % N) % N
        match affAdd (affScalarMul s G) (affScalarMul negE pk) with
        | .inf => "0"
        | .pt rrx rry => if rry % 2 == 0 && rrx == rx then "1" else "0"
  | _ => "err"

partial def repl (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  stdout.putStrLn (handleLine line)
  stdout.flush
  repl stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repl stdin stdout
