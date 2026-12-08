/-
  Executable Lean 4 reference specification oracle (`secp521r1_spec`) for
  differential testing against P-521 implementations.
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Group
import Secp521r1Proofs.DER
import Secp521r1Proofs.Hash
import Secp521r1Proofs.SHA256
import Secp521r1Proofs.BIP32
import Secp521r1Proofs.P2MR
import Secp521r1Proofs.SHRINCS
import Secp521r1Proofs.Bech32m
import Secp521r1Proofs.Base58

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.DER
open Secp521r1.Hash
open Secp521r1.SHA256
open Secp521r1.BIP32
open Secp521r1.P2MR
open Secp521r1.SHRINCS
open Secp521r1.Bech32m
open Secp521r1.Base58

def hexDigitVal (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

def parseHexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else none

def parseHexBytes? (s : String) : Option (List UInt8) :=
  go s.toList
where
  go : List Char → Option (List UInt8)
    | [] => some []
    | c1 :: c2 :: rest => do
      let hi ← parseHexNibble? c1
      let lo ← parseHexNibble? c2
      let tail ← go rest
      return UInt8.ofNat (hi * 16 + lo) :: tail
    | _ => none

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
  | ["sha512"] =>
    bytesToHex (sha512 [])
  | ["sha512", msgHex] =>
    match parseHexBytes? msgHex with
    | some msg => bytesToHex (sha512 msg)
    | none => "err"
  | ["tagged_sha512", tagHex] =>
    match parseHexBytes? tagHex with
    | some tag => bytesToHex (taggedSha512 tag [])
    | none => "err"
  | ["tagged_sha512", tagHex, msgHex] =>
    match parseHexBytes? tagHex, parseHexBytes? msgHex with
    | some tag, some msg => bytesToHex (taggedSha512 tag msg)
    | _, _ => "err"
  | ["hmac_sha512", keyHex] =>
    match parseHexBytes? keyHex with
    | some key => bytesToHex (hmacSha512 key [])
    | none => "err"
  | ["hmac_sha512", keyHex, msgHex] =>
    match parseHexBytes? keyHex, parseHexBytes? msgHex with
    | some key, some msg => bytesToHex (hmacSha512 key msg)
    | _, _ => "err"
  | ["rfc6979_k", skHex, hashHex] =>
    let sk := parseHex skHex
    match parseHexBytes? hashHex with
    | none => "err"
    | some hBytes =>
      if sk == 0 || sk >= N then "err"
      else
        match rfc6979NonceP521 (natToBeBytesFixed 66 sk) hBytes with
        | some k => toHexFixed k 132
        | none => "err"
  | ["ecdsa_sign", skHex, hashHex] =>
    let sk := parseHex skHex
    match parseHexBytes? hashHex with
    | none => "err"
    | some hBytes =>
      if sk == 0 || sk >= N then "err"
      else
        match rfc6979NonceP521 (natToBeBytesFixed 66 sk) hBytes with
        | none => "err"
        | some k =>
          match affScalarMul k G with
          | .inf => "err"
          | .pt rx _ =>
            let r := rx % N
            let z := bits2intP521 hBytes % N
            let kInv := modPow k (N - 2) N
            let s0 := (kInv * ((z + r * sk) % N)) % N
            if r == 0 || s0 == 0 then "err"
            else
              let s := if s0 > N_HALF then N - s0 else s0
              s!"{toHexFixed r 132} {toHexFixed s 132}"
  | ["der_encode", rHex, sHex] =>
    let r := parseHex rHex
    let s := parseHex sHex
    if r == 0 || r >= N || s == 0 || s >= N then "err"
    else bytesToHex (derEncode r s)
  | ["der_decode", derHex] =>
    match parseHexBytes? derHex with
    | none => "err"
    | some bs =>
      match derDecode bs with
      | some (r, s) => s!"{toHexFixed r 132} {toHexFixed s 132}"
      | none => "err"
  | ["bip32_master", seedHex] =>
    match parseHexBytes? seedHex with
    | none => "err"
    | some seed =>
      match masterFromSeed seed with
      | some xprv => s!"{toHexFixed xprv.key 132} {bytesToHex xprv.chainCode}"
      | none => "err"
  | ["bip32_ckd_priv", skHex, chainHex, idxStr] =>
    match parseHexBytes? chainHex, idxStr.toNat? with
    | some chain, some idx =>
      let parent : ExtPrivKey := ⟨parseHex skHex, chain, 0, List.replicate 4 0, 0⟩
      match ckdPriv parent idx with
      | some child => s!"{toHexFixed child.key 132} {bytesToHex child.chainCode}"
      | none => "err"
    | _, _ => "err"
  | ["bip32_ckd_pub", pxHex, pyHex, chainHex, idxStr] =>
    match parseHexBytes? chainHex, idxStr.toNat? with
    | some chain, some idx =>
      let parent : ExtPubKey := ⟨AffPoint.pt (parseHex pxHex) (parseHex pyHex), chain, 0, List.replicate 4 0, 0⟩
      match ckdPub parent idx with
      | some child =>
        match child.pub with
        | .inf => "err"
        | .pt cx cy => s!"{toHexFixed cx 132} {toHexFixed cy 132} {bytesToHex child.chainCode}"
      | none => "err"
    | _, _ => "err"
  | ["p2mr_leaf_hash", verHex] =>
    match parseHexBytes? verHex with
    | some [ver] => bytesToHex (p2mrLeafHash ver [])
    | _ => "err"
  | ["p2mr_leaf_hash", verHex, scriptHex] =>
    match parseHexBytes? verHex, parseHexBytes? scriptHex with
    | some [ver], some script => bytesToHex (p2mrLeafHash ver script)
    | _, _ => "err"
  | ["p2mr_branch_hash", aHex, bHex] =>
    match parseHexBytes? aHex, parseHexBytes? bHex with
    | some a, some b =>
      if a.length == 32 && b.length == 32 then
        bytesToHex (p2mrBranchHash a b)
      else "err"
    | _, _ => "err"
  | ["sha256"] =>
    bytesToHex (sha256 [])
  | ["sha256", msgHex] =>
    match parseHexBytes? msgHex with
    | some msg => bytesToHex (sha256 msg)
    | none => "err"
  | ["hmac_sha256", keyHex] =>
    match parseHexBytes? keyHex with
    | some key => bytesToHex (hmacSha256 key [])
    | none => "err"
  | ["hmac_sha256", keyHex, msgHex] =>
    match parseHexBytes? keyHex, parseHexBytes? msgHex with
    | some key, some msg => bytesToHex (hmacSha256 key msg)
    | _, _ => "err"
  | ["shrincs_sf_root", skSeedHex, pkSeedHex, shapeStr, depthStr] =>
    match parseHexBytes? skSeedHex, parseHexBytes? pkSeedHex, shapeStr.toNat?, depthStr.toNat? with
    | some skSeed, some pkSeed, some shape, some depth =>
      if shape < 256 && depth < 256 then
        match shrincsSfRootGen skSeed pkSeed (UInt8.ofNat shape) (UInt8.ofNat depth) with
        | some root => bytesToHex root
        | none => "err"
      else "err"
    | _, _, _, _ => "err"
  | ["shrincs_keygen", seedHex, shapeStr, depthStr] =>
    match parseHexBytes? seedHex, shapeStr.toNat?, depthStr.toNat? with
    | some seed, some shape, some depth =>
      if shape < 256 && depth < 256 then
        match shrincsKeygen seed (UInt8.ofNat shape) (UInt8.ofNat depth) with
        | some (sk, pk) => s!"{bytesToHex sk} {bytesToHex pk}"
        | none => "err"
      else "err"
    | _, _, _ => "err"
  | ["shrincs_sign", msgHex, ctxHex, skHex, ctrStr] =>
    let msgOpt := if msgHex == "-" then some [] else parseHexBytes? msgHex
    let ctxOpt := if ctxHex == "-" then some [] else parseHexBytes? ctxHex
    let ctrOpt : Option (Option Nat) :=
      if ctrStr == "none" || ctrStr == "-" then some none
      else ctrStr.toNat?.map some
    match msgOpt, ctxOpt, parseHexBytes? skHex, ctrOpt with
    | some msg, some ctx, some sk, some ctr =>
      match shrincsSign msg ctx sk ctr none with
      | some sig => bytesToHex sig
      | none => "err"
    | _, _, _, _ => "err"
  | ["shrincs_verify", msgHex, sigHex, ctxHex, pkHex] =>
    let msgOpt := if msgHex == "-" then some [] else parseHexBytes? msgHex
    let ctxOpt := if ctxHex == "-" then some [] else parseHexBytes? ctxHex
    match msgOpt, parseHexBytes? sigHex, ctxOpt, parseHexBytes? pkHex with
    | some msg, some sig, some ctx, some pk =>
      if shrincsVerify msg sig ctx pk then "1" else "0"
    | _, _, _, _ => "err"
  | ["hybrid_pqc_verify", shrincsPkHex, p521PxHex, msgHex, ctxHex, shrincsSigHex, p521RxHex, p521SHex] =>
    let msgOpt := if msgHex == "-" then some [] else parseHexBytes? msgHex
    let ctxOpt := if ctxHex == "-" then some [] else parseHexBytes? ctxHex
    match parseHexBytes? shrincsPkHex, msgOpt, ctxOpt, parseHexBytes? shrincsSigHex with
    | some spk, some msg, some ctx, some ssig =>
      let pk : HybridPqcPubKey := ⟨spk, parseHex p521PxHex⟩
      let sig : HybridPqcSig := ⟨ssig, parseHex p521RxHex, parseHex p521SHex⟩
      if verifyHybridPqcLeaf pk msg ctx sig then "1" else "0"
    | _, _, _, _ => "err"
  | ["bech32m_encode", hrp, dataHex] =>
    let dataOpt := if dataHex == "-" then some [] else parseHexBytes? dataHex
    match dataOpt with
    | none => "err"
    | some bs =>
      match bech32mEncode hrp (bs.map UInt8.toNat) with
      | some encoded => encoded
      | none => "err"
  | ["bech32m_decode", str] =>
    match bech32mDecode str with
    | none => "err"
    | some (hrp, data5) =>
      if data5.isEmpty then s!"{hrp} -"
      else s!"{hrp} {bytesToHex (data5.map UInt8.ofNat)}"
  | ["p2mr_addr_encode", hrp, rootHex] =>
    match parseHexBytes? rootHex with
    | none => "err"
    | some root =>
      match p2mrAddressEncode hrp root with
      | some addr => addr
      | none => "err"
  | ["p2mr_addr_decode", expectedHrp, addr] =>
    match p2mrAddressDecode expectedHrp addr with
    | some root => bytesToHex root
    | none => "err"
  | ["base58check_encode", payHex] =>
    let payOpt := if payHex == "-" then some [] else parseHexBytes? payHex
    match payOpt with
    | some payload => base58CheckEncode payload
    | none => "err"
  | ["base58check_decode", str] =>
    match base58CheckDecode str with
    | none => "err"
    | some payload => if payload.isEmpty then "-" else bytesToHex payload
  | ["bip32_xprv_encode", verHex, depthStr, fpHex, childStr, chainHex, skHex] =>
    match parseHexBytes? verHex, depthStr.toNat?, parseHexBytes? fpHex,
          childStr.toNat?, parseHexBytes? chainHex, parseHexBytes? skHex with
    | some verBs, some depth, some fpBs, some childNum, some chainBs, some skBs =>
      if verBs.length == 4 && fpBs.length == 4 && chainBs.length == 64 && skBs.length == 66 then
        let ver := beBytesToNat verBs
        let sk := beBytesToNat skBs
        let xprv : ExtPrivKey := ⟨sk, chainBs, depth, fpBs, childNum⟩
        match xprvEncode ver xprv with
        | some s => s
        | none => "err"
      else "err"
    | _, _, _, _, _, _ => "err"
  | ["bip32_xprv_decode", str] =>
    match xprvDecode str with
    | none => "err"
    | some (ver, xprv) =>
      s!"{toHexFixed ver 8} {xprv.depth} {bytesToHex xprv.parentFp} {xprv.childNum} {bytesToHex xprv.chainCode} {toHexFixed xprv.key 132}"
  | ["bip32_xpub_encode", verHex, depthStr, fpHex, childStr, chainHex, pxHex, pyHex] =>
    match parseHexBytes? verHex, depthStr.toNat?, parseHexBytes? fpHex,
          childStr.toNat?, parseHexBytes? chainHex, parseHexBytes? pxHex, parseHexBytes? pyHex with
    | some verBs, some depth, some fpBs, some childNum, some chainBs, some pxBs, some pyBs =>
      if verBs.length == 4 && fpBs.length == 4 && chainBs.length == 64 &&
         pxBs.length == 66 && pyBs.length == 66 then
        let ver := beBytesToNat verBs
        let px := beBytesToNat pxBs
        let py := beBytesToNat pyBs
        let xpub : ExtPubKey := ⟨.pt px py, chainBs, depth, fpBs, childNum⟩
        match xpubEncode ver xpub with
        | some s => s
        | none => "err"
      else "err"
    | _, _, _, _, _, _, _ => "err"
  | ["bip32_xpub_decode", str] =>
    match xpubDecode str with
    | none => "err"
    | some (ver, xpub) =>
      match xpub.pub with
      | .inf => "err"
      | .pt px py =>
        s!"{toHexFixed ver 8} {xpub.depth} {bytesToHex xpub.parentFp} {xpub.childNum} {bytesToHex xpub.chainCode} {toHexFixed px 132} {toHexFixed py 132}"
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
