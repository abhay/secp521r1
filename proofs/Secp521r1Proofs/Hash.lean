/-
  Pure Lean 4 executable specification and proofs for:
    - FIPS 180-4 SHA-512 (`sha512`)
    - BIP-340-style tagged SHA-512 (`taggedSha512`)
    - RFC 2104 / FIPS 198-1 HMAC-SHA-512 (`hmacSha512`)
    - RFC 6979 Section 3.2 deterministic nonce generation for NIST P-521 / SHA-512 (`rfc6979NonceP521`)

  Includes structural length/alignment proofs and kernel-verified test vectors
  (NIST FIPS 180-4, RFC 4231, and RFC 6979 Appendix A.2.7).
-/

import Secp521r1Proofs.Scalar
import Secp521r1Proofs.DER

set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

namespace Secp521r1.Hash

open Secp521r1.Scalar
open Secp521r1.DER

/-! ### Byte helpers -/

/-- Fixed-width big-endian encoding of `v` into `len` bytes. -/
def natToBeBytesFixed : Nat → Nat → List UInt8
  | 0, _ => []
  | len + 1, v => natToBeBytesFixed len (v / 256) ++ [UInt8.ofNat (v % 256)]

theorem natToBeBytesFixed_length (len v : Nat) : (natToBeBytesFixed len v).length = len := by
  induction len generalizing v with
  | zero => rfl
  | succ len ih =>
    simp only [natToBeBytesFixed, List.length_append, List.length_singleton, ih]

/-- Convert a lowercase/uppercase hex string to a byte list (2 hex chars per byte). -/
def hexNibble (c : Char) : Nat :=
  if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
  else if 'A' ≤ c && c ≤ 'F' then 10 + (c.toNat - 'A'.toNat)
  else 0

def hexToBytes (s : String) : List UInt8 :=
  go s.toList
where
  go : List Char → List UInt8
    | c1 :: c2 :: rest => UInt8.ofNat (hexNibble c1 * 16 + hexNibble c2) :: go rest
    | _ => []

def nibbleToHex (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + (n - 10))

def bytesToHex (bs : List UInt8) : String :=
  String.ofList (bs.flatMap fun b => [nibbleToHex (b.toNat / 16), nibbleToHex (b.toNat % 16)])

def asciiToBytes (s : String) : List UInt8 :=
  s.toList.map fun c => UInt8.ofNat c.toNat

/-! ### FIPS 180-4 SHA-512 -/

private def sha512K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817
]

private structure Sha512State where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64

private def sha512IV : Sha512State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

@[inline] private def rotr64 (x n : UInt64) : UInt64 :=
  (x >>> n) ||| (x <<< (64 - n))

@[inline] private def ch64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] private def maj64 (x y z : UInt64) : UInt64 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] private def capSigma0 (x : UInt64) : UInt64 :=
  rotr64 x 28 ^^^ rotr64 x 34 ^^^ rotr64 x 39

@[inline] private def capSigma1 (x : UInt64) : UInt64 :=
  rotr64 x 14 ^^^ rotr64 x 18 ^^^ rotr64 x 41

@[inline] private def smallSigma0 (x : UInt64) : UInt64 :=
  rotr64 x 1 ^^^ rotr64 x 8 ^^^ (x >>> 7)

@[inline] private def smallSigma1 (x : UInt64) : UInt64 :=
  rotr64 x 19 ^^^ rotr64 x 61 ^^^ (x >>> 6)

private def readBe64 (blk : Array UInt8) (off : Nat) : UInt64 :=
  ((blk.getD off 0).toUInt64 <<< 56) |||
  ((blk.getD (off + 1) 0).toUInt64 <<< 48) |||
  ((blk.getD (off + 2) 0).toUInt64 <<< 40) |||
  ((blk.getD (off + 3) 0).toUInt64 <<< 32) |||
  ((blk.getD (off + 4) 0).toUInt64 <<< 24) |||
  ((blk.getD (off + 5) 0).toUInt64 <<< 16) |||
  ((blk.getD (off + 6) 0).toUInt64 <<< 8)  |||
  (blk.getD (off + 7) 0).toUInt64

private def writeBe64 (x : UInt64) : List UInt8 :=
  [ UInt8.ofNat (x >>> 56).toNat,
    UInt8.ofNat (x >>> 48).toNat,
    UInt8.ofNat (x >>> 40).toNat,
    UInt8.ofNat (x >>> 32).toNat,
    UInt8.ofNat (x >>> 24).toNat,
    UInt8.ofNat (x >>> 16).toNat,
    UInt8.ofNat (x >>> 8).toNat,
    UInt8.ofNat x.toNat ]

private def buildSchedule (blk : Array UInt8) : Array UInt64 :=
  let init := Array.ofFn (n := 16) fun i => readBe64 blk (i.val * 8)
  go 64 16 init
where
  go : Nat → Nat → Array UInt64 → Array UInt64
    | 0, _, w => w
    | rem + 1, i, w =>
      let s0 := smallSigma0 (w.getD (i - 15) 0)
      let s1 := smallSigma1 (w.getD (i - 2) 0)
      let wi := w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1
      go rem (i + 1) (w.push wi)

private def compressBlock (st : Sha512State) (blk : Array UInt8) : Sha512State :=
  let w := buildSchedule blk
  let final := go 80 0 st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 w
  ⟨ st.h0 + final.h0, st.h1 + final.h1, st.h2 + final.h2, st.h3 + final.h3,
    st.h4 + final.h4, st.h5 + final.h5, st.h6 + final.h6, st.h7 + final.h7 ⟩
where
  go : Nat → Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 → Array UInt64 → Sha512State
    | 0, _, a, b, c, d, e, f, g, h, _ => ⟨a, b, c, d, e, f, g, h⟩
    | rem + 1, i, a, b, c, d, e, f, g, h, w =>
      let t1 := h + capSigma1 e + ch64 e f g + sha512K.getD i 0 + w.getD i 0
      let t2 := capSigma0 a + maj64 a b c
      go rem (i + 1) (t1 + t2) a b c (d + t1) e f g w

/-- FIPS 180-4 SHA-512 padding: appends `0x80`, zero bytes to reach `112 mod 128`,
    and the 128-bit big-endian bit length. -/
def sha512Pad (msg : List UInt8) : List UInt8 :=
  let rem := (msg.length + 1) % 128
  let zpad := if rem ≤ 112 then 112 - rem else 240 - rem
  msg ++ [(0x80 : UInt8)] ++ List.replicate zpad (0 : UInt8) ++ natToBeBytesFixed 16 (msg.length * 8)

theorem sha512Pad_aligned (msg : List UInt8) :
    (sha512Pad msg).length % 128 = 0 ∧ 128 ≤ (sha512Pad msg).length := by
  unfold sha512Pad
  simp only [List.length_append, List.length_singleton, List.length_replicate,
             natToBeBytesFixed_length]
  have hrem : (msg.length + 1) % 128 < 128 := Nat.mod_lt _ (by omega)
  split <;> omega

private def processBlocks (st : Sha512State) (padded : Array UInt8) : Sha512State :=
  go (padded.size / 128) 0 st
where
  go : Nat → Nat → Sha512State → Sha512State
    | 0, _, cur => cur
    | rem + 1, off, cur =>
      let blk := padded.extract off (off + 128)
      go rem (off + 128) (compressBlock cur blk)

/-- FIPS 180-4 SHA-512 producing a 64-byte digest. -/
def sha512 (msg : List UInt8) : List UInt8 :=
  let padded := (sha512Pad msg).toArray
  let st := processBlocks sha512IV padded
  writeBe64 st.h0 ++ writeBe64 st.h1 ++ writeBe64 st.h2 ++ writeBe64 st.h3 ++
  writeBe64 st.h4 ++ writeBe64 st.h5 ++ writeBe64 st.h6 ++ writeBe64 st.h7

theorem sha512_length (msg : List UInt8) : (sha512 msg).length = 64 := by
  unfold sha512 writeBe64
  simp

/-! ### BIP-340-style Tagged SHA-512 & RFC 2104 HMAC-SHA-512 -/

/-- BIP-340-style tagged hash: `SHA512(SHA512(tag) || SHA512(tag) || msg)`. -/
def taggedSha512 (tag msg : List UInt8) : List UInt8 :=
  let th := sha512 tag
  sha512 (th ++ th ++ msg)

/-- Theorem: The double tag digest prefix fills one exact 128-byte SHA-512 compression block. -/
theorem taggedSha512_prefix_block (tag : List UInt8) :
    (sha512 tag ++ sha512 tag).length = 128 := by
  rw [List.length_append, sha512_length]

theorem taggedSha512_length (tag msg : List UInt8) :
    (taggedSha512 tag msg).length = 64 :=
  sha512_length _

/-- RFC 2104 / FIPS 198-1 HMAC-SHA-512 (128-byte block size, 64-byte output). -/
def hmacSha512 (key msg : List UInt8) : List UInt8 :=
  let k0 := if key.length > 128 then sha512 key else key
  let kPad := k0 ++ List.replicate (128 - k0.length) (0 : UInt8)
  let ipad := kPad.map (· ^^^ (0x36 : UInt8))
  let opad := kPad.map (· ^^^ (0x5c : UInt8))
  sha512 (opad ++ sha512 (ipad ++ msg))

theorem hmacSha512_length (key msg : List UInt8) :
    (hmacSha512 key msg).length = 64 :=
  sha512_length _

/-! ### RFC 6979 Section 3.2 Deterministic Nonce Generation for NIST P-521 / SHA-512 -/

/-- RFC 6979 Section 2.3.2 `bits2int` specialized to P-521 (`qlen = 521`). -/
def bits2intP521 (bs : List UInt8) : Nat :=
  let v := beBytesToNat bs
  let blen := bs.length * 8
  if blen > 521 then v / 2 ^ (blen - 521) else v

/-- RFC 6979 Section 2.3.3 `int2octets` specialized to P-521 (`rlen = 66` bytes). -/
def int2octetsP521 (v : Nat) : List UInt8 :=
  natToBeBytesFixed 66 v

/-- RFC 6979 Section 2.3.4 `bits2octets` specialized to P-521. -/
def bits2octetsP521 (bs : List UInt8) : List UInt8 :=
  let z1 := bits2intP521 bs
  let z2 := if z1 ≥ N then z1 - N else z1
  int2octetsP521 z2

/-- RFC 6979 Section 3.2 HMAC-DRBG-SHA-512 nonce generator for NIST P-521.
    Returns `some k` with `1 ≤ k < N` (using bounded retry fuel for total termination). -/
def rfc6979NonceP521 (privkey66 hash64 : List UInt8) (fuel : Nat := 128) : Option Nat :=
  let bx := privkey66 ++ bits2octetsP521 hash64
  let v0 := List.replicate 64 (0x01 : UInt8)
  let k0 := List.replicate 64 (0x00 : UInt8)
  let k1 := hmacSha512 k0 (v0 ++ [(0x00 : UInt8)] ++ bx)
  let v1 := hmacSha512 k1 v0
  let k2 := hmacSha512 k1 (v1 ++ [(0x01 : UInt8)] ++ bx)
  let v2 := hmacSha512 k2 v1
  loop fuel k2 v2
where
  loop : Nat → List UInt8 → List UInt8 → Option Nat
    | 0, _, _ => none
    | f + 1, kCur, vCur =>
      -- Two 64-byte HMAC outputs give 128 bytes (≥ 66 bytes required for P-521)
      let vA := hmacSha512 kCur vCur
      let vB := hmacSha512 kCur vA
      let cand := bits2intP521 (vA ++ vB)
      if 1 ≤ cand && cand < N then
        some cand
      else
        let kNext := hmacSha512 kCur (vB ++ [(0x00 : UInt8)])
        let vNext := hmacSha512 kNext vB
        loop f kNext vNext

/-- Theorem: Any nonce returned by `rfc6979NonceP521` strictly lies in `[1, N - 1]`. -/
theorem rfc6979NonceP521_range (sk h : List UInt8) (fuel k : Nat)
    (hk : rfc6979NonceP521 sk h fuel = some k) :
    1 ≤ k ∧ k < N := by
  suffices hloop : ∀ f kC vC, rfc6979NonceP521.loop f kC vC = some k → 1 ≤ k ∧ k < N by
    exact hloop fuel _ _ hk
  intro f
  induction f with
  | zero => intro _ _ h; cases h
  | succ f ih =>
    intro kC vC h
    unfold rfc6979NonceP521.loop at h
    dsimp only at h
    split at h
    · rename_i hok
      injection h with heq
      subst heq
      have h1 : 1 ≤ bits2intP521 (hmacSha512 kC vC ++ hmacSha512 kC (hmacSha512 kC vC)) := by
        cases hc : decide (1 ≤ bits2intP521 (hmacSha512 kC vC ++ hmacSha512 kC (hmacSha512 kC vC)))
        · simp [hc] at hok
        · exact of_decide_eq_true hc
      have h2 : bits2intP521 (hmacSha512 kC vC ++ hmacSha512 kC (hmacSha512 kC vC)) < N := by
        cases hc : decide (bits2intP521 (hmacSha512 kC vC ++ hmacSha512 kC (hmacSha512 kC vC)) < N)
        · simp [hc] at hok
        · exact of_decide_eq_true hc
      exact ⟨h1, h2⟩
    · exact ih _ _ h

/-! ### Kernel-Verified Compliance Vectors (NIST FIPS 180-4, RFC 4231, RFC 6979 A.2.7) -/

/-- NIST FIPS 180-4 SHA-512 empty-string vector. -/
theorem sha512_empty_nist :
    bytesToHex (sha512 []) =
    "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e" :=
  rfl

/-- NIST FIPS 180-4 SHA-512 `"abc"` vector. -/
theorem sha512_abc_nist :
    bytesToHex (sha512 (asciiToBytes "abc")) =
    "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f" :=
  rfl

/-- NIST FIPS 180-4 SHA-512 two-block (112-byte) vector. -/
theorem sha512_multiblock_nist :
    bytesToHex (sha512 (asciiToBytes "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu")) =
    "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909" :=
  rfl

set_option maxHeartbeats 800000 in
/-- RFC 4231 HMAC-SHA-512 Test Case 1 (`key = 0x0b * 20`, `data = "Hi There"`). -/
theorem hmacSha512_rfc4231_tc1 :
    bytesToHex (hmacSha512 (List.replicate 20 (0x0b : UInt8)) (asciiToBytes "Hi There")) =
    "87aa7cdea5ef619d4ff0b4241a1d6cb02379f4e2ce4ec2787ad0b30545e17cdedaa833b7d6b8a702038b274eaea3f4e4be9d914eeb61f1702e696c203a126854" :=
  rfl

set_option maxHeartbeats 800000 in
/-- RFC 4231 HMAC-SHA-512 Test Case 2 (`key = "Jefe"`, `data = "what do ya want for nothing?"`). -/
theorem hmacSha512_rfc4231_tc2 :
    bytesToHex (hmacSha512 (asciiToBytes "Jefe") (asciiToBytes "what do ya want for nothing?")) =
    "164b7a7bfcf819e2e395fbe73b56e0a387bd64222e831fd610270cd7ea2505549758bf75c05a994a6d034f65f8f0e6fdcaeab1a34d4a6b4b636e070a38bce737" :=
  rfl

private def a27_x  : List UInt8 := hexToBytes "00fad06daa62ba3b25d2fb40133da757205de67f5bb0018fee8c86e1b68c7e75caa896eb32f1f47c70855836a6d16fcc1466f6d8fbec67db89ec0c08b0e996b83538"
private def a27_h  : List UInt8 := hexToBytes "39a5e04aaff7455d9850c605364f514c11324ce64016960d23d5dc57d3ffd8f49a739468ab8049bf18eef820cdb1ad6c9015f838556bc7fad4138b23fdf986c7"
private def a27_bx : List UInt8 := a27_x ++ bits2octetsP521 a27_h
private def a27_k1 : List UInt8 := hexToBytes "eba340df78d0f33673922853eadd2c5db31d1a29f4edd20966ebacbfe791273a1025cc699746e2185a8ffcd9939256fe97558d79d397a778888d0b89acadad10"
private def a27_v1 : List UInt8 := hexToBytes "5f2e9cc1cc3c21a19054b6c4e08e16f5634ae811a150e1d33470ebfe338a466799f62a5dbc9a3572a767795eaa0991b8d9feca4dbbf7aa698aa0b88348059daf"
private def a27_k2 : List UInt8 := hexToBytes "f72b8adcc3279cfa9506515dbd1d1a3590bf1b49a5a3bdfdbd875ef2972038030c31eadda3c7a131ccecdcbdbcc36b69c8cf878f8e0ebde540366e62431daf7f"
private def a27_v2 : List UInt8 := hexToBytes "f6e8a8aaf49cb202095803831e485ed5beaf37dc2c3f3af2a63adf673e3e0d3066a8d2ffab7c16e7f5861189a3f7463a574ce6391563194c7faafd04da8320ad"
private def a27_vA : List UInt8 := hexToBytes "ed7175038fc0886e134416a6af570310d192b7e4423fdc811715be94737880cc58aba7ee81d4829e0450c2a50b4552d2ba38764beeae704809277a9517bf65ff"
private def a27_vB : List UInt8 := hexToBytes "e9cb63b75152793c56a706de9e4a00ebd697c3ff8016f56783bf3546c4478f8fcdcb2daeabe469136cfe32c7a21fc5d167ce65ceb7296da6cb5e7b31708bc741"

set_option maxHeartbeats 800000 in
private theorem a27_step_h  : sha512 (asciiToBytes "sample") = a27_h := rfl
set_option maxHeartbeats 1200000 in
private theorem a27_step_k1 : hmacSha512 (List.replicate 64 (0x00 : UInt8)) (List.replicate 64 (0x01 : UInt8) ++ [(0x00 : UInt8)] ++ a27_bx) = a27_k1 := rfl
set_option maxHeartbeats 800000 in
private theorem a27_step_v1 : hmacSha512 a27_k1 (List.replicate 64 (0x01 : UInt8)) = a27_v1 := rfl
set_option maxHeartbeats 1200000 in
private theorem a27_step_k2 : hmacSha512 a27_k1 (a27_v1 ++ [(0x01 : UInt8)] ++ a27_bx) = a27_k2 := rfl
set_option maxHeartbeats 800000 in
private theorem a27_step_v2 : hmacSha512 a27_k2 a27_v1 = a27_v2 := rfl
set_option maxHeartbeats 800000 in
private theorem a27_step_vA : hmacSha512 a27_k2 a27_v2 = a27_vA := rfl
set_option maxHeartbeats 800000 in
private theorem a27_step_vB : hmacSha512 a27_k2 a27_vA = a27_vB := rfl

/-- RFC 6979 Appendix A.2.7 official NIST P-521 / SHA-512 `"sample"` vector:
    exact deterministic nonce `k` (100% kernel-verified, zero `native_decide`). -/
theorem rfc6979_p521_a27_sample_k :
    (rfc6979NonceP521 a27_x (sha512 (asciiToBytes "sample")) 4).map (fun k => bytesToHex (int2octetsP521 k)) =
    some "01dae2ea071f8110dc26882d4d5eae0621a3256fc8847fb9022e2b7d28e6f10198b1574fdd03a9053c08a1854a168aa5a57470ec97dd5ce090124ef52a2f7ecbffd3" := by
  rw [a27_step_h]
  unfold rfc6979NonceP521
  change (rfc6979NonceP521.loop 4
    (hmacSha512 (hmacSha512 (List.replicate 64 0) (List.replicate 64 1 ++ [0] ++ a27_bx))
      (hmacSha512 (hmacSha512 (List.replicate 64 0) (List.replicate 64 1 ++ [0] ++ a27_bx)) (List.replicate 64 1) ++ [1] ++ a27_bx))
    (hmacSha512
      (hmacSha512 (hmacSha512 (List.replicate 64 0) (List.replicate 64 1 ++ [0] ++ a27_bx))
        (hmacSha512 (hmacSha512 (List.replicate 64 0) (List.replicate 64 1 ++ [0] ++ a27_bx)) (List.replicate 64 1) ++ [1] ++ a27_bx))
      (hmacSha512 (hmacSha512 (List.replicate 64 0) (List.replicate 64 1 ++ [0] ++ a27_bx)) (List.replicate 64 1)))).map
    (fun k => bytesToHex (int2octetsP521 k)) = _
  rw [a27_step_k1, a27_step_v1, a27_step_k2, a27_step_v2]
  unfold rfc6979NonceP521.loop
  dsimp only
  rw [a27_step_vA, a27_step_vB]
  decide

end Secp521r1.Hash
