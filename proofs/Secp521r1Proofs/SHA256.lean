/-
  Pure Lean 4 executable specification and proofs for:
    - FIPS 180-4 SHA-256 (`sha256`)
    - RFC 2104 / FIPS 198-1 HMAC-SHA-256 (`hmacSha256`)
    - PKCS#1 / FIPS 205 MGF1-SHA-256 (`mgf1Sha256`)

  Includes structural length/alignment proofs and kernel-verified compliance vectors
  (NIST FIPS 180-4 and RFC 4231).
-/

import Secp521r1Proofs.Hash

set_option maxRecDepth 4096

namespace Secp521r1.SHA256

open Secp521r1.Hash

/-! ### FIPS 180-4 SHA-256 Constants & Primitives -/

/-- FIPS 180-4 Section 4.2.2 SHA-256 round constants (first 32 bits of the fractional
    parts of the cube roots of the first 64 primes). -/
def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
  0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
  0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
  0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
  0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
  0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
  0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
  0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
  0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

/-- FIPS 180-4 Section 5.3.3 SHA-256 initial hash values (first 32 bits of the
    fractional parts of the square roots of the first 8 primes). -/
def sha256IV : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

private structure Sha256State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  h5 : UInt32
  h6 : UInt32
  h7 : UInt32

private def Sha256State.ofArray (h : Array UInt32) : Sha256State :=
  ⟨h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0,
   h.getD 4 0, h.getD 5 0, h.getD 6 0, h.getD 7 0⟩

private def Sha256State.toArray (st : Sha256State) : Array UInt32 :=
  #[st.h0, st.h1, st.h2, st.h3, st.h4, st.h5, st.h6, st.h7]

private def sha256IVState : Sha256State :=
  Sha256State.ofArray sha256IV

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def ch32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] private def maj32 (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] private def capSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] private def capSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] private def smallSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] private def smallSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

private def readBe32 (blk : Array UInt8) (off : Nat) : UInt32 :=
  ((blk.getD off 0).toUInt32 <<< 24) |||
  ((blk.getD (off + 1) 0).toUInt32 <<< 16) |||
  ((blk.getD (off + 2) 0).toUInt32 <<< 8)  |||
  (blk.getD (off + 3) 0).toUInt32

private def writeBe32 (x : UInt32) : List UInt8 :=
  [ UInt8.ofNat (x >>> 24).toNat,
    UInt8.ofNat (x >>> 16).toNat,
    UInt8.ofNat (x >>> 8).toNat,
    UInt8.ofNat x.toNat ]

private def buildSchedule (blk : Array UInt8) : Array UInt32 :=
  let init := Array.ofFn (n := 16) fun i => readBe32 blk (i.val * 4)
  go 48 16 init
where
  go : Nat → Nat → Array UInt32 → Array UInt32
    | 0, _, w => w
    | rem + 1, i, w =>
      let s0 := smallSigma0 (w.getD (i - 15) 0)
      let s1 := smallSigma1 (w.getD (i - 2) 0)
      let wi := w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1
      go rem (i + 1) (w.push wi)

private def compressBlock (st : Sha256State) (blk : Array UInt8) : Sha256State :=
  let w := buildSchedule blk
  let final := go 64 0 st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 w
  ⟨ st.h0 + final.h0, st.h1 + final.h1, st.h2 + final.h2, st.h3 + final.h3,
    st.h4 + final.h4, st.h5 + final.h5, st.h6 + final.h6, st.h7 + final.h7 ⟩
where
  go : Nat → Nat → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → UInt32 → Array UInt32 → Sha256State
    | 0, _, a, b, c, d, e, f, g, h, _ => ⟨a, b, c, d, e, f, g, h⟩
    | rem + 1, i, a, b, c, d, e, f, g, h, w =>
      let t1 := h + capSigma1 e + ch32 e f g + sha256K.getD i 0 + w.getD i 0
      let t2 := capSigma0 a + maj32 a b c
      go rem (i + 1) (t1 + t2) a b c (d + t1) e f g w

/-- FIPS 180-4 SHA-256 single-block compression function mapping an 8-word state
    and a 64-byte message block to the updated 8-word state. -/
def sha256Compress (h : Array UInt32) (block : List UInt8) : Array UInt32 :=
  (compressBlock (Sha256State.ofArray h) block.toArray).toArray

/-- FIPS 180-4 SHA-256 padding: appends `0x80`, zero bytes to reach `56 mod 64`,
    and the 64-bit big-endian bit length. -/
def sha256Pad (msg : List UInt8) : List UInt8 :=
  let rem := (msg.length + 1) % 64
  let zpad := if rem ≤ 56 then 56 - rem else 120 - rem
  msg ++ [(0x80 : UInt8)] ++ List.replicate zpad (0 : UInt8) ++ natToBeBytesFixed 8 (msg.length * 8)

theorem sha256Pad_length_mod64 (msg : List UInt8) :
    (sha256Pad msg).length % 64 = 0 := by
  unfold sha256Pad
  simp only [List.length_append, List.length_singleton, List.length_replicate,
             natToBeBytesFixed_length]
  have hrem : (msg.length + 1) % 64 < 64 := Nat.mod_lt _ (by omega)
  split <;> omega

private def processBlocks (st : Sha256State) (padded : Array UInt8) : Sha256State :=
  go (padded.size / 64) 0 st
where
  go : Nat → Nat → Sha256State → Sha256State
    | 0, _, cur => cur
    | rem + 1, off, cur =>
      let blk := padded.extract off (off + 64)
      go rem (off + 64) (compressBlock cur blk)

/-- FIPS 180-4 SHA-256 producing a 32-byte digest. -/
def sha256 (msg : List UInt8) : List UInt8 :=
  let padded := (sha256Pad msg).toArray
  let st := processBlocks sha256IVState padded
  writeBe32 st.h0 ++ writeBe32 st.h1 ++ writeBe32 st.h2 ++ writeBe32 st.h3 ++
  writeBe32 st.h4 ++ writeBe32 st.h5 ++ writeBe32 st.h6 ++ writeBe32 st.h7

theorem sha256_length (msg : List UInt8) : (sha256 msg).length = 32 := by
  unfold sha256 writeBe32
  simp

/-! ### RFC 2104 / FIPS 198-1 HMAC-SHA-256 -/

/-- RFC 2104 / FIPS 198-1 HMAC-SHA-256 (64-byte block size, 32-byte output). -/
def hmacSha256 (key msg : List UInt8) : List UInt8 :=
  let k0 := if key.length > 64 then sha256 key else key
  let kPad := k0 ++ List.replicate (64 - k0.length) (0 : UInt8)
  let ipad := kPad.map (· ^^^ (0x36 : UInt8))
  let opad := kPad.map (· ^^^ (0x5c : UInt8))
  sha256 (opad ++ sha256 (ipad ++ msg))

theorem hmacSha256_length (key msg : List UInt8) :
    (hmacSha256 key msg).length = 32 :=
  sha256_length _

/-! ### PKCS#1 / FIPS 205 MGF1-SHA-256 -/

/-- PKCS#1 / FIPS 205 MGF1 with SHA-256: concatenates
    `sha256 (seed ++ natToBeBytesFixed 4 ctr)` for `ctr = 0, 1, ...`
    and truncates the result to `maskLen` bytes. -/
def mgf1Sha256 (seed : List UInt8) (maskLen : Nat) : List UInt8 :=
  let numBlocks := (maskLen + 31) / 32
  (go numBlocks 0).take maskLen
where
  go : Nat → Nat → List UInt8
    | 0, _ => []
    | rem + 1, ctr => sha256 (seed ++ natToBeBytesFixed 4 ctr) ++ go rem (ctr + 1)

private theorem mgf1Sha256_go_length (seed : List UInt8) (n ctr : Nat) :
    (mgf1Sha256.go seed n ctr).length = n * 32 := by
  induction n generalizing ctr with
  | zero => rfl
  | succ n ih =>
    simp only [mgf1Sha256.go, List.length_append, sha256_length, ih]
    omega

theorem mgf1Sha256_length (seed : List UInt8) (maskLen : Nat) :
    (mgf1Sha256 seed maskLen).length = maskLen := by
  unfold mgf1Sha256
  rw [List.length_take, mgf1Sha256_go_length]
  omega

/-! ### Kernel-Verified Compliance Vectors (NIST FIPS 180-4 & RFC 4231) -/

/-- NIST FIPS 180-4 SHA-256 empty-string vector. -/
theorem sha256_empty_nist :
    bytesToHex (sha256 []) =
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" :=
  rfl

/-- NIST FIPS 180-4 SHA-256 `"abc"` vector. -/
theorem sha256_abc_nist :
    bytesToHex (sha256 (asciiToBytes "abc")) =
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" :=
  rfl

/-- NIST FIPS 180-4 SHA-256 448-bit two-block vector. -/
theorem sha256_448bit_nist :
    bytesToHex (sha256 (asciiToBytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")) =
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1" :=
  rfl

set_option maxHeartbeats 800000 in
/-- RFC 4231 HMAC-SHA-256 Test Case 1 (`key = 0x0b * 20`, `data = "Hi There"`). -/
theorem hmacSha256_rfc4231_tc1 :
    bytesToHex (hmacSha256 (List.replicate 20 (0x0b : UInt8)) (asciiToBytes "Hi There")) =
    "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7" :=
  rfl

set_option maxHeartbeats 800000 in
/-- RFC 4231 HMAC-SHA-256 Test Case 2 (`key = "Jefe"`, `data = "what do ya want for nothing?"`). -/
theorem hmacSha256_rfc4231_tc2 :
    bytesToHex (hmacSha256 (asciiToBytes "Jefe") (asciiToBytes "what do ya want for nothing?")) =
    "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843" :=
  rfl

end Secp521r1.SHA256
