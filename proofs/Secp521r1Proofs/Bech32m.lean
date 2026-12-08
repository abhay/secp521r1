/-
  Formal specification and verification of BIP-350 Bech32m encoding/decoding and
  BIP-360 Pay-to-Merkle-Root (P2MR) witness-v2 (`bc1z`) address serialization:
    - 32-character Bech32m charset bijection (`valToChar`, `charToVal`)
    - BIP-350 30-bit BCH polymod (`polymodStep`, `bech32Polymod`, `BECH32M_CONST`)
    - Checksum generation & verification (`bech32mCreateChecksum`, `bech32mVerifyChecksum`)
    - Universal checksum soundness (`bech32mVerifyChecksum_createChecksum`)
    - Universal single-symbol error detection via GF(2)-linearity (`bech32m_detects_single_error`)
    - Universal Bech32m codec roundtrip (`bech32mDecode_encode`)
    - Universal 8-to-5 / 5-to-8 bit-group roundtrip (`convertBits5to8_8to5`)
    - BIP-360 P2MR address roundtrip (`p2mrAddressDecode_encode`) and
      mainnet `bc1z` length-62 format proof (`p2mrAddressEncode_mainnet_format`)
-/

set_option maxRecDepth 2048

namespace Secp521r1.Bech32m

/-! ### Part 1: BIP-350 Charset & ASCII Helpers -/

/-- BIP-350 Bech32/Bech32m 32-character lowercase alphabet:
    `"qpzry9x8gf2tvdw0s3jn54khce6mua7l"`. -/
def valToChar : Nat → Char
  | 0  => 'q' | 1  => 'p' | 2  => 'z' | 3  => 'r'
  | 4  => 'y' | 5  => '9' | 6  => 'x' | 7  => '8'
  | 8  => 'g' | 9  => 'f' | 10 => '2' | 11 => 't'
  | 12 => 'v' | 13 => 'd' | 14 => 'w' | 15 => '0'
  | 16 => 's' | 17 => '3' | 18 => 'j' | 19 => 'n'
  | 20 => '5' | 21 => '4' | 22 => 'k' | 23 => 'h'
  | 24 => 'c' | 25 => 'e' | 26 => '6' | 27 => 'm'
  | 28 => 'u' | 29 => 'a' | 30 => '7' | 31 => 'l'
  | _  => 'q'

/-- Inverse lookup for the lowercase BIP-350 alphabet. -/
def charToVal : Char → Option Nat
  | 'q' => some 0  | 'p' => some 1  | 'z' => some 2  | 'r' => some 3
  | 'y' => some 4  | '9' => some 5  | 'x' => some 6  | '8' => some 7
  | 'g' => some 8  | 'f' => some 9  | '2' => some 10 | 't' => some 11
  | 'v' => some 12 | 'd' => some 13 | 'w' => some 14 | '0' => some 15
  | 's' => some 16 | '3' => some 17 | 'j' => some 18 | 'n' => some 19
  | '5' => some 20 | '4' => some 21 | 'k' => some 22 | 'h' => some 23
  | 'c' => some 24 | 'e' => some 25 | '6' => some 26 | 'm' => some 27
  | 'u' => some 28 | 'a' => some 29 | '7' => some 30 | 'l' => some 31
  | _   => none

def asciiToLower (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private theorem charToVal_valToChar : ∀ v : Nat, v < 32 → charToVal (valToChar v) = some v
  | 0, _  => rfl | 1, _  => rfl | 2, _  => rfl | 3, _  => rfl
  | 4, _  => rfl | 5, _  => rfl | 6, _  => rfl | 7, _  => rfl
  | 8, _  => rfl | 9, _  => rfl | 10, _ => rfl | 11, _ => rfl
  | 12, _ => rfl | 13, _ => rfl | 14, _ => rfl | 15, _ => rfl
  | 16, _ => rfl | 17, _ => rfl | 18, _ => rfl | 19, _ => rfl
  | 20, _ => rfl | 21, _ => rfl | 22, _ => rfl | 23, _ => rfl
  | 24, _ => rfl | 25, _ => rfl | 26, _ => rfl | 27, _ => rfl
  | 28, _ => rfl | 29, _ => rfl | 30, _ => rfl | 31, _ => rfl
  | n + 32, h => by omega

private theorem valToChar_ne_one : ∀ v : Nat, v < 32 → valToChar v ≠ '1'
  | 0, _  => by decide | 1, _  => by decide | 2, _  => by decide | 3, _  => by decide
  | 4, _  => by decide | 5, _  => by decide | 6, _  => by decide | 7, _  => by decide
  | 8, _  => by decide | 9, _  => by decide | 10, _ => by decide | 11, _ => by decide
  | 12, _ => by decide | 13, _ => by decide | 14, _ => by decide | 15, _ => by decide
  | 16, _ => by decide | 17, _ => by decide | 18, _ => by decide | 19, _ => by decide
  | 20, _ => by decide | 21, _ => by decide | 22, _ => by decide | 23, _ => by decide
  | 24, _ => by decide | 25, _ => by decide | 26, _ => by decide | 27, _ => by decide
  | 28, _ => by decide | 29, _ => by decide | 30, _ => by decide | 31, _ => by decide
  | n + 32, h => by omega

private theorem valToChar_ascii_props : ∀ v : Nat, v < 32 →
    33 ≤ (valToChar v).toNat ∧ (valToChar v).toNat ≤ 126 ∧
    ('A' ≤ valToChar v && valToChar v ≤ 'Z') = false
  | 0, _  => by decide | 1, _  => by decide | 2, _  => by decide | 3, _  => by decide
  | 4, _  => by decide | 5, _  => by decide | 6, _  => by decide | 7, _  => by decide
  | 8, _  => by decide | 9, _  => by decide | 10, _ => by decide | 11, _ => by decide
  | 12, _ => by decide | 13, _ => by decide | 14, _ => by decide | 15, _ => by decide
  | 16, _ => by decide | 17, _ => by decide | 18, _ => by decide | 19, _ => by decide
  | 20, _ => by decide | 21, _ => by decide | 22, _ => by decide | 23, _ => by decide
  | 24, _ => by decide | 25, _ => by decide | 26, _ => by decide | 27, _ => by decide
  | 28, _ => by decide | 29, _ => by decide | 30, _ => by decide | 31, _ => by decide
  | n + 32, h => by omega

/-! ### Part 2: BIP-350 Polymod & Checksum Algebra -/

/-- BIP-350 Bech32m checksum constant. -/
def BECH32M_CONST : UInt32 := 0x2bc830a3

/-- BIP-173 / BIP-350 BCH generator polynomials. -/
def BECH32_GEN : Array UInt32 :=
  #[0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]

private def genMask (b : UInt32) : UInt32 :=
  (if (b &&& 1) != 0 then BECH32_GEN[0]! else 0) ^^^
  (if (b &&& 2) != 0 then BECH32_GEN[1]! else 0) ^^^
  (if (b &&& 4) != 0 then BECH32_GEN[2]! else 0) ^^^
  (if (b &&& 8) != 0 then BECH32_GEN[3]! else 0) ^^^
  (if (b &&& 16) != 0 then BECH32_GEN[4]! else 0)

private def polymodStep32 (chk v : UInt32) : UInt32 :=
  let b := chk >>> 25
  (((chk &&& 0x1ffffff) <<< 5) ^^^ v) ^^^ genMask b

/-- Single BIP-350 polymod step advancing the 30-bit BCH state by 5-bit value `v`. -/
def polymodStep (chk : UInt32) (v : Nat) : UInt32 :=
  polymodStep32 chk (UInt32.ofNat v)

/-- BIP-350 BCH polymod over a sequence of 5-bit values starting from state `1`. -/
def bech32Polymod (vals : List Nat) : UInt32 :=
  vals.foldl polymodStep (1 : UInt32)

/-- BIP-173 / BIP-350 HRP expansion: high 3 bits, zero separator, low 5 bits. -/
def hrpExpand (hrp : List Char) : List Nat :=
  hrp.map (fun c => c.toNat / 32) ++ [0] ++ hrp.map (fun c => c.toNat % 32)

/-- Compute the 6-symbol Bech32m checksum for `(hrp, data)`. -/
def bech32mCreateChecksum (hrp : List Char) (data : List Nat) : List Nat :=
  let pmod := bech32Polymod (hrpExpand hrp ++ data ++ [0, 0, 0, 0, 0, 0]) ^^^ BECH32M_CONST
  [ ((pmod >>> 25) &&& 31).toNat,
    ((pmod >>> 20) &&& 31).toNat,
    ((pmod >>> 15) &&& 31).toNat,
    ((pmod >>> 10) &&& 31).toNat,
    ((pmod >>> 5)  &&& 31).toNat,
    (pmod &&& 31).toNat ]

/-- Verify a Bech32m checksum over `(hrp, data ++ checksum)`. -/
def bech32mVerifyChecksum (hrp : List Char) (dataWithChk : List Nat) : Bool :=
  bech32Polymod (hrpExpand hrp ++ dataWithChk) == BECH32M_CONST

theorem bech32mCreateChecksum_length (hrp : List Char) (data : List Nat) :
    (bech32mCreateChecksum hrp data).length = 6 := rfl

theorem bech32mCreateChecksum_lt32 (hrp : List Char) (data : List Nat) :
    ∀ v ∈ bech32mCreateChecksum hrp data, v < 32 := by
  intro v hv
  unfold bech32mCreateChecksum at hv
  have hbound : ∀ x : UInt32, (x &&& 31).toNat < 32 := by
    intro x
    change (x.toBitVec &&& (31 : BitVec 32)).toNat < 32
    rw [BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hbound _

/-! #### Bit-level GF(2) linearity of `polymodStep32` -/

private theorem bv32_getLsbD_ge (x : BitVec 32) (i : Nat) (hi : 32 ≤ i) :
    x.getLsbD i = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi))

private theorem u32_shr_bit (x k : UInt32) (hk : k.toNat < 32) (i : Nat) :
    ((x >>> k).toBitVec.getLsbD i) = x.toBitVec.getLsbD (k.toNat + i) := by
  rw [UInt32.toBitVec_shiftRight]
  have hmod : (k.toBitVec % 32).toNat = k.toNat := by
    simp [BitVec.toNat_umod]
    exact hk
  change (x.toBitVec >>> (k.toBitVec % 32).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_ushiftRight]

private theorem u32_shl_bit (x k : UInt32) (hk : k.toNat < 32) (i : Nat) (hi : i < 32) :
    ((x <<< k).toBitVec.getLsbD i) = (decide (k.toNat ≤ i) && x.toBitVec.getLsbD (i - k.toNat)) := by
  rw [UInt32.toBitVec_shiftLeft]
  have hmod : (k.toBitVec % 32).toNat = k.toNat := by
    simp [BitVec.toNat_umod]
    exact hk
  change (x.toBitVec <<< (k.toBitVec % 32).toNat).getLsbD i = _
  rw [hmod, BitVec.getLsbD_shiftLeft]
  by_cases hle : k.toNat ≤ i
  · have hlt : ¬ (i < k.toNat) := by omega
    simp [hi, hle, hlt]
  · have hlt : i < k.toNat := by omega
    simp [hi, hle, hlt]

private theorem bool_xor_rearr2 (a1 a2 b1 b2 : Bool) :
    ((a1 ^^ b1) ^^ (a2 ^^ b2)) = ((a1 ^^ a2) ^^ (b1 ^^ b2)) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private theorem bool_xor_rearr3 (a1 a2 a3 b1 b2 b3 : Bool) :
    (((a1 ^^ b1) ^^ (a2 ^^ b2)) ^^ (a3 ^^ b3)) = (((a1 ^^ a2) ^^ a3) ^^ ((b1 ^^ b2) ^^ b3)) := by
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

private theorem u32_xor_rearr2 (a1 a2 b1 b2 : UInt32) :
    (a1 ^^^ b1) ^^^ (a2 ^^^ b2) = (a1 ^^^ a2) ^^^ (b1 ^^^ b2) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
  exact bool_xor_rearr2 _ _ _ _

private theorem u32_xor_rearr3 (a1 a2 a3 b1 b2 b3 : UInt32) :
    ((a1 ^^^ b1) ^^^ (a2 ^^^ b2)) ^^^ (a3 ^^^ b3) = ((a1 ^^^ a2) ^^^ a3) ^^^ ((b1 ^^^ b2) ^^^ b3) := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
  exact bool_xor_rearr3 _ _ _ _ _ _

private theorem u32_xor_rearr5 (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : UInt32) :
    ((((a0 ^^^ b0) ^^^ (a1 ^^^ b1)) ^^^ (a2 ^^^ b2)) ^^^ (a3 ^^^ b3)) ^^^ (a4 ^^^ b4) =
    ((((a0 ^^^ a1) ^^^ a2) ^^^ a3) ^^^ a4) ^^^ ((((b0 ^^^ b1) ^^^ b2) ^^^ b3) ^^^ b4) := by
  rw [u32_xor_rearr2 a0 a1 b0 b1,
      u32_xor_rearr2 (a0 ^^^ a1) a2 (b0 ^^^ b1) b2,
      u32_xor_rearr2 ((a0 ^^^ a1) ^^^ a2) a3 ((b0 ^^^ b1) ^^^ b2) b3,
      u32_xor_rearr2 (((a0 ^^^ a1) ^^^ a2) ^^^ a3) a4 (((b0 ^^^ b1) ^^^ b2) ^^^ b3) b4]

private theorem mask25_bit (i : Nat) (hi : i < 25) :
    ((0x1ffffff : UInt32).toBitVec.getLsbD i) = true := by
  have h : ∀ k : Fin 25, ((0x1ffffff : UInt32).toBitVec.getLsbD k.val) = true := by decide
  exact h ⟨i, hi⟩

private theorem mask31_bit_low (i : Nat) (hi : i < 5) :
    ((31 : UInt32).toBitVec.getLsbD i) = true := by
  have h : ∀ k : Fin 5, ((31 : UInt32).toBitVec.getLsbD k.val) = true := by decide
  exact h ⟨i, hi⟩

private theorem mask31_bit_high (i : Nat) (h5 : 5 ≤ i) (h32 : i < 32) :
    ((31 : UInt32).toBitVec.getLsbD i) = false := by
  have h : ∀ k : Fin 32, 5 ≤ k.val → ((31 : UInt32).toBitVec.getLsbD k.val) = false := by decide
  exact h ⟨i, h32⟩ h5

private theorem pow2_u32_bit (k i : Nat) (hk : k < 5) (hi : i < 32) :
    ((UInt32.ofNat (2 ^ k)).toBitVec.getLsbD i) = decide (k = i) := by
  have h : ∀ (a : Fin 5) (b : Fin 32),
      ((UInt32.ofNat (2 ^ a.val)).toBitVec.getLsbD b.val) = decide (a.val = b.val) := by decide
  exact h ⟨k, hk⟩ ⟨i, hi⟩

private theorem bv_xor_bit_branch (b1 b2 g : UInt32) (k : Nat) (hk : k < 5) :
    let m := UInt32.ofNat (2 ^ k)
    (if ((b1 ^^^ b2) &&& m) != 0 then g else 0) =
    (if (b1 &&& m) != 0 then g else 0) ^^^ (if (b2 &&& m) != 0 then g else 0) := by
  intro m
  have hdist : (b1 ^^^ b2) &&& m = (b1 &&& m) ^^^ (b2 &&& m) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases b1.toBitVec.getLsbD i <;> cases b2.toBitVec.getLsbD i <;> cases m.toBitVec.getLsbD i <;> rfl
  rw [hdist]
  have hone : ∀ x : UInt32, x &&& m = 0 ∨ x &&& m = m := by
    intro x
    by_cases h : x.toBitVec.getLsbD k = true
    · right
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
      rw [show m.toBitVec.getLsbD i = decide (k = i) from pow2_u32_bit k i hk hi]
      by_cases hik : k = i
      · subst hik; simp [h]
      · simp [hik]
    · left
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
      rw [show m.toBitVec.getLsbD i = decide (k = i) from pow2_u32_bit k i hk hi]
      by_cases hik : k = i
      · subst hik; simp [h]
      · simp [hik]
  have hmne : m ≠ 0 := by
    have hf : ∀ a : Fin 5, UInt32.ofNat (2 ^ a.val) ≠ 0 := by decide
    exact hf ⟨k, hk⟩
  rcases hone b1 with h1 | h1 <;> rcases hone b2 with h2 | h2 <;>
    simp [h1, h2, hmne, UInt32.xor_self, UInt32.zero_xor, UInt32.xor_zero]

private theorem genMask_xor (b1 b2 : UInt32) :
    genMask (b1 ^^^ b2) = genMask b1 ^^^ genMask b2 := by
  unfold genMask
  have h0 := bv_xor_bit_branch b1 b2 BECH32_GEN[0]! 0 (by omega)
  have h1 := bv_xor_bit_branch b1 b2 BECH32_GEN[1]! 1 (by omega)
  have h2 := bv_xor_bit_branch b1 b2 BECH32_GEN[2]! 2 (by omega)
  have h3 := bv_xor_bit_branch b1 b2 BECH32_GEN[3]! 3 (by omega)
  have h4 := bv_xor_bit_branch b1 b2 BECH32_GEN[4]! 4 (by omega)
  change (if ((b1 ^^^ b2) &&& UInt32.ofNat (2 ^ 0)) != 0 then BECH32_GEN[0]! else 0) ^^^
         (if ((b1 ^^^ b2) &&& UInt32.ofNat (2 ^ 1)) != 0 then BECH32_GEN[1]! else 0) ^^^
         (if ((b1 ^^^ b2) &&& UInt32.ofNat (2 ^ 2)) != 0 then BECH32_GEN[2]! else 0) ^^^
         (if ((b1 ^^^ b2) &&& UInt32.ofNat (2 ^ 3)) != 0 then BECH32_GEN[3]! else 0) ^^^
         (if ((b1 ^^^ b2) &&& UInt32.ofNat (2 ^ 4)) != 0 then BECH32_GEN[4]! else 0) = _
  rw [h0, h1, h2, h3, h4]
  exact u32_xor_rearr5 _ _ _ _ _ _ _ _ _ _

private theorem polymodStep32_xor (x y u v : UInt32) :
    polymodStep32 (x ^^^ y) (u ^^^ v) = polymodStep32 x u ^^^ polymodStep32 y v := by
  unfold polymodStep32
  have hshr : (x ^^^ y) >>> (25 : UInt32) = (x >>> 25) ^^^ (y >>> 25) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    rw [u32_shr_bit (x ^^^ y) 25 (by decide) i,
        u32_shr_bit x 25 (by decide) i,
        u32_shr_bit y 25 (by decide) i]
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
  have handshl : ((x ^^^ y) &&& (0x1ffffff : UInt32)) <<< (5 : UInt32) =
      ((x &&& 0x1ffffff) <<< 5) ^^^ ((y &&& 0x1ffffff) <<< 5) := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    rw [u32_shl_bit ((x ^^^ y) &&& 0x1ffffff) 5 (by decide) i hi,
        u32_shl_bit (x &&& 0x1ffffff) 5 (by decide) i hi,
        u32_shl_bit (y &&& 0x1ffffff) 5 (by decide) i hi]
    simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor, BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases decide ((5 : UInt32).toNat ≤ i) <;>
    cases x.toBitVec.getLsbD (i - (5 : UInt32).toNat) <;>
    cases y.toBitVec.getLsbD (i - (5 : UInt32).toNat) <;>
    cases (0x1ffffff : UInt32).toBitVec.getLsbD (i - (5 : UInt32).toNat) <;> rfl
  dsimp only
  rw [hshr, genMask_xor, handshl]
  exact u32_xor_rearr3 _ _ _ _ _ _

private theorem genMask_lt_2_30 (b : UInt32) :
    (genMask b).toBitVec.getLsbD 30 = false ∧ (genMask b).toBitVec.getLsbD 31 = false := by
  unfold genMask BECH32_GEN
  have hg : ∀ (c : Bool) (g : UInt32),
      g.toBitVec.getLsbD 30 = false → g.toBitVec.getLsbD 31 = false →
      (if c then g else 0).toBitVec.getLsbD 30 = false ∧
      (if c then g else 0).toBitVec.getLsbD 31 = false := by
    intro c g h30 h31
    cases c
    · simp
    · exact ⟨h30, h31⟩
  have h0 := hg ((b &&& 1) != 0) 0x3b6a57b2 (by decide) (by decide)
  have h1 := hg ((b &&& 2) != 0) 0x26508e6d (by decide) (by decide)
  have h2 := hg ((b &&& 4) != 0) 0x1ea119fa (by decide) (by decide)
  have h3 := hg ((b &&& 8) != 0) 0x3d4233dd (by decide) (by decide)
  have h4 := hg ((b &&& 16) != 0) 0x2a1462b3 (by decide) (by decide)
  constructor
  · simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, Array.getElem!_eq_getD]
    change (((((if (b &&& 1) != 0 then (0x3b6a57b2 : UInt32) else 0).toBitVec.getLsbD 30 ^^
               (if (b &&& 2) != 0 then (0x26508e6d : UInt32) else 0).toBitVec.getLsbD 30) ^^
               (if (b &&& 4) != 0 then (0x1ea119fa : UInt32) else 0).toBitVec.getLsbD 30) ^^
               (if (b &&& 8) != 0 then (0x3d4233dd : UInt32) else 0).toBitVec.getLsbD 30) ^^
               (if (b &&& 16) != 0 then (0x2a1462b3 : UInt32) else 0).toBitVec.getLsbD 30) = false
    rw [h0.1, h1.1, h2.1, h3.1, h4.1]; rfl
  · simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, Array.getElem!_eq_getD]
    change (((((if (b &&& 1) != 0 then (0x3b6a57b2 : UInt32) else 0).toBitVec.getLsbD 31 ^^
               (if (b &&& 2) != 0 then (0x26508e6d : UInt32) else 0).toBitVec.getLsbD 31) ^^
               (if (b &&& 4) != 0 then (0x1ea119fa : UInt32) else 0).toBitVec.getLsbD 31) ^^
               (if (b &&& 8) != 0 then (0x3d4233dd : UInt32) else 0).toBitVec.getLsbD 31) ^^
               (if (b &&& 16) != 0 then (0x2a1462b3 : UInt32) else 0).toBitVec.getLsbD 31) = false
    rw [h0.2, h1.2, h2.2, h3.2, h4.2]; rfl

private theorem polymodStep32_zero_high_bits (chk : UInt32) :
    (polymodStep32 chk 0).toBitVec.getLsbD 30 = false ∧
    (polymodStep32 chk 0).toBitVec.getLsbD 31 = false := by
  unfold polymodStep32
  have ⟨h30, h31⟩ := genMask_lt_2_30 (chk >>> 25)
  constructor
  · simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, h30]
    rw [u32_shl_bit (chk &&& 0x1ffffff) 5 (by decide) 30 (by omega)]
    change (((true && (chk &&& 0x1ffffff).toBitVec.getLsbD 25) ^^ false) ^^ false) = false
    simp [UInt32.toBitVec_and]
  · simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, h31]
    rw [u32_shl_bit (chk &&& 0x1ffffff) 5 (by decide) 31 (by omega)]
    change (((true && (chk &&& 0x1ffffff).toBitVec.getLsbD 26) ^^ false) ^^ false) = false
    simp [UInt32.toBitVec_and]

private theorem foldl_polymodStep_six_chunks (p : UInt32)
    (hp30 : p.toBitVec.getLsbD 30 = false) (hp31 : p.toBitVec.getLsbD 31 = false) :
    ([ ((p >>> 25) &&& 31).toNat,
       ((p >>> 20) &&& 31).toNat,
       ((p >>> 15) &&& 31).toNat,
       ((p >>> 10) &&& 31).toNat,
       ((p >>> 5)  &&& 31).toNat,
       (p &&& 31).toNat ].foldl polymodStep (0 : UInt32)) = p := by
  have hof : ∀ x : UInt32, UInt32.ofNat x.toNat = x := fun _ => UInt32.ofNat_toNat
  simp only [List.foldl_cons, List.foldl_nil, polymodStep, hof]
  have hgen0 : genMask 0 = 0 := by decide
  have hstep : ∀ (chk d : UInt32),
      (∀ i, 25 ≤ i → i < 32 → chk.toBitVec.getLsbD i = false) →
      polymodStep32 chk d = (chk <<< 5) ^^^ d := by
    intro chk d hhi
    have hshr : chk >>> 25 = 0 := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [u32_shr_bit chk 25 (by decide) i]
      have h0 : (0 : UInt32).toBitVec.getLsbD i = false := BitVec.getLsbD_zero
      rw [h0]
      change chk.toBitVec.getLsbD (25 + i) = false
      by_cases hlt : 25 + i < 32
      · exact hhi (25 + i) (by omega) hlt
      · exact bv32_getLsbD_ge chk.toBitVec (25 + i) (by omega)
    unfold polymodStep32
    dsimp only
    rw [hshr, hgen0, UInt32.xor_zero]
    congr 2
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and]
    by_cases hlt : i < 25
    · rw [mask25_bit i hlt]; simp
    · rw [hhi i (by omega) hi]; simp
  have hchunk : ∀ (s : UInt32) (i : Nat), 5 ≤ i → i < 32 →
      ((s &&& 31).toBitVec.getLsbD i) = false := by
    intro s i h5 h32
    simp only [UInt32.toBitVec_and, BitVec.getLsbD_and, mask31_bit_high i h5 h32, Bool.and_false]
  have hshift_hi : ∀ (x y : UInt32) (k : Nat),
      (∀ i, k ≤ i → i < 32 → x.toBitVec.getLsbD i = false) →
      (∀ i, 5 ≤ i → i < 32 → y.toBitVec.getLsbD i = false) →
      ∀ i, k + 5 ≤ i → i < 32 → (((x <<< 5) ^^^ y).toBitVec.getLsbD i) = false := by
    intro x y k hx hy i hi h32
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    rw [hy i (by omega) h32, u32_shl_bit x 5 (by decide) i h32]
    change ((decide (5 ≤ i) && x.toBitVec.getLsbD (i - 5)) ^^ false) = false
    have hge5 : decide (5 ≤ i) = true := decide_eq_true (by omega)
    rw [hge5, hx (i - 5) (by omega) (by omega)]
    rfl
  let c0 := (p >>> 25) &&& 31
  let c1 := (p >>> 20) &&& 31
  let c2 := (p >>> 15) &&& 31
  let c3 := (p >>> 10) &&& 31
  let c4 := (p >>> 5)  &&& 31
  let c5 := p &&& 31
  have ha0 : polymodStep32 0 c0 = c0 := by
    rw [hstep 0 c0 (by intro i _ _; simp)]; simp
  let a1 := c0
  have ha1_hi : ∀ i, 5 ≤ i → i < 32 → a1.toBitVec.getLsbD i = false := hchunk (p >>> 25)
  have hs1 : polymodStep32 a1 c1 = (a1 <<< 5) ^^^ c1 :=
    hstep a1 c1 (fun i h25 h32 => ha1_hi i (by omega) h32)
  let a2 := (a1 <<< 5) ^^^ c1
  have ha2_hi : ∀ i, 10 ≤ i → i < 32 → a2.toBitVec.getLsbD i = false :=
    hshift_hi a1 c1 5 ha1_hi (hchunk (p >>> 20))
  have hs2 : polymodStep32 a2 c2 = (a2 <<< 5) ^^^ c2 :=
    hstep a2 c2 (fun i h25 h32 => ha2_hi i (by omega) h32)
  let a3 := (a2 <<< 5) ^^^ c2
  have ha3_hi : ∀ i, 15 ≤ i → i < 32 → a3.toBitVec.getLsbD i = false :=
    hshift_hi a2 c2 10 ha2_hi (hchunk (p >>> 15))
  have hs3 : polymodStep32 a3 c3 = (a3 <<< 5) ^^^ c3 :=
    hstep a3 c3 (fun i h25 h32 => ha3_hi i (by omega) h32)
  let a4 := (a3 <<< 5) ^^^ c3
  have ha4_hi : ∀ i, 20 ≤ i → i < 32 → a4.toBitVec.getLsbD i = false :=
    hshift_hi a3 c3 15 ha3_hi (hchunk (p >>> 10))
  have hs4 : polymodStep32 a4 c4 = (a4 <<< 5) ^^^ c4 :=
    hstep a4 c4 (fun i h25 h32 => ha4_hi i (by omega) h32)
  let a5 := (a4 <<< 5) ^^^ c4
  have ha5_hi : ∀ i, 25 ≤ i → i < 32 → a5.toBitVec.getLsbD i = false :=
    hshift_hi a4 c4 20 ha4_hi (hchunk (p >>> 5))
  have hs5 : polymodStep32 a5 c5 = (a5 <<< 5) ^^^ c5 := hstep a5 c5 ha5_hi
  change polymodStep32 (polymodStep32 (polymodStep32 (polymodStep32 (polymodStep32 (polymodStep32 0 c0) c1) c2) c3) c4) c5 = p
  rw [ha0]
  change polymodStep32 (polymodStep32 (polymodStep32 (polymodStep32 (polymodStep32 a1 c1) c2) c3) c4) c5 = p
  rw [hs1]
  change polymodStep32 (polymodStep32 (polymodStep32 (polymodStep32 a2 c2) c3) c4) c5 = p
  rw [hs2]
  change polymodStep32 (polymodStep32 (polymodStep32 a3 c3) c4) c5 = p
  rw [hs3]
  change polymodStep32 (polymodStep32 a4 c4) c5 = p
  rw [hs4]
  change polymodStep32 a5 c5 = p
  rw [hs5]
  have hbit_step : ∀ (x s : UInt32) (i : Nat), i < 32 →
      (((x <<< 5) ^^^ (s &&& 31)).toBitVec.getLsbD i) =
      if i < 5 then s.toBitVec.getLsbD i else x.toBitVec.getLsbD (i - 5) := by
    intro x s i hi
    simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
    rw [u32_shl_bit x 5 (by decide) i hi]
    change ((decide (5 ≤ i) && x.toBitVec.getLsbD (i - 5)) ^^ (s.toBitVec.getLsbD i && (31 : UInt32).toBitVec.getLsbD i)) = _
    split
    · rename_i h5
      have hge : decide (5 ≤ i) = false := decide_eq_false (by omega)
      rw [hge, mask31_bit_low i h5]; simp
    · rename_i hge5
      have hge : decide (5 ≤ i) = true := decide_eq_true (by omega)
      rw [hge, mask31_bit_high i (by omega) hi]; simp
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [hbit_step a5 p i hi]
  by_cases h5 : i < 5
  · simp [h5]
  · simp only [h5, ↓reduceIte]
    rw [hbit_step a4 (p >>> 5) (i - 5) (by omega)]
    by_cases h10 : i < 10
    · have hc : i - 5 < 5 := by omega
      simp only [hc, ↓reduceIte]
      rw [u32_shr_bit p 5 (by decide) (i - 5)]
      change p.toBitVec.getLsbD (5 + (i - 5)) = _
      congr 1; omega
    · have hc : ¬ (i - 5 < 5) := by omega
      simp only [hc, ↓reduceIte]
      rw [hbit_step a3 (p >>> 10) (i - 5 - 5) (by omega)]
      by_cases h15 : i < 15
      · have hc2 : i - 5 - 5 < 5 := by omega
        simp only [hc2, ↓reduceIte]
        rw [u32_shr_bit p 10 (by decide) (i - 5 - 5)]
        change p.toBitVec.getLsbD (10 + (i - 5 - 5)) = _
        congr 1; omega
      · have hc2 : ¬ (i - 5 - 5 < 5) := by omega
        simp only [hc2, ↓reduceIte]
        rw [hbit_step a2 (p >>> 15) (i - 5 - 5 - 5) (by omega)]
        by_cases h20 : i < 20
        · have hc3 : i - 5 - 5 - 5 < 5 := by omega
          simp only [hc3, ↓reduceIte]
          rw [u32_shr_bit p 15 (by decide) (i - 5 - 5 - 5)]
          change p.toBitVec.getLsbD (15 + (i - 5 - 5 - 5)) = _
          congr 1; omega
        · have hc3 : ¬ (i - 5 - 5 - 5 < 5) := by omega
          simp only [hc3, ↓reduceIte]
          rw [hbit_step a1 (p >>> 20) (i - 5 - 5 - 5 - 5) (by omega)]
          by_cases h25 : i < 25
          · have hc4 : i - 5 - 5 - 5 - 5 < 5 := by omega
            simp only [hc4, ↓reduceIte]
            rw [u32_shr_bit p 20 (by decide) (i - 5 - 5 - 5 - 5)]
            change p.toBitVec.getLsbD (20 + (i - 5 - 5 - 5 - 5)) = _
            congr 1; omega
          · have hc4 : ¬ (i - 5 - 5 - 5 - 5 < 5) := by omega
            simp only [hc4, ↓reduceIte]
            by_cases h30 : i < 30
            · simp only [a1, c0, UInt32.toBitVec_and, BitVec.getLsbD_and]
              rw [u32_shr_bit p 25 (by decide) (i - 5 - 5 - 5 - 5 - 5),
                  mask31_bit_low (i - 5 - 5 - 5 - 5 - 5) (by omega), Bool.and_true]
              change p.toBitVec.getLsbD (25 + (i - 5 - 5 - 5 - 5 - 5)) = _
              congr 1; omega
            · have hi30 : i = 30 ∨ i = 31 := by omega
              rw [ha1_hi (i - 5 - 5 - 5 - 5 - 5) (by omega) (by omega)]
              rcases hi30 with rfl | rfl
              · exact hp30.symm
              · exact hp31.symm

private theorem foldl_polymodStep_xor_zeros (s0 s1 : UInt32) :
    ∀ (vs : List Nat),
      vs.foldl polymodStep (s0 ^^^ s1) =
      ((List.replicate vs.length 0).foldl polymodStep s0) ^^^ (vs.foldl polymodStep s1)
  | [] => by simp
  | v :: rest => by
    simp only [List.length_cons, List.replicate_succ, List.foldl_cons]
    have hstep : polymodStep (s0 ^^^ s1) v = polymodStep s0 0 ^^^ polymodStep s1 v := by
      unfold polymodStep
      have := polymodStep32_xor s0 s1 0 (UInt32.ofNat v)
      simpa using this
    rw [hstep]
    exact foldl_polymodStep_xor_zeros (polymodStep s0 0) (polymodStep s1 v) rest

/-- Theorem 1: Any checksum generated by `bech32mCreateChecksum` passes `bech32mVerifyChecksum`. -/
theorem bech32mVerifyChecksum_createChecksum (hrp : List Char) (data : List Nat)
    (_hdata : ∀ v ∈ data, v < 32) :
    bech32mVerifyChecksum hrp (data ++ bech32mCreateChecksum hrp data) = true := by
  unfold bech32mVerifyChecksum bech32Polymod
  rw [← List.append_assoc, List.foldl_append]
  let s := (hrpExpand hrp ++ data).foldl polymodStep (1 : UInt32)
  change ((bech32mCreateChecksum hrp data).foldl polymodStep s == BECH32M_CONST) = true
  have hchk_len : (bech32mCreateChecksum hrp data).length = 6 := rfl
  have hxor := foldl_polymodStep_xor_zeros s 0 (bech32mCreateChecksum hrp data)
  rw [UInt32.xor_zero, hchk_len] at hxor
  rw [hxor]
  let sz := (List.replicate 6 0).foldl polymodStep s
  have hsz_eq : sz = bech32Polymod (hrpExpand hrp ++ data ++ [0, 0, 0, 0, 0, 0]) := by
    unfold bech32Polymod
    rw [List.foldl_append]
    rfl
  have hsz_hi : sz.toBitVec.getLsbD 30 = false ∧ sz.toBitVec.getLsbD 31 = false := by
    change (polymodStep32 _ 0).toBitVec.getLsbD 30 = false ∧
           (polymodStep32 _ 0).toBitVec.getLsbD 31 = false
    exact polymodStep32_zero_high_bits _
  have hc30 : BECH32M_CONST.toBitVec.getLsbD 30 = false := by decide
  have hc31 : BECH32M_CONST.toBitVec.getLsbD 31 = false := by decide
  have hp30 : (sz ^^^ BECH32M_CONST).toBitVec.getLsbD 30 = false := by
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, hsz_hi.1, hc30]; rfl
  have hp31 : (sz ^^^ BECH32M_CONST).toBitVec.getLsbD 31 = false := by
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor, hsz_hi.2, hc31]; rfl
  have hchunks : (bech32mCreateChecksum hrp data).foldl polymodStep 0 = sz ^^^ BECH32M_CONST := by
    unfold bech32mCreateChecksum
    rw [← hsz_eq]
    exact foldl_polymodStep_six_chunks (sz ^^^ BECH32M_CONST) hp30 hp31
  change (sz ^^^ (bech32mCreateChecksum hrp data).foldl polymodStep 0 == BECH32M_CONST) = true
  rw [hchunks]
  have hcancel : sz ^^^ (sz ^^^ BECH32M_CONST) = BECH32M_CONST := by
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp
  rw [hcancel]
  rfl

/-! #### Universal single-symbol error detection -/

private def syndrome : Nat → UInt32 → UInt32
  | 0, d => d
  | k + 1, d => syndrome k (polymodStep32 d 0)

private theorem genMask_low5_eq_zero_iff (b : UInt32) (hb : b.toNat < 32) :
    (genMask b &&& 31) = 0 → b = 0 := by
  have hfin : ∀ k : Fin 32, (genMask (UInt32.ofNat k.val) &&& 31 == 0) = true → k.val = 0 := by
    decide
  intro h
  have hbeq : (genMask (UInt32.ofNat b.toNat) &&& 31 == 0) = true := by
    rw [UInt32.ofNat_toNat]
    exact beq_iff_eq.mpr h
  have hzero : b.toNat = 0 := hfin ⟨b.toNat, hb⟩ hbeq
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  exact hzero

private theorem polymodStep32_zero_inj (x : UInt32)
    (hx30 : x.toBitVec.getLsbD 30 = false) (hx31 : x.toBitVec.getLsbD 31 = false)
    (h : polymodStep32 x 0 = 0) : x = 0 := by
  have hlow5 : (genMask (x >>> 25) &&& 31) = 0 := by
    have hlow : (polymodStep32 x 0) &&& (31 : UInt32) = genMask (x >>> 25) &&& (31 : UInt32) := by
      unfold polymodStep32
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_xor,
                 BitVec.getLsbD_and, BitVec.getLsbD_xor]
      rw [u32_shl_bit (x &&& 0x1ffffff) 5 (by decide) i hi]
      change (((decide (5 ≤ i) && (x &&& 0x1ffffff).toBitVec.getLsbD (i - 5)) ^^
               (0 : UInt32).toBitVec.getLsbD i ^^
               (genMask (x >>> 25)).toBitVec.getLsbD i) && (31 : UInt32).toBitVec.getLsbD i) = _
      by_cases h5 : i < 5
      · have hnot : decide (5 ≤ i) = false := decide_eq_false (by omega)
        simp [hnot]
      · rw [mask31_bit_high i (by omega) hi]; simp
    rw [← hlow, h]
    rfl
  have hblt : (x >>> 25).toNat < 32 := by
    have hhi : ∀ i, 5 ≤ i → i < 32 → ((x >>> 25).toBitVec.getLsbD i) = false := by
      intro i h5 h32
      rw [u32_shr_bit x 25 (by decide) i]
      change x.toBitVec.getLsbD (25 + i) = false
      by_cases hlt : 25 + i < 32
      · have : 25 + i = 30 ∨ 25 + i = 31 := by omega
        rcases this with heq | heq <;> rw [heq]
        · exact hx30
        · exact hx31
      · exact bv32_getLsbD_ge x.toBitVec (25 + i) (by omega)
    have hband : (x >>> 25).toBitVec = (x >>> 25).toBitVec &&& (31 : UInt32).toBitVec := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and]
      by_cases h5 : i < 5
      · rw [mask31_bit_low i h5, Bool.and_true]
      · rw [hhi i (by omega) hi]; simp
    change (x >>> 25).toBitVec.toNat < 32
    rw [hband, BitVec.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hb0 : x >>> 25 = 0 := genMask_low5_eq_zero_iff (x >>> 25) hblt hlow5
  have hgen0 : genMask (x >>> 25) = 0 := by rw [hb0]; decide
  unfold polymodStep32 at h
  dsimp only at h
  rw [hgen0, UInt32.xor_zero, UInt32.xor_zero] at h
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases h25 : i < 25
  · have hbit := congrArg (fun u => u.toBitVec.getLsbD (i + 5)) h
    rw [u32_shl_bit (x &&& 0x1ffffff) 5 (by decide) (i + 5) (by omega)] at hbit
    change (decide (5 ≤ i + 5) && (x &&& 0x1ffffff).toBitVec.getLsbD (i + 5 - 5)) = _ at hbit
    have hge5 : decide (5 ≤ i + 5) = true := decide_eq_true (by omega)
    have hsub : i + 5 - 5 = i := by omega
    rw [hge5, hsub, UInt32.toBitVec_and, BitVec.getLsbD_and, mask25_bit i h25] at hbit
    simpa using hbit
  · have hbit := congrArg (fun u => u.toBitVec.getLsbD (i - 25)) hb0
    rw [u32_shr_bit x 25 (by decide) (i - 25)] at hbit
    change x.toBitVec.getLsbD (25 + (i - 25)) = _ at hbit
    have hadd : 25 + (i - 25) = i := by omega
    rw [hadd] at hbit
    simpa using hbit

private theorem syndrome_ne_zero : ∀ (k : Nat) (d : UInt32),
    d ≠ 0 → d.toBitVec.getLsbD 30 = false → d.toBitVec.getLsbD 31 = false →
    syndrome k d ≠ 0
  | 0, d, hne, _, _ => hne
  | k + 1, d, hne, h30, h31 => by
    unfold syndrome
    have hstep_ne : polymodStep32 d 0 ≠ 0 := fun h0 => hne (polymodStep32_zero_inj d h30 h31 h0)
    have ⟨hs30, hs31⟩ := polymodStep32_zero_high_bits d
    exact syndrome_ne_zero k (polymodStep32 d 0) hstep_ne hs30 hs31

private theorem foldl_polymodStep_xor_delta (x delta : UInt32) :
    ∀ (rest : List Nat),
      rest.foldl polymodStep (x ^^^ delta) =
      (rest.foldl polymodStep x) ^^^ syndrome rest.length delta
  | [] => by simp [syndrome]
  | v :: rest => by
    simp only [List.foldl_cons, List.length_cons, syndrome]
    have hstep : polymodStep (x ^^^ delta) v = polymodStep x v ^^^ polymodStep32 delta 0 := by
      unfold polymodStep
      have := polymodStep32_xor x delta (UInt32.ofNat v) 0
      simpa using this
    rw [hstep]
    exact foldl_polymodStep_xor_delta (polymodStep x v) (polymodStep32 delta 0) rest

private theorem list_set_split {α : Type} (xs : List α) (i : Nat) (v' : α) (hi : i < xs.length) :
    xs = xs.take i ++ [xs[i]] ++ xs.drop (i + 1) ∧
    xs.set i v' = xs.take i ++ [v'] ++ xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x rest ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.length_cons] at hi
      have ⟨h1, h2⟩ := ih i (by omega)
      constructor
      · simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons,
                   List.cons_append]
        congr 1
      · simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons,
                   List.cons_append]
        congr 1

/-- Theorem 3: Modifying any single 5-bit symbol in a valid Bech32m payload+checksum
    is guaranteed to fail `bech32mVerifyChecksum`. -/
theorem bech32m_detects_single_error (hrp : List Char) (dataWithChk : List Nat) (i v' : Nat)
    (hi : i < dataWithChk.length) (_hlen : dataWithChk.length ≤ 89)
    (hdata : ∀ v ∈ dataWithChk, v < 32) (hv' : v' < 32)
    (hne : v' ≠ dataWithChk[i])
    (hvalid : bech32mVerifyChecksum hrp dataWithChk = true) :
    bech32mVerifyChecksum hrp (dataWithChk.set i v') = false := by
  have ⟨horig, hmod⟩ := list_set_split dataWithChk i v' hi
  have hvi_lt : dataWithChk[i] < 32 := hdata dataWithChk[i] (List.getElem_mem hi)
  unfold bech32mVerifyChecksum bech32Polymod at hvalid ⊢
  have heq_orig : (hrpExpand hrp ++ dataWithChk).foldl polymodStep 1 = BECH32M_CONST :=
    beq_iff_eq.mp hvalid
  let pref := hrpExpand hrp ++ dataWithChk.take i
  let suff := dataWithChk.drop (i + 1)
  have hdecomp_orig : hrpExpand hrp ++ dataWithChk = pref ++ [dataWithChk[i]] ++ suff := by
    calc hrpExpand hrp ++ dataWithChk
        = hrpExpand hrp ++ (dataWithChk.take i ++ [dataWithChk[i]] ++ dataWithChk.drop (i + 1)) := by
            rw [← horig]
      _ = pref ++ [dataWithChk[i]] ++ suff := by simp [pref, suff, List.append_assoc]
  have hdecomp_mod : hrpExpand hrp ++ dataWithChk.set i v' = pref ++ [v'] ++ suff := by
    rw [hmod]; simp [pref, suff, List.append_assoc]
  rw [hdecomp_orig, List.foldl_append, List.foldl_append] at heq_orig
  rw [hdecomp_mod, List.foldl_append, List.foldl_append]
  let s := pref.foldl polymodStep 1
  simp only [List.foldl_cons, List.foldl_nil] at heq_orig ⊢
  let delta : UInt32 := UInt32.ofNat dataWithChk[i] ^^^ UInt32.ofNat v'
  have hstep_mod : polymodStep s v' = polymodStep s dataWithChk[i] ^^^ delta := by
    unfold polymodStep
    have hxor_v : UInt32.ofNat v' = UInt32.ofNat dataWithChk[i] ^^^ delta := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [delta]
    rw [hxor_v]
    unfold polymodStep32
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
    cases ((s &&& 0x1ffffff) <<< 5).toBitVec.getLsbD k <;>
    cases (UInt32.ofNat dataWithChk[i]).toBitVec.getLsbD k <;>
    cases delta.toBitVec.getLsbD k <;>
    cases (genMask (s >>> 25)).toBitVec.getLsbD k <;> rfl
  change (suff.foldl polymodStep (polymodStep s v') == BECH32M_CONST) = false
  rw [hstep_mod, foldl_polymodStep_xor_delta]
  have heq_orig' : suff.foldl polymodStep (polymodStep s dataWithChk[i]) = BECH32M_CONST := heq_orig
  rw [heq_orig']
  have hdelta_ne : delta ≠ 0 := by
    intro h0
    have heq_u : UInt32.ofNat dataWithChk[i] = UInt32.ofNat v' := by
      apply UInt32.eq_of_toBitVec_eq
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      have hk0 := congrArg (fun u => u.toBitVec.getLsbD k) h0
      simp only [delta, UInt32.toBitVec_xor, BitVec.getLsbD_xor] at hk0
      have hzero : (0 : UInt32).toBitVec.getLsbD k = false := BitVec.getLsbD_zero
      rw [hzero] at hk0
      cases h1 : (UInt32.ofNat dataWithChk[i]).toBitVec.getLsbD k <;>
      cases h2 : (UInt32.ofNat v').toBitVec.getLsbD k <;>
        rw [h1, h2] at hk0 <;> first | rfl | cases hk0
    have hnat : dataWithChk[i] = v' := by
      have h1 := congrArg UInt32.toNat heq_u
      simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega : dataWithChk[i] < 2 ^ 32),
                 Nat.mod_eq_of_lt (by omega : v' < 2 ^ 32)] at h1
      exact h1
    exact hne hnat.symm
  have hlt32_hi : ∀ n : Nat, n < 32 →
      (UInt32.ofNat n).toBitVec.getLsbD 30 = false ∧
      (UInt32.ofNat n).toBitVec.getLsbD 31 = false := by
    have hf : ∀ k : Fin 32,
        (UInt32.ofNat k.val).toBitVec.getLsbD 30 = false ∧
        (UInt32.ofNat k.val).toBitVec.getLsbD 31 = false := by decide
    intro n hn
    exact hf ⟨n, hn⟩
  have hd30 : delta.toBitVec.getLsbD 30 = false := by
    simp only [delta, UInt32.toBitVec_xor, BitVec.getLsbD_xor,
               (hlt32_hi _ hvi_lt).1, (hlt32_hi _ hv').1]; rfl
  have hd31 : delta.toBitVec.getLsbD 31 = false := by
    simp only [delta, UInt32.toBitVec_xor, BitVec.getLsbD_xor,
               (hlt32_hi _ hvi_lt).2, (hlt32_hi _ hv').2]; rfl
  have hsyn_ne : syndrome suff.length delta ≠ 0 := syndrome_ne_zero suff.length delta hdelta_ne hd30 hd31
  cases h : (BECH32M_CONST ^^^ syndrome suff.length delta == BECH32M_CONST) with
  | false => rfl
  | true =>
    exfalso
    have heq := beq_iff_eq.mp h
    apply hsyn_ne
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have hk' := congrArg (fun u => u.toBitVec.getLsbD k) heq
    simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor] at hk'
    have hzero : (0 : UInt32).toBitVec.getLsbD k = false := BitVec.getLsbD_zero
    rw [hzero]
    cases h1 : BECH32M_CONST.toBitVec.getLsbD k <;>
    cases h2 : (syndrome suff.length delta).toBitVec.getLsbD k <;>
      rw [h1, h2] at hk' <;> first | rfl | cases hk'

/-! ### Part 3: Bech32m String Codec -/

/-- Valid lowercase Bech32m HRP: length in `[1, 83]`, ASCII `[33, 126]`, no uppercase `'A'..'Z'`. -/
def validLowerHrp (hrp : List Char) : Bool :=
  1 ≤ hrp.length && hrp.length ≤ 83 &&
  hrp.all (fun c => 33 ≤ c.toNat && c.toNat ≤ 126 && !('A' ≤ c && c ≤ 'Z'))

/-- Split a character list at the LAST `'1'` separator. -/
def splitLastOne : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    match splitLastOne rest with
    | some (h, d) => some (c :: h, d)
    | none => if c == '1' then some ([], rest) else none

/-- Encode `(hrp, data)` as a Bech32m string. -/
def bech32mEncode (hrp : String) (data : List Nat) : Option String :=
  if !validLowerHrp hrp.toList || !data.all (fun v => v < 32) then none
  else
    let chk := bech32mCreateChecksum hrp.toList data
    some (hrp ++ "1" ++ String.ofList ((data ++ chk).map valToChar))

/-- Decode a Bech32m string into `(lowercase_hrp, data_5bit)`. -/
def bech32mDecode (s : String) : Option (String × List Nat) :=
  let cs := s.toList
  if cs.isEmpty then none
  else if !cs.all (fun c => 33 ≤ c.toNat && c.toNat ≤ 126) then none
  else
    let hasUpper := cs.any (fun c => 'A' ≤ c && c ≤ 'Z')
    let hasLower := cs.any (fun c => 'a' ≤ c && c ≤ 'z')
    if hasUpper && hasLower then none
    else
      let lower := cs.map asciiToLower
      match splitLastOne lower with
      | none => none
      | some (hrp, dataChars) =>
        if hrp.length == 0 || hrp.length > 83 || dataChars.length < 6 then none
        else
          match dataChars.mapM charToVal with
          | none => none
          | some dataVals =>
            if bech32mVerifyChecksum hrp dataVals then
              some (String.ofList hrp, dataVals.take (dataVals.length - 6))
            else none

private theorem splitLastOne_none_of_no_one :
    ∀ cs : List Char, (∀ c ∈ cs, c ≠ '1') → splitLastOne cs = none
  | [], _ => rfl
  | c :: rest, h => by
    unfold splitLastOne
    rw [splitLastOne_none_of_no_one rest (fun x hx => h x (List.mem_cons_of_mem c hx))]
    have hc : (c == '1') = false := beq_false_of_ne (h c (List.mem_cons_self ..))
    simp [hc]

private theorem splitLastOne_append_one (hrp dataChars : List Char)
    (hno : ∀ c ∈ dataChars, c ≠ '1') :
    splitLastOne (hrp ++ '1' :: dataChars) = some (hrp, dataChars) := by
  induction hrp with
  | nil =>
    simp only [List.nil_append]
    unfold splitLastOne
    rw [splitLastOne_none_of_no_one dataChars hno]
    simp
  | cons c rest ih =>
    simp only [List.cons_append]
    unfold splitLastOne
    rw [ih]

private theorem mapM_charToVal_map_valToChar :
    ∀ ds : List Nat, (∀ v ∈ ds, v < 32) → (ds.map valToChar).mapM charToVal = some ds
  | [], _ => rfl
  | v :: rest, h => by
    have hv := charToVal_valToChar v (h v (List.mem_cons_self ..))
    have hrest := mapM_charToVal_map_valToChar rest (fun x hx => h x (List.mem_cons_of_mem v hx))
    simp only [List.map_cons, List.mapM_cons, hv, hrest]
    rfl

private theorem list_map_id_of_eq {α : Type} (f : α → α) :
    ∀ xs : List α, (∀ x ∈ xs, f x = x) → xs.map f = xs
  | [], _ => rfl
  | x :: rest, h => by
    simp only [List.map_cons, h x (List.mem_cons_self ..),
               list_map_id_of_eq f rest (fun y hy => h y (List.mem_cons_of_mem x hy))]

/-- Theorem 2: Universal Bech32m encode/decode roundtrip. -/
theorem bech32mDecode_encode (hrp : String) (data : List Nat) (s : String)
    (h : bech32mEncode hrp data = some s) :
    bech32mDecode s = some (hrp, data) := by
  unfold bech32mEncode at h
  split at h
  · cases h
  · injection h with hs
    subst hs
    rename_i hok
    have hhrp : validLowerHrp hrp.toList = true := by
      cases hv : validLowerHrp hrp.toList <;> simp_all
    have hdata_all : data.all (fun v => decide (v < 32)) = true := by
      cases hd : data.all (fun v => decide (v < 32)) <;> simp_all
    have hdata_lt : ∀ v ∈ data, v < 32 := fun v hv =>
      of_decide_eq_true (List.all_eq_true.mp hdata_all v hv)
    have hhrp_bounds : 1 ≤ hrp.toList.length ∧ hrp.toList.length ≤ 83 ∧
        ∀ c ∈ hrp.toList, 33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ ('A' ≤ c && c ≤ 'Z') = false := by
      unfold validLowerHrp at hhrp
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hhrp
      rcases hhrp with ⟨⟨h1, h83⟩, hall⟩
      refine ⟨h1, h83, fun c hc => ?_⟩
      have h' := hall c hc
      exact ⟨h'.1.1, h'.1.2, h'.2⟩
    let chk := bech32mCreateChecksum hrp.toList data
    have hchk_lt : ∀ v ∈ chk, v < 32 := bech32mCreateChecksum_lt32 hrp.toList data
    have hall_lt : ∀ v ∈ data ++ chk, v < 32 := by
      intro v hv
      rcases List.mem_append.mp hv with h1 | h2
      · exact hdata_lt v h1
      · exact hchk_lt v h2
    let dataChars := (data ++ chk).map valToChar
    have htoList : (hrp ++ "1" ++ String.ofList dataChars).toList = hrp.toList ++ '1' :: dataChars := by
      simp [String.toList_append, List.append_assoc]
    have hcs_ascii : ∀ c ∈ hrp.toList ++ '1' :: dataChars,
        33 ≤ c.toNat ∧ c.toNat ≤ 126 ∧ ('A' ≤ c && c ≤ 'Z') = false := by
      intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact hhrp_bounds.2.2 c h1
      · rcases List.mem_cons.mp h2 with rfl | h3
        · decide
        · rcases List.mem_map.mp h3 with ⟨v, hv, rfl⟩
          exact valToChar_ascii_props v (hall_lt v hv)
    have hnot_empty : (hrp.toList ++ '1' :: dataChars).isEmpty = false := by
      cases hrp.toList <;> simp
    have hall_range : (hrp.toList ++ '1' :: dataChars).all
        (fun c => decide (33 ≤ c.toNat) && decide (c.toNat ≤ 126)) = true := by
      rw [List.all_eq_true]
      intro c hc
      have ⟨h1, h2, _⟩ := hcs_ascii c hc
      simp [h1, h2]
    have hno_upper : (hrp.toList ++ '1' :: dataChars).any (fun c => decide ('A' ≤ c) && decide (c ≤ 'Z')) = false := by
      rw [List.any_eq_false]
      intro c hc
      have hfalse := (hcs_ascii c hc).2.2
      simp [hfalse]
    have hmap_lower : (hrp.toList ++ '1' :: dataChars).map asciiToLower = hrp.toList ++ '1' :: dataChars := by
      apply list_map_id_of_eq
      intro c hc
      unfold asciiToLower
      rw [(hcs_ascii c hc).2.2]
      rfl
    have hno_one : ∀ c ∈ dataChars, c ≠ '1' := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨v, hv, rfl⟩
      exact valToChar_ne_one v (hall_lt v hv)
    have hsplit : splitLastOne (hrp.toList ++ '1' :: dataChars) = some (hrp.toList, dataChars) :=
      splitLastOne_append_one hrp.toList dataChars hno_one
    have hmapM : dataChars.mapM charToVal = some (data ++ chk) :=
      mapM_charToVal_map_valToChar (data ++ chk) hall_lt
    have hverify : bech32mVerifyChecksum hrp.toList (data ++ chk) = true :=
      bech32mVerifyChecksum_createChecksum hrp.toList data hdata_lt
    have hlen_ok : (hrp.toList.length == 0 || decide (hrp.toList.length > 83) ||
        decide (dataChars.length < 6)) = false := by
      have h1 := hhrp_bounds.1
      have h2 := hhrp_bounds.2.1
      have h3 : dataChars.length = data.length + 6 := by
        simp [dataChars, chk, bech32mCreateChecksum_length]
      have hb1 : (hrp.toList.length == 0) = false := by
        cases h0 : (hrp.toList.length == 0) with
        | false => rfl
        | true => have := beq_iff_eq.mp h0; omega
      have hb2 : decide (hrp.toList.length > 83) = false := decide_eq_false (by omega)
      have hb3 : decide (dataChars.length < 6) = false := decide_eq_false (by omega)
      simp [hb1, hb2, hb3]
    have htake : (data ++ chk).take ((data ++ chk).length - 6) = data := by
      have hcl : chk.length = 6 := rfl
      have hsub : (data ++ chk).length - 6 = data.length := by
        simp [hcl]
      rw [hsub, List.take_left]
    unfold bech32mDecode
    dsimp only
    rw [htoList]
    simp only [hnot_empty, Bool.false_eq_true, ↓reduceIte, hall_range, Bool.not_true,
               hno_upper, Bool.false_and, hmap_lower, hsplit, hlen_ok, hmapM, hverify, htake,
               String.ofList_toList]

/-! ### Part 4: MSB-First 8-to-5 and 5-to-8 Bit-Group Conversion -/

/-- MSB-first conversion from 8-bit bytes to 5-bit groups with zero-padding (`pad = true`).
    Since the residual bit count is always `< 5`, appending an 8-bit byte yields `8..12` bits,
    emitting either 1 (`< 10`) or 2 (`≥ 10`) five-bit groups without nested recursion. -/
def convertBits8to5 (bs : List UInt8) : List Nat :=
  go bs 0 0
where
  go : List UInt8 → Nat → Nat → List Nat
    | [], acc, bits =>
      if bits > 0 then [(acc * 2 ^ (5 - bits)) % 32]
      else []
    | b :: rest, acc, bits =>
      let acc' := acc * 256 + b.toNat
      let bits' := bits + 8
      if bits' ≥ 10 then
        let bits1 := bits' - 5
        let d1 := (acc' / 2 ^ bits1) % 32
        let bits2 := bits' - 10
        let d2 := ((acc' % 2 ^ bits1) / 2 ^ bits2) % 32
        d1 :: d2 :: go rest (acc' % 2 ^ bits2) bits2
      else
        let bits1 := bits' - 5
        let d1 := (acc' / 2 ^ bits1) % 32
        d1 :: go rest (acc' % 2 ^ bits1) bits1

/-- MSB-first conversion from 5-bit groups to 8-bit bytes without padding (`pad = false`). -/
def convertBits5to8 (ds : List Nat) : Option (List UInt8) :=
  go ds 0 0
where
  go : List Nat → Nat → Nat → Option (List UInt8)
    | [], acc, bits =>
      if bits ≥ 5 || acc % (2 ^ bits) != 0 then none
      else some []
    | d :: rest, acc, bits =>
      if d ≥ 32 then none
      else
        let acc' := acc * 32 + d
        let bits' := bits + 5
        if bits' ≥ 8 then
          let bits'' := bits' - 8
          let byte := UInt8.ofNat ((acc' / 2 ^ bits'') % 256)
          match go rest (acc' % 2 ^ bits'') bits'' with
          | some tail => some (byte :: tail)
          | none => none
        else
          go rest acc' bits'

/-! #### Bit-stream invariant for `convertBits8to5` / `convertBits5to8` -/

private def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, v => natToBits k (v / 2) ++ [v % 2 == 1]

private def bytesToBits (bs : List UInt8) : List Bool :=
  bs.flatMap (fun b => natToBits 8 b.toNat)

private def digits5ToBits (ds : List Nat) : List Bool :=
  ds.flatMap (fun d => natToBits 5 d)

private theorem natToBits_length (k v : Nat) : (natToBits k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

private theorem natToBits_zero (k : Nat) : natToBits k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [natToBits, Nat.zero_div, Nat.zero_mod, ih]
    rw [List.replicate_succ']
    rfl

private theorem mod_pow2_succ_div_two (v k : Nat) :
    (v % 2 ^ (k + 1)) / 2 = (v / 2) % 2 ^ k := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  have h1 := Nat.div_add_mod v (2 * 2 ^ k)
  have h2 := Nat.div_add_mod (v % (2 * 2 ^ k)) 2
  have hlt : v % (2 * 2 ^ k) < 2 * 2 ^ k := Nat.mod_lt v (by have := Nat.two_pow_pos k; omega)
  have hlt2 : (v % (2 * 2 ^ k)) / 2 < 2 ^ k := by omega
  have hrm : (v % (2 * 2 ^ k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hmul : 2 * 2 ^ k * (v / (2 * 2 ^ k)) = 2 * (2 ^ k * (v / (2 * 2 ^ k))) := by
    rw [Nat.mul_assoc]
  have hv : v = 2 * (2 ^ k * (v / (2 * 2 ^ k)) + (v % (2 * 2 ^ k)) / 2) + (v % (2 * 2 ^ k)) % 2 := by
    omega
  have hdiv : v / 2 = 2 ^ k * (v / (2 * 2 ^ k)) + (v % (2 * 2 ^ k)) / 2 := by omega
  rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

private theorem natToBits_mod (k v : Nat) : natToBits k (v % 2 ^ k) = natToBits k v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    simp only [natToBits]
    have hmod : (v % 2 ^ (k + 1)) % 2 = v % 2 := by
      have hdvd : 2 ∣ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ k)
      exact Nat.mod_mod_of_dvd v hdvd
    rw [mod_pow2_succ_div_two, hmod, ih]

private theorem natToBits_add (a b v : Nat) :
    natToBits (a + b) v = natToBits a (v / 2 ^ b) ++ natToBits b (v % 2 ^ b) := by
  induction b generalizing v with
  | zero => simp [natToBits]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [natToBits]
    rw [ih (v / 2), List.append_assoc]
    congr 1
    · rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ b), ← Nat.pow_succ]
    · have hmod : (v % 2 ^ (b + 1)) % 2 = v % 2 := by
        have hdvd : 2 ∣ 2 ^ (b + 1) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ b)
        exact Nat.mod_mod_of_dvd v hdvd
      rw [mod_pow2_succ_div_two, hmod]

private theorem natToBits_inj (k v w : Nat) (hv : v < 2 ^ k) (hw : w < 2 ^ k)
    (heq : natToBits k v = natToBits k w) : v = w := by
  induction k generalizing v w with
  | zero => omega
  | succ k ih =>
    simp only [natToBits] at heq
    have hlen : (natToBits k (v / 2)).length = (natToBits k (w / 2)).length := by
      simp [natToBits_length]
    have ⟨hl, hr⟩ := List.append_inj heq hlen
    have hdiv : v / 2 = w / 2 := ih (v / 2) (w / 2)
      (by rw [Nat.pow_succ] at hv; omega) (by rw [Nat.pow_succ] at hw; omega) hl
    have hbit : (v % 2 == 1) = (w % 2 == 1) := by simpa using hr
    have hmod : v % 2 = w % 2 := by
      have hv2 : v % 2 < 2 := Nat.mod_lt v (by omega)
      have hw2 : w % 2 < 2 := Nat.mod_lt w (by omega)
      cases h1 : v % 2 with
      | zero => cases h2 : w % 2 with
        | zero => rfl
        | succ m => simp [h1, h2] at hbit; omega
      | succ m => cases h2 : w % 2 with
        | zero => simp [h1, h2] at hbit; omega
        | succ m' => omega
    omega

private theorem convertBits8to5_go_spec (bs : List UInt8) :
    ∀ (acc bits : Nat), bits < 5 → acc < 2 ^ bits →
      let ds := convertBits8to5.go bs acc bits
      (∀ d ∈ ds, d < 32) ∧
      ∃ pad : Nat, pad < 5 ∧
        digits5ToBits ds = natToBits bits acc ++ bytesToBits bs ++ List.replicate pad false := by
  induction bs with
  | nil =>
    intro acc bits hbits hacc
    unfold convertBits8to5.go
    by_cases hpos : bits > 0
    · simp only [hpos, ↓reduceIte]
      refine ⟨fun d hd => ?_, 5 - bits, by omega, ?_⟩
      · simp only [List.mem_singleton] at hd; subst hd; exact Nat.mod_lt _ (by omega)
      · simp only [digits5ToBits, bytesToBits, List.flatMap_cons, List.flatMap_nil,
                   List.append_nil]
        rw [natToBits_mod 5]
        have h5 : 5 = bits + (5 - bits) := by omega
        have hadd := natToBits_add bits (5 - bits) (acc * 2 ^ (5 - bits))
        rw [← h5] at hadd
        rw [hadd]
        have hpow_pos : 0 < 2 ^ (5 - bits) := Nat.two_pow_pos _
        rw [Nat.mul_div_cancel _ hpow_pos, Nat.mul_mod_left, natToBits_zero]
    · simp only [hpos, ↓reduceIte]
      have hb0 : bits = 0 := by omega
      subst hb0
      refine ⟨by simp, 0, by omega, by simp [digits5ToBits, bytesToBits, natToBits]⟩
  | cons b rest ih =>
    intro acc bits hbits hacc
    unfold convertBits8to5.go
    let acc' := acc * 256 + b.toNat
    let bits' := bits + 8
    have hsplit_in : natToBits bits' acc' = natToBits bits acc ++ natToBits 8 b.toNat := by
      have h := natToBits_add bits 8 acc'
      have hb : b.toNat < 256 := b.toNat_lt
      have hdiv : acc' / 2 ^ 8 = acc := by omega
      have hmod : acc' % 2 ^ 8 = b.toNat := by omega
      rw [hdiv, hmod] at h
      exact h
    by_cases hge10 : bits + 8 ≥ 10
    · simp only [hge10, ↓reduceIte]
      let bits1 := bits' - 5
      let bits2 := bits' - 10
      have hmod2_lt : acc' % 2 ^ bits2 < 2 ^ bits2 := Nat.mod_lt _ (Nat.two_pow_pos bits2)
      have ⟨hrest_lt, pad, hpad_lt, hrest_bits⟩ := ih (acc' % 2 ^ bits2) bits2 (by omega) hmod2_lt
      refine ⟨?_, pad, hpad_lt, ?_⟩
      · intro d hmem
        rcases List.mem_cons.mp hmem with rfl | hmem1
        · exact Nat.mod_lt _ (by omega)
        · rcases List.mem_cons.mp hmem1 with rfl | hmem2
          · exact Nat.mod_lt _ (by omega)
          · exact hrest_lt d hmem2
      · simp only [digits5ToBits, List.flatMap_cons]
        change natToBits 5 ((acc' / 2 ^ bits1) % 32) ++
               (natToBits 5 (((acc' % 2 ^ bits1) / 2 ^ bits2) % 32) ++
                digits5ToBits (convertBits8to5.go rest (acc' % 2 ^ bits2) bits2)) = _
        rw [natToBits_mod 5, natToBits_mod 5, hrest_bits]
        have hstep1 : natToBits bits' acc' =
            natToBits 5 (acc' / 2 ^ bits1) ++ natToBits bits1 (acc' % 2 ^ bits1) := by
          have hb : bits' = 5 + bits1 := by omega
          have hadd := natToBits_add 5 bits1 acc'
          rw [← hb] at hadd; exact hadd
        have hstep2 : natToBits bits1 (acc' % 2 ^ bits1) =
            natToBits 5 ((acc' % 2 ^ bits1) / 2 ^ bits2) ++
            natToBits bits2 ((acc' % 2 ^ bits1) % 2 ^ bits2) := by
          have hb : bits1 = 5 + bits2 := by omega
          have hadd := natToBits_add 5 bits2 (acc' % 2 ^ bits1)
          rw [← hb] at hadd; exact hadd
        have hmod_mod : (acc' % 2 ^ bits1) % 2 ^ bits2 = acc' % 2 ^ bits2 := by
          have hdvd : 2 ^ bits2 ∣ 2 ^ bits1 := Nat.pow_dvd_pow 2 (by omega)
          exact Nat.mod_mod_of_dvd acc' hdvd
        rw [hmod_mod] at hstep2
        rw [hstep2] at hstep1
        simp only [bytesToBits, List.flatMap_cons, ← List.append_assoc]
        rw [← hsplit_in, hstep1]
        simp only [List.append_assoc]
    · simp only [hge10, ↓reduceIte]
      let bits1 := bits' - 5
      have hmod1_lt : acc' % 2 ^ bits1 < 2 ^ bits1 := Nat.mod_lt _ (Nat.two_pow_pos bits1)
      have ⟨hrest_lt, pad, hpad_lt, hrest_bits⟩ := ih (acc' % 2 ^ bits1) bits1 (by omega) hmod1_lt
      refine ⟨?_, pad, hpad_lt, ?_⟩
      · intro d hmem
        rcases List.mem_cons.mp hmem with rfl | hmem1
        · exact Nat.mod_lt _ (by omega)
        · exact hrest_lt d hmem1
      · simp only [digits5ToBits, List.flatMap_cons]
        change natToBits 5 ((acc' / 2 ^ bits1) % 32) ++
               digits5ToBits (convertBits8to5.go rest (acc' % 2 ^ bits1) bits1) = _
        rw [natToBits_mod 5, hrest_bits]
        have hstep1 : natToBits bits' acc' =
            natToBits 5 (acc' / 2 ^ bits1) ++ natToBits bits1 (acc' % 2 ^ bits1) := by
          have hb : bits' = 5 + bits1 := by omega
          have hadd := natToBits_add 5 bits1 acc'
          rw [← hb] at hadd; exact hadd
        simp only [bytesToBits, List.flatMap_cons, ← List.append_assoc]
        rw [← hsplit_in, hstep1]

theorem convertBits8to5_lt32 (bs : List UInt8) : ∀ d ∈ convertBits8to5 bs, d < 32 :=
  (convertBits8to5_go_spec bs 0 0 (by omega) (by decide)).1

theorem convertBits8to5_bits_spec (bs : List UInt8) :
    ∃ pad : Nat, pad < 5 ∧
      digits5ToBits (convertBits8to5 bs) = bytesToBits bs ++ List.replicate pad false := by
  unfold convertBits8to5
  rcases (convertBits8to5_go_spec bs 0 0 (by omega) (by decide)).2 with ⟨pad, hpad, heq⟩
  exact ⟨pad, hpad, by simpa [natToBits] using heq⟩

private theorem digits5ToBits_length (ds : List Nat) : (digits5ToBits ds).length = 5 * ds.length := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [digits5ToBits, List.flatMap_cons, List.length_append, natToBits_length,
               List.length_cons] at ih ⊢
    omega

private theorem bytesToBits_length (bs : List UInt8) : (bytesToBits bs).length = 8 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [bytesToBits, List.flatMap_cons, List.length_append, natToBits_length,
               List.length_cons] at ih ⊢
    omega

private theorem convertBits5to8_go_spec (ds : List Nat) :
    ∀ (bs : List UInt8) (acc bits pad : Nat),
      (∀ d ∈ ds, d < 32) →
      bits < 8 → acc < 2 ^ bits → pad < 5 →
      natToBits bits acc ++ digits5ToBits ds = bytesToBits bs ++ List.replicate pad false →
      convertBits5to8.go ds acc bits = some bs := by
  induction ds with
  | nil =>
    intro bs acc bits pad _ hbits hacc hpad heq
    simp only [digits5ToBits, List.flatMap_nil, List.append_nil] at heq
    have hlen := congrArg List.length heq
    simp only [natToBits_length, List.length_append, bytesToBits_length, List.length_replicate] at hlen
    have hbs_nil : bs = [] := by
      cases bs with
      | nil => rfl
      | cons _ _ => simp at hlen; omega
    subst hbs_nil
    simp only [bytesToBits, List.flatMap_nil, List.nil_append] at heq
    have hbp : bits = pad := by simpa using hlen
    have hacc0 : acc = 0 := by
      apply natToBits_inj bits acc 0 hacc (Nat.two_pow_pos bits)
      rw [heq, ← hbp, natToBits_zero]
    unfold convertBits5to8.go
    have hc1 : decide (bits ≥ 5) = false := decide_eq_false (by omega)
    have hc2 : (acc % 2 ^ bits != 0) = false := by
      rw [hacc0, Nat.zero_mod]
      rfl
    simp [hc1, hc2]
  | cons d rest ih =>
    intro bs acc bits pad hd_all hbits hacc hpad heq
    have hd_lt : d < 32 := hd_all d (List.mem_cons_self ..)
    have hrest_lt : ∀ x ∈ rest, x < 32 := fun x hx => hd_all x (List.mem_cons_of_mem d hx)
    let acc' := acc * 32 + d
    let bits' := bits + 5
    have hacc' : acc' < 2 ^ bits' := by
      have hp : 2 ^ bits' = 2 ^ bits * 32 := Nat.pow_add 2 bits 5
      have hmul : (acc + 1) * 32 ≤ 2 ^ bits * 32 := Nat.mul_le_mul_right 32 (by omega)
      omega
    have hcomb : natToBits bits' acc' = natToBits bits acc ++ natToBits 5 d := by
      have h := natToBits_add bits 5 acc'
      have hdiv : acc' / 2 ^ 5 = acc := by omega
      have hmod : acc' % 2 ^ 5 = d := by omega
      rw [hdiv, hmod] at h
      exact h
    have heq' : natToBits bits' acc' ++ digits5ToBits rest = bytesToBits bs ++ List.replicate pad false := by
      rw [hcomb, List.append_assoc]
      simpa [digits5ToBits, List.flatMap_cons] using heq
    unfold convertBits5to8.go
    have hnot32 : ¬ (d ≥ 32) := by omega
    simp only [hnot32, ↓reduceIte]
    by_cases hge8 : bits' ≥ 8
    · change (if bits' ≥ 8 then
                let bits'' := bits' - 8
                let byte := UInt8.ofNat ((acc' / 2 ^ bits'') % 256)
                match convertBits5to8.go rest (acc' % 2 ^ bits'') bits'' with
                | some tail => some (byte :: tail)
                | none => none
              else convertBits5to8.go rest acc' bits') = some bs
      simp only [hge8, ↓reduceIte]
      have hlen := congrArg List.length heq'
      simp only [List.length_append, natToBits_length, digits5ToBits_length,
                 bytesToBits_length, List.length_replicate] at hlen
      cases bs with
      | nil => simp at hlen; omega
      | cons b bs_rest =>
        let bits'' := bits' - 8
        have hsplit8 : natToBits bits' acc' =
            natToBits 8 ((acc' / 2 ^ bits'') % 256) ++ natToBits bits'' (acc' % 2 ^ bits'') := by
          have hb8 : bits' = 8 + bits'' := by omega
          have hadd := natToBits_add 8 bits'' acc'
          rw [← hb8] at hadd
          rw [hadd, natToBits_mod 8]
        rw [hsplit8, List.append_assoc] at heq'
        simp only [bytesToBits, List.flatMap_cons, List.append_assoc] at heq'
        have hlen8 : (natToBits 8 ((acc' / 2 ^ bits'') % 256)).length = (natToBits 8 b.toNat).length := by
          simp [natToBits_length]
        have ⟨hb_bits, htail_bits⟩ := List.append_inj heq' hlen8
        have hb_nat : (acc' / 2 ^ bits'') % 256 = b.toNat :=
          natToBits_inj 8 _ _ (Nat.mod_lt _ (by omega)) b.toNat_lt hb_bits
        have hb_eq : UInt8.ofNat ((acc' / 2 ^ bits'') % 256) = b := by
          rw [hb_nat]; exact UInt8.ofNat_toNat
        have hrec := ih bs_rest (acc' % 2 ^ bits'') bits'' pad hrest_lt
          (by omega) (Nat.mod_lt _ (Nat.two_pow_pos bits'')) hpad htail_bits
        rw [hrec, hb_eq]
    · change (if bits' ≥ 8 then
                let bits'' := bits' - 8
                let byte := UInt8.ofNat ((acc' / 2 ^ bits'') % 256)
                match convertBits5to8.go rest (acc' % 2 ^ bits'') bits'' with
                | some tail => some (byte :: tail)
                | none => none
              else convertBits5to8.go rest acc' bits') = some bs
      simp only [hge8, ↓reduceIte]
      exact ih bs acc' bits' pad hrest_lt (by omega) hacc' hpad heq'

/-- Theorem 4: Universal 8-to-5 followed by 5-to-8 bit-group roundtrip. -/
theorem convertBits5to8_8to5 (bs : List UInt8) :
    convertBits5to8 (convertBits8to5 bs) = some bs := by
  have hlt := convertBits8to5_lt32 bs
  rcases convertBits8to5_bits_spec bs with ⟨pad, hpad, heq⟩
  unfold convertBits5to8
  exact convertBits5to8_go_spec (convertBits8to5 bs) bs 0 0 pad hlt
    (by omega) (by decide) hpad (by simpa [natToBits] using heq)

theorem convertBits8to5_length_32 (root32 : List UInt8) (h : root32.length = 32) :
    (convertBits8to5 root32).length = 52 := by
  rcases convertBits8to5_bits_spec root32 with ⟨pad, hpad, heq⟩
  have hlen := congrArg List.length heq
  simp only [digits5ToBits_length, List.length_append, bytesToBits_length,
             List.length_replicate, h] at hlen
  omega

/-! ### Part 5: BIP-360 P2MR Witness-v2 (`bc1z`) Address Codec -/

/-- BIP-360 P2MR SegWit witness version (`2` → Bech32m char `'z'`). -/
def P2MR_WITNESS_VERSION : Nat := 2

/-- Encode a 32-byte P2MR Merkle root as a BIP-360 Bech32m address (e.g. `bc1z...`). -/
def p2mrAddressEncode (hrp : String) (root32 : List UInt8) : Option String :=
  if validLowerHrp hrp.toList && hrp.length ≤ 30 && root32.length == 32 then
    bech32mEncode hrp (P2MR_WITNESS_VERSION :: convertBits8to5 root32)
  else none

/-- Decode and validate a BIP-360 P2MR Bech32m address against `expectedHrp`. -/
def p2mrAddressDecode (expectedHrp : String) (addr : String) : Option (List UInt8) :=
  if !(validLowerHrp expectedHrp.toList && expectedHrp.length ≤ 30 && addr.length ≤ 90) then none
  else
    match bech32mDecode addr with
    | none => none
    | some (hrp, data5) =>
      if hrp != expectedHrp then none
      else
        match data5 with
        | ver :: rest =>
          if ver != P2MR_WITNESS_VERSION then none
          else
            match convertBits5to8 rest with
            | some root => if root.length == 32 then some root else none
            | none => none
        | [] => none

/-- Theorem 5: Universal P2MR address encode/decode roundtrip. -/
theorem p2mrAddressDecode_encode (hrp : String) (root32 : List UInt8) (addr : String)
    (h : p2mrAddressEncode hrp root32 = some addr) :
    p2mrAddressDecode hrp addr = some root32 := by
  unfold p2mrAddressEncode at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨hhrp, hhrplen⟩, hrootlen⟩
    have hdec := bech32mDecode_encode hrp (P2MR_WITNESS_VERSION :: convertBits8to5 root32) addr h
    have haddr_len : addr.length ≤ 90 := by
      unfold bech32mEncode at h
      split at h
      · cases h
      · injection h with ha
        subst ha
        have hlen52 := convertBits8to5_length_32 root32 hrootlen
        have htoList : (hrp ++ "1" ++ String.ofList
            (((P2MR_WITNESS_VERSION :: convertBits8to5 root32) ++
              bech32mCreateChecksum hrp.toList (P2MR_WITNESS_VERSION :: convertBits8to5 root32)).map valToChar)).length =
            hrp.length + 60 := by
          simp only [String.length_append, String.length_ofList, List.length_map,
                     List.length_append, List.length_cons, hlen52, bech32mCreateChecksum_length]
          change hrp.length + 1 + (52 + 1 + 6) = hrp.length + 60
          omega
        omega
    unfold p2mrAddressDecode
    have hguard : (!(validLowerHrp hrp.toList && decide (hrp.length ≤ 30) && decide (addr.length ≤ 90))) = false := by
      simp [hhrp, hhrplen, haddr_len]
    rw [hguard]
    simp only [Bool.false_eq_true, ↓reduceIte, hdec, bne_self_eq_false,
               convertBits5to8_8to5, hrootlen, beq_self_eq_true]
  · cases h

private theorem startsWith_append_self (p s : String) : (p ++ s).startsWith p = true := by
  simp only [String.startsWith, String.Slice.startsWith_string_iff, String.copy_toSlice,
             String.toList_append, List.prefix_append]

/-- Theorem 6: Every mainnet P2MR address has length 62 and starts with `"bc1z"`. -/
theorem p2mrAddressEncode_mainnet_format (root32 : List UInt8) (addr : String)
    (h : p2mrAddressEncode "bc" root32 = some addr) :
    addr.length = 62 ∧ addr.startsWith "bc1z" = true := by
  unfold p2mrAddressEncode at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    have hrootlen : root32.length = 32 := hcond.2
    unfold bech32mEncode at h
    split at h
    · cases h
    · injection h with ha
      subst ha
      have hlen52 := convertBits8to5_length_32 root32 hrootlen
      let tail := (convertBits8to5 root32 ++
        bech32mCreateChecksum "bc".toList (P2MR_WITNESS_VERSION :: convertBits8to5 root32)).map valToChar
      have hstr : ("bc" ++ "1" ++ String.ofList
          (((P2MR_WITNESS_VERSION :: convertBits8to5 root32) ++
            bech32mCreateChecksum "bc".toList (P2MR_WITNESS_VERSION :: convertBits8to5 root32)).map valToChar)) =
          "bc1z" ++ String.ofList tail := by
        apply String.ext
        simp [tail, P2MR_WITNESS_VERSION, valToChar, String.toList_append]
      rw [hstr]
      constructor
      · have htlen : tail.length = 58 := by
          simp [tail, hlen52, bech32mCreateChecksum_length]
        have h4 : "bc1z".length = 4 := rfl
        rw [String.length_append, h4, String.length_ofList, htlen]
      · exact startsWith_append_self "bc1z" (String.ofList tail)
  · cases h

/-! ### Part 6: Kernel-Verified BIP-350 Test Vectors -/

theorem bip350_vector_empty_a :
    bech32mEncode "a" [] = some "a1lqfn3a" := rfl

theorem bip350_vector_empty_a_upper_decode :
    bech32mDecode "A1LQFN3A" = some ("a", []) := rfl

theorem bip350_vector_mixed_case_rejected :
    bech32mDecode "A1lqfn3a" = none := rfl

theorem bip350_vector_taproot_v1 :
    bech32mEncode "bc" (1 :: convertBits8to5 [
      0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac,
      0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07,
      0x02, 0x9b, 0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9,
      0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98]) =
    some "bc1p0xlxvlhemja6c4dqv22uapctqupfhlxm9h8z3k2e72q4k9hcz7vqzk5jj0" := rfl

end Secp521r1.Bech32m
