/-
  Formal verification of the 8-tooth signed comb (d = 66, 8 * 66 = 528 >= 521)
  and 32-entry odd-multiple generator table (`preG[i] = (2*i + 1) * G`, `i = 0..31`)
  for NIST P-521.

  Every theorem in this file is kernel-checked with zero `sorry`s, zero custom axioms,
  and zero `native_decide`.
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Group
import Secp521r1Proofs.RCB
import Secp521r1Proofs.Comb8Witness

set_option exponentiation.threshold 1024

namespace Secp521r1.Comb8

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.RCB
open Secp521r1.Comb8Witness

/-! ### Part 1: 8-tooth signed comb scalar recoding and bit decomposition (`d = 66`) -/

/-- Signed-comb offset `(2^528 - 1) mod N` for 8 teeth of spacing `d = 66`. -/
def COMB8_OFFSET : Nat := (2 ^ 528 - 1) % N

/-- Modular inverse of 2 modulo `N` (`N` is odd, so `(N + 1) / 2`). -/
def COMB8_INV2 : Nat := (N + 1) / 2

theorem comb8_offset_lt_N : COMB8_OFFSET < N := Nat.mod_lt _ N_pos

theorem comb8_inv2_exact : (2 * COMB8_INV2) % N = 1 := by
  unfold COMB8_INV2 N
  omega

/-- Theorem: Recoded scalar `s = ((a + COMB8_OFFSET) * COMB8_INV2) % N` satisfies
    `2 * s ≡ a + (2^528 - 1) (mod N)`. -/
theorem comb8_scalar_recode_mod (a : Nat) (_ha : a < N) :
    let s := ((a + COMB8_OFFSET) * COMB8_INV2) % N
    (2 * s) % N = (a + (2 ^ 528 - 1)) % N := by
  dsimp only
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmul : 2 * ((a + COMB8_OFFSET) * COMB8_INV2) = (a + COMB8_OFFSET) * (2 * COMB8_INV2) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
  rw [hmul, Nat.mul_mod, comb8_inv2_exact, Nat.mul_one, Nat.mod_mod]
  unfold COMB8_OFFSET
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Theorem: Exact `Nat` roundtrip for 8-tooth signed-comb scalar recoding:
    `2 * s - (2^528 - 1) ≡ a (mod N)` for every canonical scalar `a < N`. -/
theorem comb8_scalar_recode (a : Nat) (ha : a < N) :
    let s := ((a + COMB8_OFFSET) * COMB8_INV2) % N
    (2 * s + N - COMB8_OFFSET) % N = a := by
  dsimp only
  have hoff : COMB8_OFFSET < N := comb8_offset_lt_N
  have h2s : (2 * (((a + COMB8_OFFSET) * COMB8_INV2) % N)) % N = (a + COMB8_OFFSET) % N := by
    have h := comb8_scalar_recode_mod a ha
    dsimp only at h
    rw [h]
    unfold COMB8_OFFSET
    rw [Nat.add_mod a ((2 ^ 528 - 1) % N) N, Nat.mod_mod, ← Nat.add_mod]
  have hadd : 2 * (((a + COMB8_OFFSET) * COMB8_INV2) % N) + N - COMB8_OFFSET =
              2 * (((a + COMB8_OFFSET) * COMB8_INV2) % N) + (N - COMB8_OFFSET) := by omega
  rw [hadd, Nat.add_mod, h2s, ← Nat.add_mod]
  have hre : a + COMB8_OFFSET + (N - COMB8_OFFSET) = a + N * 1 := by omega
  rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

private theorem div_mod_split (x a b : Nat) :
    x % (2 ^ a) + 2 ^ a * ((x / 2 ^ a) % (2 ^ b)) = x % (2 ^ (a + b)) := by
  have hpow : 2 ^ (a + b) = 2 ^ a * 2 ^ b := Nat.pow_add 2 a b
  rw [hpow]
  have hdm1 := Nat.div_add_mod x (2 ^ a)
  have hdm2 := Nat.div_add_mod (x / 2 ^ a) (2 ^ b)
  have hlt1 : x % 2 ^ a < 2 ^ a := Nat.mod_lt x (Nat.two_pow_pos a)
  have hlt2 : (x / 2 ^ a) % 2 ^ b < 2 ^ b := Nat.mod_lt _ (Nat.two_pow_pos b)
  have hlt_sum : x % 2 ^ a + 2 ^ a * ((x / 2 ^ a) % 2 ^ b) < 2 ^ a * 2 ^ b := by
    have hle : (x / 2 ^ a) % 2 ^ b + 1 ≤ 2 ^ b := hlt2
    have hmul : 2 ^ a * ((x / 2 ^ a) % 2 ^ b + 1) ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul_left _ hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have hdecomp :
      x = (x % 2 ^ a + 2 ^ a * ((x / 2 ^ a) % 2 ^ b)) +
          (2 ^ a * 2 ^ b) * ((x / 2 ^ a) / 2 ^ b) := by
    have heq : 2 ^ a * (x / 2 ^ a) =
        2 ^ a * (2 ^ b * ((x / 2 ^ a) / 2 ^ b) + (x / 2 ^ a) % 2 ^ b) := by
      rw [hdm2]
    rw [Nat.mul_add, ← Nat.mul_assoc] at heq
    omega
  calc x % 2 ^ a + 2 ^ a * ((x / 2 ^ a) % 2 ^ b)
      = (x % 2 ^ a + 2 ^ a * ((x / 2 ^ a) % 2 ^ b)) % (2 ^ a * 2 ^ b) :=
          (Nat.mod_eq_of_lt hlt_sum).symm
    _ = ((x % 2 ^ a + 2 ^ a * ((x / 2 ^ a) % 2 ^ b)) +
          (2 ^ a * 2 ^ b) * ((x / 2 ^ a) / 2 ^ b)) % (2 ^ a * 2 ^ b) := by
          rw [Nat.add_mul_mod_self_left]
    _ = x % (2 ^ a * 2 ^ b) := by rw [← hdecomp]

/-- Theorem: 8-tooth bit decomposition for any 521-bit scalar:
    splitting `s` at bit offsets `0, 66, 132, 198, 264, 330, 396, 462`
    (7 slices of 66 bits plus a 59-bit top slice, `462 + 59 = 521`) reconstructs `s` exactly. -/
theorem comb8_bit_decomp (s : Nat) (hs : s < 2 ^ 521) :
    bitSum s 66
    + 2 ^ 66  * bitSum (s / 2 ^ 66)  66
    + 2 ^ 132 * bitSum (s / 2 ^ 132) 66
    + 2 ^ 198 * bitSum (s / 2 ^ 198) 66
    + 2 ^ 264 * bitSum (s / 2 ^ 264) 66
    + 2 ^ 330 * bitSum (s / 2 ^ 330) 66
    + 2 ^ 396 * bitSum (s / 2 ^ 396) 66
    + 2 ^ 462 * bitSum (s / 2 ^ 462) 59 = s := by
  repeat rw [bitSum_eq_mod]
  rw [div_mod_split s 66 66]
  rw [div_mod_split s 132 66]
  rw [div_mod_split s 198 66]
  rw [div_mod_split s 264 66]
  rw [div_mod_split s 330 66]
  rw [div_mod_split s 396 66]
  rw [div_mod_split s 462 59]
  exact Nat.mod_eq_of_lt hs

/-- Unsigned 8-tooth partial bit sum over columns `0..m-1`. -/
def comb8UnsignedSum (s m : Nat) : Nat :=
  bitSum s m
  + 2 ^ 66  * bitSum (s / 2 ^ 66)  m
  + 2 ^ 132 * bitSum (s / 2 ^ 132) m
  + 2 ^ 198 * bitSum (s / 2 ^ 198) m
  + 2 ^ 264 * bitSum (s / 2 ^ 264) m
  + 2 ^ 330 * bitSum (s / 2 ^ 330) m
  + 2 ^ 396 * bitSum (s / 2 ^ 396) m
  + 2 ^ 462 * bitSum (s / 2 ^ 462) m

/-- Sum of the 8 tooth weights `1 + 2^66 + 2^132 + ... + 2^462`. -/
def comb8ToothWeightSum : Int :=
  (1 : Int) + 2 ^ 66 + 2 ^ 132 + 2 ^ 198 + 2 ^ 264 + 2 ^ 330 + 2 ^ 396 + 2 ^ 462

/-- Signed scalar contribution of column `k` (`0 ≤ k < 66`) across all 8 teeth. -/
def comb8ColWeight (s k : Nat) : Int :=
  let bit (j : Nat) : Int := ((s / 2 ^ (66 * j + k)) % 2 : Nat)
  (2 * bit 0 - 1) * (2 ^ 0 : Int)
  + (2 * bit 1 - 1) * (2 ^ 66 : Int)
  + (2 * bit 2 - 1) * (2 ^ 132 : Int)
  + (2 * bit 3 - 1) * (2 ^ 198 : Int)
  + (2 * bit 4 - 1) * (2 ^ 264 : Int)
  + (2 * bit 5 - 1) * (2 ^ 330 : Int)
  + (2 * bit 6 - 1) * (2 ^ 396 : Int)
  + (2 * bit 7 - 1) * (2 ^ 462 : Int)

/-- Weighted sum `sum_{k=0}^{m-1} 2^k * comb8ColWeight s k`. -/
def comb8SignedSum (s : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => comb8SignedSum s m + (2 ^ m : Int) * comb8ColWeight s m

/-- 66-step Horner loop evaluating columns `k = 65, 64, ..., 0`. -/
def comb8Horner (s : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => 2 * comb8Horner s m + comb8ColWeight s (65 - m)

private theorem div_pow_add_mod2 (s a k : Nat) :
    (s / 2 ^ (a + k)) % 2 = ((s / 2 ^ a) / 2 ^ k) % 2 := by
  rw [Nat.pow_add, Nat.div_div_eq_div_mul]

private theorem tooth0_step_alg (u b pm : Int) :
    (2 * u - 1 * (pm - 1)) + pm * ((2 * b - 1) * 1) =
    2 * (u + pm * b) - 1 * (2 * pm - 1) := by
  grind

private theorem tooth_step_alg (u b w pm : Int) :
    (2 * u - w * (pm - 1)) + pm * ((2 * b - 1) * w) =
    2 * (u + w * (pm * b)) - w * (2 * pm - 1) := by
  grind

private theorem comb8_sum_combine (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int) :
    (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) + (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) =
    (a0 + b0) + (a1 + b1) + (a2 + b2) + (a3 + b3) +
    (a4 + b4) + (a5 + b5) + (a6 + b6) + (a7 + b7) := by
  omega

private theorem comb8_mul_distrib (pm x0 x1 x2 x3 x4 x5 x6 x7 : Int) :
    pm * (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7) =
    pm * x0 + pm * x1 + pm * x2 + pm * x3 + pm * x4 + pm * x5 + pm * x6 + pm * x7 := by
  repeat rw [Int.mul_add]

private theorem comb8_sub_distrib (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : Int) :
    2 * (a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7) - (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7) =
    (2 * a0 - b0) + (2 * a1 - b1) + (2 * a2 - b2) + (2 * a3 - b3) +
    (2 * a4 - b4) + (2 * a5 - b5) + (2 * a6 - b6) + (2 * a7 - b7) := by
  omega

private theorem comb8_add_mul_distrib (w0 w1 w2 w3 w4 w5 w6 w7 k : Int) :
    (w0 + w1 + w2 + w3 + w4 + w5 + w6 + w7) * k =
    w0 * k + w1 * k + w2 * k + w3 * k + w4 * k + w5 * k + w6 * k + w7 * k := by
  repeat rw [Int.add_mul]

private theorem comb8SignedSum_zero (s : Nat) : comb8SignedSum s 0 = 0 := rfl

private theorem comb8SignedSum_succ (s m : Nat) :
    comb8SignedSum s (m + 1) = comb8SignedSum s m + (2 ^ m : Int) * comb8ColWeight s m := rfl

private theorem natCast_pow_two (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Int.pow_succ, Int.natCast_mul, ih]
    rfl

theorem comb8SignedSum_eq_unsigned (s : Nat) : ∀ m : Nat,
    comb8SignedSum s m =
      2 * (comb8UnsignedSum s m : Int) - comb8ToothWeightSum * ((2 ^ m : Int) - 1)
  | 0 => by
    simp [comb8SignedSum, comb8UnsignedSum, bitSum]
  | m + 1 => by
    have ih := comb8SignedSum_eq_unsigned s m
    rw [comb8SignedSum_succ, ih]
    unfold comb8UnsignedSum comb8ColWeight comb8ToothWeightSum
    simp only [bitSum, Nat.mul_zero, Nat.zero_add, Int.pow_zero,
      div_pow_add_mod2 s 66 m, div_pow_add_mod2 s 132 m, div_pow_add_mod2 s 198 m,
      div_pow_add_mod2 s 264 m, div_pow_add_mod2 s 330 m, div_pow_add_mod2 s 396 m,
      div_pow_add_mod2 s 462 m]
    have hp : ((2 : Int) ^ (m + 1)) = 2 * (2 ^ m : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hp]
    simp only [Int.natCast_add, Int.natCast_mul, natCast_pow_two]
    rw [comb8_add_mul_distrib, comb8_add_mul_distrib, comb8_sub_distrib, comb8_sub_distrib,
        comb8_mul_distrib, comb8_sum_combine]
    rw [tooth0_step_alg _ _ (2 ^ m : Int),
      tooth_step_alg _ _ (2 ^ 66 : Int) (2 ^ m : Int),
      tooth_step_alg _ _ (2 ^ 132 : Int) (2 ^ m : Int),
      tooth_step_alg _ _ (2 ^ 198 : Int) (2 ^ m : Int),
      tooth_step_alg _ _ (2 ^ 264 : Int) (2 ^ m : Int),
      tooth_step_alg _ _ (2 ^ 330 : Int) (2 ^ m : Int),
      tooth_step_alg _ _ (2 ^ 396 : Int) (2 ^ m : Int),
      tooth_step_alg _ _ (2 ^ 462 : Int) (2 ^ m : Int)]
    simp only [Int.mul_add]

theorem comb8UnsignedSum_66_exact (s : Nat) (hs : s < 2 ^ 521) :
    comb8UnsignedSum s 66 = s := by
  unfold comb8UnsignedSum
  have htop : s / 2 ^ 462 < 2 ^ 59 := by
    have hpow : 2 ^ 521 = 2 ^ 462 * 2 ^ 59 := by decide
    rw [hpow] at hs
    exact Nat.div_lt_of_lt_mul hs
  have htop66 : s / 2 ^ 462 < 2 ^ 66 := by
    have hle : 2 ^ 59 ≤ 2 ^ 66 := by decide
    omega
  have h59 : bitSum (s / 2 ^ 462) 66 = bitSum (s / 2 ^ 462) 59 := by
    rw [bitSum_eq_self _ 66 htop66, bitSum_eq_self _ 59 htop]
  rw [h59]
  exact comb8_bit_decomp s hs

/-- Theorem: The 66-column signed sum equals `2 * s - (2^528 - 1)` for every 521-bit scalar. -/
theorem comb8SignedSum_66_exact (s : Nat) (hs : s < 2 ^ 521) :
    comb8SignedSum s 66 = 2 * (s : Int) - (2 ^ 528 - 1 : Int) := by
  rw [comb8SignedSum_eq_unsigned s 66, comb8UnsignedSum_66_exact s hs]
  have hgeom : comb8ToothWeightSum * ((2 ^ 66 : Int) - 1) = (2 ^ 528 - 1 : Int) := by
    unfold comb8ToothWeightSum
    decide
  rw [hgeom]

private theorem comb8Horner_step_alg (h c p rest : Int) :
    (2 * h + c) * p + rest = h * (2 * p) + (rest + p * c) := by
  grind

private theorem comb8Horner_inv (s : Nat) : ∀ k : Nat, k ≤ 66 →
    comb8Horner s k * (2 ^ (66 - k) : Int) + comb8SignedSum s (66 - k) = comb8SignedSum s 66
  | 0, _ => by simp [comb8Horner]
  | k + 1, hk => by
    have ih := comb8Horner_inv s k (by omega)
    have hsub : 66 - k = (65 - k) + 1 := by omega
    have hsub2 : 66 - (k + 1) = 65 - k := by omega
    rw [hsub, comb8SignedSum_succ] at ih
    rw [hsub2]
    unfold comb8Horner
    have hp : (2 ^ ((65 - k) + 1) : Int) = 2 * (2 ^ (65 - k) : Int) := by
      rw [Int.pow_succ, Int.mul_comm]
    rw [hp] at ih
    rw [comb8Horner_step_alg]
    exact ih

/-- Theorem: The 66-step signed-comb Horner loop equals `2 * s - (2^528 - 1)` for every `s < 2^521`. -/
theorem comb8Horner_exact (s : Nat) (hs : s < 2 ^ 521) :
    comb8Horner s 66 = 2 * (s : Int) - (2 ^ 528 - 1 : Int) := by
  have h := comb8Horner_inv s 66 (Nat.le_refl 66)
  rw [Nat.sub_self, Int.pow_zero, Int.mul_one, comb8SignedSum_zero, Int.add_zero] at h
  rw [h, comb8SignedSum_66_exact s hs]

private theorem int_diff_of_divmod (x y a r q1 q2 n : Int)
    (h1 : x = q1 * n + r) (h2 : a + y = q2 * n + r) :
    x - y = a + (q1 - q2) * n := by
  grind

/-- Theorem: End-to-end scalar correctness of the 8-tooth signed comb:
    recoding `a < N` to `s = ((a + COMB8_OFFSET) * COMB8_INV2) % N` and running the 66-step
    signed-comb Horner loop yields a value congruent to `a` modulo `N`. -/
theorem comb8_horner_recode_mod (a : Nat) (ha : a < N) :
    let s := ((a + COMB8_OFFSET) * COMB8_INV2) % N
    comb8Horner s 66 % (N : Int) = (a : Int) := by
  dsimp only
  have hs_lt_N : ((a + COMB8_OFFSET) * COMB8_INV2) % N < N := Nat.mod_lt _ N_pos
  have hs_lt : ((a + COMB8_OFFSET) * COMB8_INV2) % N < 2 ^ 521 := Nat.lt_trans hs_lt_N N_lt_2_521
  rw [comb8Horner_exact _ hs_lt]
  have hmod := comb8_scalar_recode_mod a ha
  dsimp only at hmod
  let s := ((a + COMB8_OFFSET) * COMB8_INV2) % N
  let off : Nat := 2 ^ 528 - 1
  have h1 : 2 * s = (2 * s / N) * N + (a + off) % N := by
    rw [← hmod, Nat.mul_comm _ N, Nat.div_add_mod]
  have h2 : a + off = ((a + off) / N) * N + (a + off) % N := by
    rw [Nat.mul_comm _ N, Nat.div_add_mod]
  have h1i : 2 * (s : Int) = ((2 * s / N : Nat) : Int) * (N : Int) + (((a + off) % N : Nat) : Int) := by
    have hcast := congrArg (fun n : Nat => (n : Int)) h1
    simp only [Int.natCast_add, Int.natCast_mul] at hcast
    exact hcast
  have h2i : (a : Int) + (off : Int) = (((a + off) / N : Nat) : Int) * (N : Int) + (((a + off) % N : Nat) : Int) := by
    have hcast := congrArg (fun n : Nat => (n : Int)) h2
    simp only [Int.natCast_add, Int.natCast_mul] at hcast
    exact hcast
  have hoff_cast : (off : Int) = (2 ^ 528 - 1 : Int) := by
    have hge : 1 ≤ 2 ^ 528 := Nat.one_le_two_pow
    change ((2 ^ 528 - 1 : Nat) : Int) = (2 ^ 528 : Int) - 1
    rw [Int.ofNat_sub hge, natCast_pow_two]
    rfl
  rw [hoff_cast] at h2i
  have hdiff := int_diff_of_divmod (2 * (s : Int)) (2 ^ 528 - 1 : Int) (a : Int)
    (((a + off) % N : Nat) : Int) ((2 * s / N : Nat) : Int) (((a + off) / N : Nat) : Int) (N : Int) h1i h2i
  change (2 * (s : Int) - (2 ^ 528 - 1 : Int)) % (N : Int) = (a : Int)
  rw [hdiff, Int.add_mul_emod_self_right]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg a) (Int.ofNat_lt.mpr ha)

/-- Signed table entry scalar weight for `idx ∈ 0..127`:
    `2^462 + sum_{j=0}^6 (if bit j of idx is 1 then +2^(66*j) else -2^(66*j))`. -/
def comb8EntryWeight (idx : Nat) : Int :=
  let sgn (j : Nat) : Int := if (idx / 2 ^ j) % 2 == 1 then 1 else -1
  (2 ^ 462 : Int)
  + sgn 0 * (2 ^ 0 : Int)
  + sgn 1 * (2 ^ 66 : Int)
  + sgn 2 * (2 ^ 132 : Int)
  + sgn 3 * (2 ^ 198 : Int)
  + sgn 4 * (2 ^ 264 : Int)
  + sgn 5 * (2 ^ 330 : Int)
  + sgn 6 * (2 ^ 396 : Int)

private theorem comb8_weight_pos (x0 x1 x2 x3 x4 x5 x6 w7 : Int) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + (2 * 1 - 1) * w7 =
    w7 + x0 + x1 + x2 + x3 + x4 + x5 + x6 := by
  omega

private theorem comb8_weight_neg (x0 x1 x2 x3 x4 x5 x6 w7 : Int) :
    x0 + x1 + x2 + x3 + x4 + x5 + x6 + (2 * 0 - 1) * w7 =
    -(w7 + (-x0) + (-x1) + (-x2) + (-x3) + (-x4) + (-x5) + (-x6)) := by
  omega

private theorem bits7_extract (b0 b1 b2 b3 b4 b5 b6 : Nat)
    (h0 : b0 < 2) (h1 : b1 < 2) (h2 : b2 < 2) (h3 : b3 < 2)
    (h4 : b4 < 2) (h5 : b5 < 2) (h6 : b6 < 2) :
    let raw := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6
    raw < 128 ∧
    ((raw / 2 ^ 0) % 2 = b0 ∧ (raw / 2 ^ 1) % 2 = b1 ∧ (raw / 2 ^ 2) % 2 = b2 ∧
     (raw / 2 ^ 3) % 2 = b3 ∧ (raw / 2 ^ 4) % 2 = b4 ∧ (raw / 2 ^ 5) % 2 = b5 ∧
     (raw / 2 ^ 6) % 2 = b6) ∧
    (((127 - raw) / 2 ^ 0) % 2 = 1 - b0 ∧ ((127 - raw) / 2 ^ 1) % 2 = 1 - b1 ∧
     ((127 - raw) / 2 ^ 2) % 2 = 1 - b2 ∧ ((127 - raw) / 2 ^ 3) % 2 = 1 - b3 ∧
     ((127 - raw) / 2 ^ 4) % 2 = 1 - b4 ∧ ((127 - raw) / 2 ^ 5) % 2 = 1 - b5 ∧
     ((127 - raw) / 2 ^ 6) % 2 = 1 - b6) := by
  dsimp only
  refine ⟨by omega, ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
                    ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

/-- Theorem: Constant-time sign folding maps every 8-bit column to `± comb8EntryWeight idx`
    with a 7-bit table index `idx < 128` (`idx = rawIdx` if `b_7 = 1`, else `127 - rawIdx`). -/
theorem comb8ColWeight_eq_signed_entry (s k : Nat) :
    let b0 := (s / 2 ^ (66 * 0 + k)) % 2
    let b1 := (s / 2 ^ (66 * 1 + k)) % 2
    let b2 := (s / 2 ^ (66 * 2 + k)) % 2
    let b3 := (s / 2 ^ (66 * 3 + k)) % 2
    let b4 := (s / 2 ^ (66 * 4 + k)) % 2
    let b5 := (s / 2 ^ (66 * 5 + k)) % 2
    let b6 := (s / 2 ^ (66 * 6 + k)) % 2
    let b7 := (s / 2 ^ (66 * 7 + k)) % 2
    let rawIdx := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6
    let idx := if b7 = 1 then rawIdx else 127 - rawIdx
    idx < 128 ∧
    comb8ColWeight s k = if b7 = 1 then comb8EntryWeight idx else -(comb8EntryWeight idx) := by
  dsimp only
  unfold comb8ColWeight comb8EntryWeight
  dsimp only
  have hb0 : (s / 2 ^ (66 * 0 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb1 : (s / 2 ^ (66 * 1 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb2 : (s / 2 ^ (66 * 2 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb3 : (s / 2 ^ (66 * 3 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb4 : (s / 2 ^ (66 * 4 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb5 : (s / 2 ^ (66 * 5 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb6 : (s / 2 ^ (66 * 6 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hb7 : (s / 2 ^ (66 * 7 + k)) % 2 < 2 := Nat.mod_lt _ (by omega)
  generalize (s / 2 ^ (66 * 0 + k)) % 2 = b0 at hb0 ⊢
  generalize (s / 2 ^ (66 * 1 + k)) % 2 = b1 at hb1 ⊢
  generalize (s / 2 ^ (66 * 2 + k)) % 2 = b2 at hb2 ⊢
  generalize (s / 2 ^ (66 * 3 + k)) % 2 = b3 at hb3 ⊢
  generalize (s / 2 ^ (66 * 4 + k)) % 2 = b4 at hb4 ⊢
  generalize (s / 2 ^ (66 * 5 + k)) % 2 = b5 at hb5 ⊢
  generalize (s / 2 ^ (66 * 6 + k)) % 2 = b6 at hb6 ⊢
  generalize (s / 2 ^ (66 * 7 + k)) % 2 = b7 at hb7 ⊢
  have ⟨hraw, ⟨g0, g1, g2, g3, g4, g5, g6⟩, ⟨f0, f1, f2, f3, f4, f5, f6⟩⟩ :=
    bits7_extract b0 b1 b2 b3 b4 b5 b6 hb0 hb1 hb2 hb3 hb4 hb5 hb6
  refine ⟨by split <;> omega, ?_⟩
  have hb7_cases : b7 = 0 ∨ b7 = 1 := by omega
  rcases hb7_cases with h7 | h7
  · simp only [h7, Nat.zero_ne_one, ↓reduceIte]
    rw [f0, f1, f2, f3, f4, f5, f6]
    have hc : ∀ b : Nat, b < 2 →
        (if ((1 - b == 1) = true) then (1 : Int) else -1) = -(2 * (b : Int) - 1) := by
      intro b hb
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> decide
    simp only [hc b0 hb0, hc b1 hb1, hc b2 hb2, hc b3 hb3, hc b4 hb4, hc b5 hb5, hc b6 hb6,
      Int.neg_mul]
    exact comb8_weight_neg _ _ _ _ _ _ _ _
  · simp only [h7, ↓reduceIte]
    rw [g0, g1, g2, g3, g4, g5, g6]
    have hc : ∀ b : Nat, b < 2 →
        (if ((b == 1) = true) then (1 : Int) else -1) = 2 * (b : Int) - 1 := by
      intro b hb
      have : b = 0 ∨ b = 1 := by omega
      rcases this with rfl | rfl <;> decide
    simp only [hc b0 hb0, hc b1 hb1, hc b2 hb2, hc b3 hb3, hc b4 hb4, hc b5 hb5, hc b6 hb6]
    exact comb8_weight_pos _ _ _ _ _ _ _ _

/-! ### Part 2: Kernel verification of the 7 basis tooth points `T_1..T_7` (`T_j = 2^(66*j) * G`) -/

private def P_HEX : Nat :=
  0x01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem P_eq_hex : P = P_HEX := by decide

private def bFp : Fp := toFp CURVE_B

/-- Affine coordinates of the 8 comb basis points `T_j = 2^(66*j) * G` for `j = 0..7`. -/
def comb8BasisAff : Nat → Nat × Nat
  | 0 => (GX, GY)
  | 1 => (t1X, t1Y)
  | 2 => (t2X, t2Y)
  | 3 => (t3X, t3Y)
  | 4 => (t4X, t4Y)
  | 5 => (t5X, t5Y)
  | 6 => (t6X, t6Y)
  | _ => (t7X, t7Y)

/-- Projective representation `⟨x, y, 1⟩` of basis tooth point `T_j`. -/
def comb8BasisPt (j : Nat) : ProjPoint :=
  let (x, y) := comb8BasisAff j
  ⟨x, y, 1⟩

/-- Affine coordinates of `2 * T_j` for `j = 0..6` (note `2 * T_0 = 2 * G`). -/
def comb8TwoT : Nat → Nat × Nat
  | 0 => (twoT0X, twoT0Y)
  | 1 => (twoT1X, twoT1Y)
  | 2 => (twoT2X, twoT2Y)
  | 3 => (twoT3X, twoT3Y)
  | 4 => (twoT4X, twoT4Y)
  | 5 => (twoT5X, twoT5Y)
  | _ => (twoT6X, twoT6Y)

/-- Affine coordinates of `2 * G`. -/
def twoGX : Nat := twoT0X
def twoGY : Nat := twoT0Y

/-- Single-step tangent-slope doubling witness check (modulo `P_HEX` literal). -/
private def checkDblStep8 (x y lam x3 y3 : Nat) : Bool :=
  (y % P_HEX != 0) &&
  decide (x3 < P_HEX) &&
  decide (y3 < P_HEX) &&
  ((2 * y * lam + 3) % P_HEX == (3 * x * x) % P_HEX) &&
  ((x3 + 2 * x) % P_HEX == (lam * lam) % P_HEX) &&
  ((y3 + y + lam * x3) % P_HEX == (lam * x) % P_HEX)

/-- Verify a chain of doubling witnesses starting at `(x, y)` and ending at `(endX, endY)`. -/
private def checkDblChain8 (x y endX endY : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => (x == endX) && (y == endY)
  | (lam, x3, y3) :: rest =>
    checkDblStep8 x y lam x3 y3 && checkDblChain8 x3 y3 endX endY rest

private theorem toFp_of_mod_eq {a b : Nat} (h : a % P = b % P) : toFp a = toFp b :=
  Fin.ext h

private theorem toFp_add (a b : Nat) : toFp (a + b) = toFp a + toFp b := by
  apply Fin.ext; rw [toFp_val, Fin.val_add, toFp_val, toFp_val, Nat.add_mod]

private theorem toFp_mul (a b : Nat) : toFp (a * b) = toFp a * toFp b := by
  apply Fin.ext; rw [toFp_val, Fin.val_mul, toFp_val, toFp_val, Nat.mul_mod]

private theorem toFp_ne_zero_of_mod_ne_zero {a : Nat} (h : a % P ≠ 0) : toFp a ≠ 0 := by
  intro he; exact h (congrArg Fin.val he)

private theorem toFp_inj_lt {a b : Nat} (ha : a < P) (hb : b < P) (h : toFp a = toFp b) : a = b := by
  have hv := congrArg Fin.val h
  rw [toFp_val, toFp_val, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private theorem onCurve_of_onCurveR {x y : Nat} (hx : x < P) (hy : y < P)
    (hc : toFp y * toFp y = toFp x * toFp x * toFp x - 3 * toFp x + bFp) :
    onCurve x y = true := by
  unfold onCurve
  have h1 : toFp (fMul y y) = toFp (fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B) := by
    simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_ofNat_3]
    exact hc
  have heq : fMul y y = fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B :=
    toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) h1
  simp only [hx, hy, decide_true, Bool.true_and, beq_iff_eq]
  exact heq

private theorem toFp_rcbDbl_local (a : ProjPoint) :
    (toFp (rcbDbl a).x, toFp (rcbDbl a).y, toFp (rcbDbl a).z) =
    rcbDblR bFp (toFp a.x) (toFp a.y) (toFp a.z) := by
  unfold rcbDbl rcbDblR bFp
  dsimp only
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

private theorem cr_rcbDblR_of_witness_local {R : Type} [Lean.Grind.CommRing R]
    (b x y lam inv2y x3 y3 : R)
    (hc : y * y = x * x * x - 3 * x + b)
    (hi : 2 * y * inv2y = 1)
    (h1 : 2 * y * lam + 3 = 3 * x * x)
    (h2 : x3 + 2 * x = lam * lam)
    (h3 : y3 + y + lam * x3 = lam * x) :
    (rcbDblR b x y 1).2.2 * (inv2y * inv2y * inv2y) = 1 ∧
    (rcbDblR b x y 1).1 = x3 * (rcbDblR b x y 1).2.2 ∧
    (rcbDblR b x y 1).2.1 = y3 * (rcbDblR b x y 1).2.2 ∧
    y3 * y3 = x3 * x3 * x3 - 3 * x3 + b := by
  have hlam : lam = (3 * x * x - 3) * inv2y := by grind
  have hx3 : x3 = lam * lam - 2 * x := by grind
  have hy3 : y3 = lam * (x - x3) - y := by grind
  subst hy3; subst hx3; subst hlam
  have h := rcbDblR_affine_matches b x y inv2y hc hi
  dsimp only at h
  rcases h with ⟨_, hinv, hX, hY, hcc⟩
  exact ⟨hinv, hX, hY, hcc⟩

private theorem cr_zero_mul_l {R : Type} [Lean.Grind.CommRing R] (a : R) : 0 * a = 0 := by grind
private theorem cr_mul_one_l {R : Type} [Lean.Grind.CommRing R] (a : R) : a * 1 = a := by grind
private theorem cr_onCurveR_of_aff_l {R : Type} [Lean.Grind.CommRing R] (b x y : R)
    (h : y * y = x * x * x - 3 * x + b) : onCurveR b x y 1 := by
  unfold onCurveR; grind

private theorem checkDblStep8_sound (x y lam x3 y3 : Nat)
    (hc : onCurve x y = true) (hstep : checkDblStep8 x y lam x3 y3 = true) :
    projEq (rcbDbl ⟨x, y, 1⟩) ⟨x3, y3, 1⟩ = true ∧ onCurve x3 y3 = true := by
  unfold checkDblStep8 at hstep
  rw [← P_eq_hex] at hstep
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, beq_iff_eq] at hstep
  rcases hstep with ⟨⟨⟨⟨⟨hy_nz, hx3lt⟩, hy3lt⟩, h1⟩, h2⟩, h3⟩
  have hca := onCurve_implies_onCurveR x y hc
  have hyFp : toFp y ≠ 0 := toFp_ne_zero_of_mod_ne_zero hy_nz
  have h2y_nz : (2 : Fp) * toFp y ≠ 0 := by
    intro h0
    rcases Fp_mul_eq_zero 2 (toFp y) h0 with h2' | hy'
    · have hv : (2 : Nat) % P = 0 := congrArg Fin.val h2'; unfold P at hv; omega
    · exact hyFp hy'
  let inv2y := toFp (feInvNat ((2 : Fp) * toFp y).val)
  have hi : 2 * toFp y * inv2y = 1 := Fp_mul_inv (2 * toFp y) h2y_nz
  have hf1 : 2 * toFp y * toFp lam + 3 = 3 * toFp x * toFp x := by
    have h := toFp_of_mod_eq h1
    simp only [toFp_add, toFp_mul, toFp_ofNat_2, toFp_ofNat_3] at h
    exact h
  have hf2 : toFp x3 + 2 * toFp x = toFp lam * toFp lam := by
    have h := toFp_of_mod_eq h2
    simp only [toFp_add, toFp_mul, toFp_ofNat_2] at h
    exact h
  have hf3 : toFp y3 + toFp y + toFp lam * toFp x3 = toFp lam * toFp x := by
    have h := toFp_of_mod_eq h3
    simp only [toFp_add, toFp_mul] at h
    exact h
  have ⟨hZ3_inv, hX3_eq, hY3_eq, hc3⟩ :=
    cr_rcbDblR_of_witness_local bFp (toFp x) (toFp y) (toFp lam) inv2y (toFp x3) (toFp y3) hca hi hf1 hf2 hf3
  have hfp := toFp_rcbDbl_local ⟨x, y, 1⟩
  dsimp only at hfp; rw [toFp_one] at hfp
  have hdx := congrArg Prod.fst hfp
  have hdy := congrArg (fun t => t.2.1) hfp
  have hdz := congrArg (fun t => t.2.2) hfp
  dsimp only at hdx hdy hdz
  have hZ3_nz : toFp (rcbDbl ⟨x, y, 1⟩).z ≠ 0 := by
    intro hz0
    rw [hdz] at hz0
    rw [hz0, cr_zero_mul_l] at hZ3_inv
    have hv : (0 : Nat) = 1 % P := congrArg Fin.val hZ3_inv
    unfold P at hv; omega
  have h1_nz : (1 : Fp) ≠ 0 := by
    intro h0; have hv : (1 : Nat) % P = 0 := congrArg Fin.val h0; unfold P at hv; omega
  refine ⟨?_, onCurve_of_onCurveR hx3lt hy3lt hc3⟩
  rw [projEq_iff_Fp]
  right
  dsimp only
  rw [hdz] at hZ3_nz
  rw [toFp_one, hdx, hdy, hdz, hX3_eq, hY3_eq]
  exact ⟨hZ3_nz, h1_nz, cr_mul_one_l _, cr_mul_one_l _⟩

private theorem projOnCurve_of_aff_local {x y : Nat} (hc : onCurve x y = true) :
    projOnCurve ⟨x, y, 1⟩ = true := by
  rw [projOnCurve_iff_onCurveR]
  dsimp only; rw [toFp_one]
  exact cr_onCurveR_of_aff_l bFp (toFp x) (toFp y) (onCurve_implies_onCurveR x y hc)

private theorem projEq_refl_aff_local (x y : Nat) : projEq ⟨x, y, 1⟩ ⟨x, y, 1⟩ = true := by
  rw [projEq_iff_Fp]
  right
  dsimp only; rw [toFp_one]
  have h1_nz : (1 : Fp) ≠ 0 := by
    intro h0; have hv : (1 : Nat) % P = 0 := congrArg Fin.val h0; unfold P at hv; omega
  exact ⟨h1_nz, h1_nz, rfl, rfl⟩

private theorem iterProj_succ_local (f : ProjPoint → ProjPoint) (k : Nat) (p : ProjPoint) :
    iterProj f (k + 1) p = iterProj f k (f p) := rfl

private theorem projPow2Dbl_succ_local (k : Nat) (p : ProjPoint) :
    projPow2Dbl (k + 1) p = projPow2Dbl k (rcbDbl p) :=
  iterProj_succ_local rcbDbl k p

private theorem iterProj_add_local (f : ProjPoint → ProjPoint) :
    ∀ (m n : Nat) (p : ProjPoint), iterProj f (m + n) p = iterProj f n (iterProj f m p)
  | 0, n, p => by rw [Nat.zero_add]; rfl
  | m + 1, n, p => by rw [Nat.succ_add]; exact iterProj_add_local f m n (f p)

private theorem projPow2Dbl_add_local (m n : Nat) (p : ProjPoint) :
    projPow2Dbl (m + n) p = projPow2Dbl n (projPow2Dbl m p) :=
  iterProj_add_local rcbDbl m n p

private theorem checkDblChain8_sound (xs : List (Nat × Nat × Nat)) :
    ∀ x y endX endY : Nat,
    onCurve x y = true →
    checkDblChain8 x y endX endY xs = true →
    projEq (projPow2Dbl xs.length ⟨x, y, 1⟩) ⟨endX, endY, 1⟩ = true ∧ onCurve endX endY = true := by
  induction xs with
  | nil =>
    intro x y endX endY hc hch
    unfold checkDblChain8 at hch
    simp only [Bool.and_eq_true, beq_iff_eq] at hch
    rcases hch with ⟨rfl, rfl⟩
    exact ⟨projEq_refl_aff_local x y, hc⟩
  | cons hd rest ih =>
    rcases hd with ⟨lam, x3, y3⟩
    intro x y endX endY hc hch
    unfold checkDblChain8 at hch
    simp only [Bool.and_eq_true] at hch
    rcases hch with ⟨hstep, hrest⟩
    have ⟨h1eq, hc3⟩ := checkDblStep8_sound x y lam x3 y3 hc hstep
    have ⟨hrestEq, hcEnd⟩ := ih x3 y3 endX endY hc3 hrest
    refine ⟨?_, hcEnd⟩
    simp only [List.length_cons]
    rw [projPow2Dbl_succ_local]
    have hpropag := projPow2Dbl_respects_projEq rest.length (rcbDbl ⟨x, y, 1⟩) ⟨x3, y3, 1⟩
      (rcbDbl_onCurve ⟨x, y, 1⟩ (projOnCurve_of_aff_local hc)) (projOnCurve_of_aff_local hc3) h1eq
    exact projEq_trans _ _ _ hpropag hrestEq

private theorem comb8_chain1_ok : checkDblChain8 GX  GY  t1X t1Y comb8Chain1 = true := rfl
private theorem comb8_chain2_ok : checkDblChain8 t1X t1Y t2X t2Y comb8Chain2 = true := rfl
private theorem comb8_chain3_ok : checkDblChain8 t2X t2Y t3X t3Y comb8Chain3 = true := rfl
private theorem comb8_chain4_ok : checkDblChain8 t3X t3Y t4X t4Y comb8Chain4 = true := rfl
private theorem comb8_chain5_ok : checkDblChain8 t4X t4Y t5X t5Y comb8Chain5 = true := rfl
private theorem comb8_chain6_ok : checkDblChain8 t5X t5Y t6X t6Y comb8Chain6 = true := rfl
private theorem comb8_chain7_ok : checkDblChain8 t6X t6Y t7X t7Y comb8Chain7 = true := rfl

private theorem comb8_chain1_len : comb8Chain1.length = 66 := rfl
private theorem comb8_chain2_len : comb8Chain2.length = 66 := rfl
private theorem comb8_chain3_len : comb8Chain3.length = 66 := rfl
private theorem comb8_chain4_len : comb8Chain4.length = 66 := rfl
private theorem comb8_chain5_len : comb8Chain5.length = 66 := rfl
private theorem comb8_chain6_len : comb8Chain6.length = 66 := rfl
private theorem comb8_chain7_len : comb8Chain7.length = 66 := rfl

private theorem comb8_chain_step (m : Nat) (x y nx ny : Nat) (ch : List (Nat × Nat × Nat))
    (hprev : projEq (projPow2Dbl m ⟨GX, GY, 1⟩) ⟨x, y, 1⟩ = true)
    (hcPrev : onCurve x y = true)
    (hok : checkDblChain8 x y nx ny ch = true)
    (hlen : ch.length = 66) :
    projEq (projPow2Dbl (m + 66) ⟨GX, GY, 1⟩) ⟨nx, ny, 1⟩ = true ∧ onCurve nx ny = true := by
  have ⟨hstep, hcNext⟩ := checkDblChain8_sound ch x y nx ny hcPrev hok
  rw [hlen] at hstep
  rw [projPow2Dbl_add_local]
  have hprop := projPow2Dbl_respects_projEq 66 (projPow2Dbl m ⟨GX, GY, 1⟩) ⟨x, y, 1⟩
    (projPow2Dbl_onCurve m ⟨GX, GY, 1⟩ (projOnCurve_of_aff_local g_on_curve))
    (projOnCurve_of_aff_local hcPrev) hprev
  exact ⟨projEq_trans _ _ _ hprop hstep, hcNext⟩

private theorem comb8_basis_all_aux :
    (projEq (projPow2Dbl 66  ⟨GX, GY, 1⟩) ⟨t1X, t1Y, 1⟩ = true ∧ onCurve t1X t1Y = true) ∧
    (projEq (projPow2Dbl 132 ⟨GX, GY, 1⟩) ⟨t2X, t2Y, 1⟩ = true ∧ onCurve t2X t2Y = true) ∧
    (projEq (projPow2Dbl 198 ⟨GX, GY, 1⟩) ⟨t3X, t3Y, 1⟩ = true ∧ onCurve t3X t3Y = true) ∧
    (projEq (projPow2Dbl 264 ⟨GX, GY, 1⟩) ⟨t4X, t4Y, 1⟩ = true ∧ onCurve t4X t4Y = true) ∧
    (projEq (projPow2Dbl 330 ⟨GX, GY, 1⟩) ⟨t5X, t5Y, 1⟩ = true ∧ onCurve t5X t5Y = true) ∧
    (projEq (projPow2Dbl 396 ⟨GX, GY, 1⟩) ⟨t6X, t6Y, 1⟩ = true ∧ onCurve t6X t6Y = true) ∧
    (projEq (projPow2Dbl 462 ⟨GX, GY, 1⟩) ⟨t7X, t7Y, 1⟩ = true ∧ onCurve t7X t7Y = true) := by
  have h1 : projEq (projPow2Dbl 66 ⟨GX, GY, 1⟩) ⟨t1X, t1Y, 1⟩ = true ∧ onCurve t1X t1Y = true := by
    have ⟨h, hc⟩ := checkDblChain8_sound comb8Chain1 GX GY t1X t1Y g_on_curve comb8_chain1_ok
    rw [comb8_chain1_len] at h
    exact ⟨h, hc⟩
  have h2 := comb8_chain_step 66  t1X t1Y t2X t2Y comb8Chain2 h1.1 h1.2 comb8_chain2_ok comb8_chain2_len
  have h3 := comb8_chain_step 132 t2X t2Y t3X t3Y comb8Chain3 h2.1 h2.2 comb8_chain3_ok comb8_chain3_len
  have h4 := comb8_chain_step 198 t3X t3Y t4X t4Y comb8Chain4 h3.1 h3.2 comb8_chain4_ok comb8_chain4_len
  have h5 := comb8_chain_step 264 t4X t4Y t5X t5Y comb8Chain5 h4.1 h4.2 comb8_chain5_ok comb8_chain5_len
  have h6 := comb8_chain_step 330 t5X t5Y t6X t6Y comb8Chain6 h5.1 h5.2 comb8_chain6_ok comb8_chain6_len
  have h7 := comb8_chain_step 396 t6X t6Y t7X t7Y comb8Chain7 h6.1 h6.2 comb8_chain7_ok comb8_chain7_len
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

theorem comb8_basis_1_exact : projEq (projPow2Dbl (66 * 1) ⟨GX, GY, 1⟩) (comb8BasisPt 1) = true := comb8_basis_all_aux.1.1
theorem comb8_basis_2_exact : projEq (projPow2Dbl (66 * 2) ⟨GX, GY, 1⟩) (comb8BasisPt 2) = true := comb8_basis_all_aux.2.1.1
theorem comb8_basis_3_exact : projEq (projPow2Dbl (66 * 3) ⟨GX, GY, 1⟩) (comb8BasisPt 3) = true := comb8_basis_all_aux.2.2.1.1
theorem comb8_basis_4_exact : projEq (projPow2Dbl (66 * 4) ⟨GX, GY, 1⟩) (comb8BasisPt 4) = true := comb8_basis_all_aux.2.2.2.1.1
theorem comb8_basis_5_exact : projEq (projPow2Dbl (66 * 5) ⟨GX, GY, 1⟩) (comb8BasisPt 5) = true := comb8_basis_all_aux.2.2.2.2.1.1
theorem comb8_basis_6_exact : projEq (projPow2Dbl (66 * 6) ⟨GX, GY, 1⟩) (comb8BasisPt 6) = true := comb8_basis_all_aux.2.2.2.2.2.1.1
theorem comb8_basis_7_exact : projEq (projPow2Dbl (66 * 7) ⟨GX, GY, 1⟩) (comb8BasisPt 7) = true := comb8_basis_all_aux.2.2.2.2.2.2.1

/-- Theorem: All 8 comb basis points `T_j` (`j = 0..7`) equal `2^(66*j) * G` in projective coordinates. -/
theorem comb8_basis_exact (j : Nat) (hj : j ≤ 7) :
    projEq (projPow2Dbl (66 * j) ⟨GX, GY, 1⟩) (comb8BasisPt j) = true := by
  match j with
  | 0 => exact projEq_refl_aff_local GX GY
  | 1 => exact comb8_basis_1_exact
  | 2 => exact comb8_basis_2_exact
  | 3 => exact comb8_basis_3_exact
  | 4 => exact comb8_basis_4_exact
  | 5 => exact comb8_basis_5_exact
  | 6 => exact comb8_basis_6_exact
  | 7 => exact comb8_basis_7_exact
  | _ + 8 => omega

theorem comb8_basis_onCurve (j : Nat) (hj : j ≤ 7) :
    onCurve (comb8BasisAff j).1 (comb8BasisAff j).2 = true := by
  match j with
  | 0 => exact g_on_curve
  | 1 => exact comb8_basis_all_aux.1.2
  | 2 => exact comb8_basis_all_aux.2.1.2
  | 3 => exact comb8_basis_all_aux.2.2.1.2
  | 4 => exact comb8_basis_all_aux.2.2.2.1.2
  | 5 => exact comb8_basis_all_aux.2.2.2.2.1.2
  | 6 => exact comb8_basis_all_aux.2.2.2.2.2.1.2
  | 7 => exact comb8_basis_all_aux.2.2.2.2.2.2.2
  | _ + 8 => omega

/-! ### Part 3: Kernel-fast parameterized arithmetic (proved equal to `Group` definitions) -/

private def fAddP (p a b : Nat) : Nat := (a + b) % p
private def fSubP (p a b : Nat) : Nat := (a % p + p - b % p) % p
private def fMulP (p a b : Nat) : Nat := (a * b) % p
private def fNegP (p a : Nat) : Nat := (p - a % p) % p

private def onCurveP (p x y : Nat) : Bool :=
  decide (x < p) && decide (y < p) &&
  fMulP p y y == fAddP p (fSubP p (fMulP p (fMulP p x x) x) (fMulP p 3 x)) CURVE_B

private def projEqP (p : Nat) (a b : ProjPoint) : Bool :=
  (a.z % p == 0 && b.z % p == 0) ||
  (a.z % p != 0 && b.z % p != 0 &&
   fMulP p a.x b.z == fMulP p b.x a.z &&
   fMulP p a.y b.z == fMulP p b.y a.z)

private def rcbDblP (p : Nat) (a : ProjPoint) : ProjPoint :=
  let X := a.x % p; let Y := a.y % p; let Z := a.z % p
  let t0 := fMulP p X X
  let t1 := fMulP p Y Y
  let t2 := fMulP p Z Z
  let t3 := fMulP p X Y
  let t3 := fAddP p t3 t3
  let Z3 := fMulP p X Z
  let Z3 := fAddP p Z3 Z3
  let Y3 := fMulP p CURVE_B t2
  let Y3 := fSubP p Y3 Z3
  let X3 := fAddP p Y3 Y3
  let Y3 := fAddP p Y3 X3
  let X3 := fSubP p t1 Y3
  let Y3 := fAddP p Y3 t1
  let Y3 := fMulP p X3 Y3
  let X3 := fMulP p X3 t3
  let t3 := fAddP p t2 t2
  let t2 := fAddP p t2 t3
  let Z3 := fMulP p CURVE_B Z3
  let Z3 := fSubP p Z3 t2
  let Z3 := fSubP p Z3 t0
  let t3 := fAddP p Z3 Z3
  let Z3 := fAddP p Z3 t3
  let t3 := fAddP p t0 t0
  let t0 := fAddP p t0 t3
  let t0 := fSubP p t0 t2
  let t0 := fMulP p t0 Z3
  let Y3 := fAddP p Y3 t0
  let t0 := fMulP p Y Z
  let t0 := fAddP p t0 t0
  let Z3 := fMulP p t0 Z3
  let X3 := fSubP p X3 Z3
  let Z3 := fMulP p t0 t1
  let Z3 := fAddP p Z3 Z3
  let Z3 := fAddP p Z3 Z3
  ⟨X3, Y3, Z3⟩

private def rcbAddMixedP (p : Nat) (a : ProjPoint) (x2 y2 : Nat) : ProjPoint :=
  let X1 := a.x % p; let Y1 := a.y % p; let Z1 := a.z % p
  let X2 := x2 % p;  let Y2 := y2 % p
  let t0 := fMulP p X1 X2
  let t1 := fMulP p Y1 Y2
  let t3 := fAddP p X2 Y2
  let t4 := fAddP p X1 Y1
  let t3 := fMulP p t3 t4
  let t4 := fAddP p t0 t1
  let t3 := fSubP p t3 t4
  let t4 := fMulP p Y2 Z1
  let t4 := fAddP p t4 Y1
  let Y3 := fMulP p X2 Z1
  let Y3 := fAddP p Y3 X1
  let Z3 := fMulP p CURVE_B Z1
  let X3 := fSubP p Y3 Z3
  let Z3 := fAddP p X3 X3
  let X3 := fAddP p X3 Z3
  let Z3 := fSubP p t1 X3
  let X3 := fAddP p t1 X3
  let Y3 := fMulP p CURVE_B Y3
  let t1 := fAddP p Z1 Z1
  let t2 := fAddP p t1 Z1
  let Y3 := fSubP p Y3 t2
  let Y3 := fSubP p Y3 t0
  let t1 := fAddP p Y3 Y3
  let Y3 := fAddP p Y3 t1
  let t1 := fAddP p t0 t0
  let t0 := fAddP p t0 t1
  let t0 := fSubP p t0 t2
  let t1 := fMulP p t4 Y3
  let t2 := fMulP p t0 Y3
  let Y3 := fMulP p X3 Z3
  let Y3 := fAddP p Y3 t2
  let X3 := fMulP p t3 X3
  let X3 := fSubP p X3 t1
  let Z3 := fMulP p t4 Z3
  let t1 := fMulP p t3 t0
  let Z3 := fAddP p Z3 t1
  ⟨X3, Y3, Z3⟩

private theorem onCurveP_eq (x y : Nat) : onCurveP P_HEX x y = onCurve x y := by
  rw [← P_eq_hex]; rfl

private theorem projEqP_eq (a b : ProjPoint) : projEqP P_HEX a b = projEq a b := by
  rw [← P_eq_hex]; rfl

private theorem rcbDblP_eq (a : ProjPoint) : rcbDblP P_HEX a = rcbDbl a := by
  rw [← P_eq_hex]; rfl

private theorem rcbAddMixedP_eq (a : ProjPoint) (x2 y2 : Nat) :
    rcbAddMixedP P_HEX a x2 y2 = rcbAddMixed a x2 y2 := by
  rw [← P_eq_hex]; rfl

private theorem fNegP_eq (a : Nat) : fNegP P_HEX a = fNeg a := by
  rw [← P_eq_hex]; rfl

private def B58_HEX : Nat := 0x0400000000000000
private def B57_HEX : Nat := 0x0200000000000000
private theorem B58_eq_hex : B58 = B58_HEX := by decide
private theorem B57_eq_hex : B57 = B57_HEX := by decide

private def feToNatFast (a : Fe) : Nat :=
  a.n0
  + a.n1 * 0x400000000000000
  + a.n2 * 0x100000000000000000000000000000
  + a.n3 * 0x40000000000000000000000000000000000000000000
  + a.n4 * 0x10000000000000000000000000000000000000000000000000000000000
  + a.n5 * 0x4000000000000000000000000000000000000000000000000000000000000000000000000
  + a.n6 * 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  + a.n7 * 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  + a.n8 * 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

private theorem feToNatFast_eq (a : Fe) : feToNatFast a = a.toNat := by
  unfold feToNatFast Fe.toNat
  have h1 : (0x400000000000000 : Nat) = 2 ^ 58 := by decide
  have h2 : (0x100000000000000000000000000000 : Nat) = 2 ^ 116 := by decide
  have h3 : (0x40000000000000000000000000000000000000000000 : Nat) = 2 ^ 174 := by decide
  have h4 : (0x10000000000000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 232 := by decide
  have h5 : (0x4000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 290 := by decide
  have h6 : (0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 348 := by decide
  have h7 : (0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 406 := by decide
  have h8 : (0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 : Nat) = 2 ^ 464 := by decide
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

private def feIsCanonicalFast (a : Fe) : Bool :=
  decide (a.n0 < B58_HEX) && decide (a.n1 < B58_HEX) && decide (a.n2 < B58_HEX) &&
  decide (a.n3 < B58_HEX) && decide (a.n4 < B58_HEX) && decide (a.n5 < B58_HEX) &&
  decide (a.n6 < B58_HEX) && decide (a.n7 < B58_HEX) && decide (a.n8 < B57_HEX) &&
  decide (feToNatFast a < P_HEX)

private theorem feIsCanonicalFast_sound (a : Fe) (h : feIsCanonicalFast a = true) :
    a.Canonical := by
  unfold feIsCanonicalFast at h
  rw [← B58_eq_hex, ← B57_eq_hex, ← P_eq_hex, feToNatFast_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, hp⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hp⟩

/-! ### Part 4: 128 kernel-verified 8-tooth signed comb table entries (`idx = 0..127`) -/

/-- All 128 precomputed 8-tooth signed comb points:
    `comb8[idx] = T_7 + sum_{j=0}^6 (if bit j of idx is 1 then +T_j else -T_j)`. -/
def comb8TableFe : List (Fe × Fe) := [
  (Fe.mk 0x1eac0a8ac25e2b6 0x365098dc5428383 0x0380390144843d1 0x3c6228f1e94af86 0x02d8cca36210ca6 0x2b16488a914e099 0x08bd156e117ffc4 0x0e7d6cefdda1f7b 0x065432695a5e186,
   Fe.mk 0x1329e8680a21767 0x32447cdb6ffa49c 0x18951fc6e0ac6f8 0x0f8985df3f9e8b4 0x189c7deaa5d3876 0x02a85ddf5fe1dc5 0x27dfe5f69cd9a7e 0x35d98af408d610b 0x0e54df852b9eacc),
  (Fe.mk 0x0d257d920a4e4ce 0x138c4b8211e2291 0x108883cdf239278 0x0a1d9e477d7f359 0x3e9251c4158a5d7 0x0d2c65c77bd2152 0x366cd0ef56c6c37 0x2082670032f05b3 0x1ecb832d8b94d32,
   Fe.mk 0x18478f0694cb8e4 0x107eb9c73a4a7c6 0x1983ef81410d3ad 0x00aa418295aa730 0x31caf0642d00ef7 0x129c50786e85dd0 0x0e9b8b5b74a7247 0x372e4bc55cac641 0x15b9e66209d1a9a),
  (Fe.mk 0x24dfa18d34e182c 0x3817e52f99b1fb5 0x357a86dbf895961 0x207ee14fee2ec53 0x290e76f86d7c8f7 0x38656333377498e 0x0cee1f5fdb1395b 0x3bd58a02c22ae02 0x1b73a6c87dd37b4,
   Fe.mk 0x1bf0f847a846522 0x2f1302b471de09b 0x23f1e20f10553cf 0x1a73a6240a66c26 0x074af541f9e1ce6 0x0197e576d0d0bba 0x0adcca921508001 0x0e89acc71f9aa9c 0x04af5ad843bcc95),
  (Fe.mk 0x0f9f72adc619975 0x37a3ad7db0ae343 0x3ad0c6653601743 0x03dd2c009417afa 0x233e1ef11c19664 0x2b1b8a627402c4d 0x0a6238fb40fcfe0 0x3daecca11e3b671 0x1b3dc90abf90dbd,
   Fe.mk 0x02577388cc135e7 0x224c89ef08f3d0f 0x1d8b7f656cec3be 0x206a6281cce81b4 0x297e9ea7cc6f595 0x3efd58b8259788c 0x16810a92097fa98 0x086bdbbdb9a000d 0x05eef3f9c35208b),
  (Fe.mk 0x372a5e2fca38e24 0x0e3dca2b741ea21 0x3addaba5792770d 0x20d3a38be9aea24 0x00f131bbf97d47c 0x19018e2967ce957 0x32b4f9ab3321e21 0x3edf736bb6794f5 0x148d9d7a3d1f321,
   Fe.mk 0x374d361e2aa5156 0x3dcca928cf737ff 0x0325cebc45014ef 0x1a62ce18aeda434 0x0170ac79450f838 0x1cd0310928eb83c 0x1b4c4a6a3d28aab 0x1bb06820b9ab704 0x124e892349baa8e),
  (Fe.mk 0x3f3f0d68ceb4747 0x3f8155419344cf5 0x29fd00894d8fa84 0x2c8059ca64881a1 0x2a80049c9ee5b7f 0x3d331d6eaa1b36a 0x2520461ca02e7b0 0x0e1a5b80cf47bd6 0x18f1016802af3d4,
   Fe.mk 0x17eb0ccdef7ab1c 0x246d08624dac3a3 0x211c7b4d5d740b1 0x3922215d6120adc 0x3b56a3c03b8fc78 0x1724b0ec6dbe6df 0x10bdf96209863cb 0x04413b193da0527 0x1ab58b593c2d086),
  (Fe.mk 0x3df918384db5c4c 0x08080a2ed2d36b1 0x303001ca67ae89c 0x1cc0ea8c9b2c91b 0x3263d0e06338014 0x3fb04cd319ba14a 0x2e90112c9cb8b4a 0x19221dac29b5aab 0x02d5065cfcd8201,
   Fe.mk 0x1090f23f088a30b 0x06f8014bbdc1ce1 0x277393909188304 0x1b94642fb923ce0 0x13fae0b5122b541 0x3f67930ee751fd3 0x03945300e4c530b 0x0af4193a13fe48e 0x1939835f31f1917),
  (Fe.mk 0x388bfe9164de52b 0x2fae00c85765e8b 0x385075ccbbc3f61 0x2ee3660a68999bc 0x07450d0e610d89b 0x212ac003ec4639c 0x15cfaaac2fea15c 0x29c7bef1dec11bf 0x03d515b4cfeea26,
   Fe.mk 0x0ab4761dcb8f14c 0x39bfa7cc47bc67d 0x02589cce6103d19 0x1a0a67960c3f4dc 0x026df28bef6ebef 0x0111461c8649af8 0x0a7f089367d33d0 0x125a5d2f0765092 0x0f8c07d5d2e7bb2),
  (Fe.mk 0x1197fd199ac9e7d 0x2ed2c75dd4a59a8 0x2f82434c3046ded 0x0d0711d14a048ad 0x133466fa4579bf7 0x2370c7ffe43e20f 0x203a6d7577761fa 0x15249541676102e 0x14aa74104a89ec4,
   Fe.mk 0x127f22063f885a6 0x2192d30ffda14ca 0x2ce9da06b1f6f96 0x177a7c55ac12b52 0x0fbc5973332ab5a 0x1af5ae7775cb0d1 0x33ad68eb9d4782d 0x2c04bb9c28cd8ad 0x0eb96700e72ba8a),
  (Fe.mk 0x3eba6c1b06e3b24 0x0d1c6658d29fe0f 0x3455468096a2225 0x274756bf31242df 0x024554bf6703556 0x192e15399f665ed 0x2d37c7085f34240 0x3ad99996df6b360 0x04ff2519ba5c7cd,
   Fe.mk 0x01a19567599f10d 0x0de11e329f64b1f 0x103be1ea2472908 0x33254da6a91f9a8 0x396f6aa84ff1e40 0x26d69364f01fee8 0x29f484ac54d69e9 0x2cdfab61531d703 0x1eefa7f253ffef5),
  (Fe.mk 0x0a49e90ed7ec20f 0x241ea05ca3b3ce8 0x107a55379b5789c 0x2cea6c786f5f33d 0x0fed900d82f8e1e 0x01187078997cdbd 0x347258a7b7680b6 0x133b33635bfd29e 0x1f472a890867cf1,
   Fe.mk 0x3d09b7ea7707828 0x360b75d97cd18f0 0x29406f24e72cec8 0x333846bb2cfe7b6 0x10a90e05ba28ac7 0x0d8ace4c8fa091b 0x2f2d613b2d91202 0x2620ece62255afc 0x0f5c173c97c8dcd),
  (Fe.mk 0x0ce169c6eb49ae0 0x3c468b612ae5e03 0x34f1b9ed5dc6e1d 0x26bb758563f321e 0x36f848df004c4bf 0x2374534cd8fce34 0x07d03a14d03dcb0 0x26c0a1e8a9d36ab 0x0c78a8d2688aa85,
   Fe.mk 0x1951e3bffc931cf 0x3ca418be3cbcab3 0x3e32eafd7190499 0x0084047291cb7fc 0x0509fcc7d96311d 0x342d23d5cbe1ce3 0x39155dfb6a5b291 0x12cb9228de2d2c6 0x1de817c5fee9b5b),
  (Fe.mk 0x067dbaf76777e10 0x3c1e29abc6a70ab 0x0c02163c8172dbc 0x37965d3ad1747df 0x26c9ad794d50fee 0x1692af5dda48921 0x1f8ece448519faa 0x036f09458b61e9b 0x050061f8a67c96f,
   Fe.mk 0x371c7df1a88d0b8 0x23620d4c436f142 0x0d7cd4002766d10 0x14171a9ee0dd7cf 0x02e2b93091ad0cb 0x21b59ed0b02100c 0x0b186c796d43a30 0x20483c320e6c089 0x10926240b61822d),
  (Fe.mk 0x3489f55f48c7729 0x2a2b4000b843371 0x11b5af9c9b1dc22 0x20991dfa6fc79ba 0x361e546f5dd714e 0x05d56461c1e276c 0x248eae15ccb327e 0x247499a1a289a07 0x0f4bd9c579f5fea,
   Fe.mk 0x0de7794f1876c33 0x2627be2270f6348 0x3caeeb431b1ce45 0x1736cc3b960038e 0x04b8748fdb7eaa3 0x0e06eb7db8d540d 0x351a26e7ce5caf5 0x3d5f822b36db6ee 0x0854def3195d435),
  (Fe.mk 0x3619d7ce3188272 0x0b7094e8ef27a32 0x1365a18d4aff392 0x13a980476b92600 0x343c978ee966031 0x34c13f0a35ab5a3 0x32c726995786ad1 0x0b2f2f46f42a9b9 0x14931f1d6140c63,
   Fe.mk 0x3091126f852b53b 0x037c4a48bf4662d 0x375d6d2bfa013af 0x0108215f2874e84 0x244b1bac694e571 0x248b20aa5d4e7fd 0x2cc878bf9d90473 0x2663191e82ce27f 0x03f68898b2076b4),
  (Fe.mk 0x06603401d0285eb 0x3d24fddab0ffe67 0x0871ec4f45d33cd 0x010efc1379cf3ce 0x0eeaea02d18719f 0x1bde91d421299a2 0x11c2fe09256c717 0x106908a7a31fea4 0x13eb3c66a9126f8,
   Fe.mk 0x121278b97a3260d 0x0f60420e99580f0 0x1852472a004e701 0x26c345d0ee605a2 0x17183f0a5a97bf0 0x33d2e373eb9949b 0x083a829704c3fc3 0x3bf9eefe4e2432b 0x0a8b3168c2bda3b),
  (Fe.mk 0x1bdcc4898f86917 0x095a428bf746163 0x2f44ffc8aff8b6e 0x25b9ad33fe49f83 0x30ff12b0b36e636 0x3c2bf0aec4f8163 0x22868bf09d6c79c 0x129874e98ada8b7 0x0cd4b5b49b338a3,
   Fe.mk 0x1d306b09b82fa5c 0x327e348782acdae 0x2ddac86f13a2588 0x2efaf5952327ff4 0x2c47801abb34099 0x2ce84f483301527 0x2b0e328e59bb13d 0x25a62038f786166 0x0f2e6484a440010),
  (Fe.mk 0x0693202c2686dba 0x2a565627c0c09d3 0x1097d6020c9359c 0x2956a7158ae7343 0x13c68a018859a7c 0x0e682dfec5283e8 0x2e35b06a4f63d07 0x1f2a962726a73d6 0x1df3b4db88ed20b,
   Fe.mk 0x0e58386572aab6e 0x068575186249959 0x390a0a6ea370681 0x1bfa7b4e59baa4f 0x222daa70ba4f661 0x0127bdf6b968b51 0x3a13fbec9d3aeb2 0x00b36d08799a8e6 0x0fd3350db72b3b3),
  (Fe.mk 0x113222c70136dcd 0x170a2f428291970 0x2bc231c29442a46 0x308ac35349ae894 0x1e78ffc28db3790 0x273e167f51109ac 0x126903ae8fa1eb4 0x1d8d61da3065d39 0x0871b6d33fab3c9,
   Fe.mk 0x16d2436aca5dac8 0x0c8744c7893bc5e 0x2c0b59eb9159d1a 0x382854ae764657c 0x062fc2fc377f8c7 0x27554854a69e39f 0x14ffd19f6db71a3 0x31180a9784d6704 0x0a530a5241c127c),
  (Fe.mk 0x3df1d508be70ae3 0x371f9a5b25b7bd4 0x14f00995f3c41ac 0x22993dc3f4482b1 0x2c1034c5c3b5ab5 0x20b2500b5b635dc 0x0346084e836d037 0x188a31b52138249 0x173efa82dfbb58c,
   Fe.mk 0x2968f89e12901a4 0x0aa98ef6a7c512a 0x065015ac50c4905 0x1e3eb83a81ce4b6 0x3cd06176114c60e 0x2d45ffc51cb3636 0x3e605f76bb8f99d 0x2f5a12d791b4698 0x17877fd70b40ff8),
  (Fe.mk 0x3717c63cb898c61 0x196692f9d36dea8 0x32bc72045ac1f4a 0x285b2ade055ec2f 0x1726bb15cd8291a 0x07035ca1ecf9368 0x1cc00f62cc544e5 0x0754e0ed2e451f0 0x16b96cb61186b7e,
   Fe.mk 0x12acfa585ee12be 0x3e4a360949cc36b 0x1fde1880d22d0f9 0x07e86bff7044aa8 0x1605d0a150255e3 0x38ab62311f86f5e 0x38858cd0b4fef44 0x0b06e46de327a70 0x131e67582d617b5),
  (Fe.mk 0x0e5631ac424a778 0x158a166a08e20fb 0x343c8921c74080d 0x18accbb539b211a 0x2ecf8670cada59a 0x1cbbae9e934ca57 0x2ac3289c664f529 0x0fa2c55876ab531 0x185e44d233aa397,
   Fe.mk 0x352073db22e477e 0x18dfb41c9f37425 0x253244cc7c892a5 0x2fee3483d836f91 0x0e961a69b44b2a9 0x3252fa3a87e0b4d 0x1181f02adf0c97a 0x270c4077ea95be7 0x030afc82f6b88aa),
  (Fe.mk 0x29ed6a3562731e4 0x08ec1f03b492d51 0x243bdbad8e4c477 0x06bba22831aa0d9 0x3387d1d524df4f6 0x2fc5b9464901565 0x0bb8d0cdbffb251 0x16d7bd906778f21 0x01a008c0d1d96b4,
   Fe.mk 0x2481420ef9051fe 0x1ed19f8aa206431 0x3c0e64935a01f15 0x0607b01b5b9de3e 0x38b6b79dcc9eeab 0x31e70e4eda3e3cb 0x3bdb0e44029fe00 0x1b3cfc4718d0df9 0x11ef2cc1c9e3f4d),
  (Fe.mk 0x10ecabe8a7f4b75 0x39e115228c2e34b 0x01dea0f7286177a 0x3567794110cc461 0x21be60000f955a0 0x3332413d0af6929 0x1d8e67ce1e33a27 0x23ea1fc968f8742 0x1298288a48831c3,
   Fe.mk 0x2affe3a458ff5ea 0x047af7cc32e6044 0x1cb6e09579d813f 0x3b332ef250bec9f 0x0050b315aebf32b 0x3d373cc8531b8b8 0x2c59d53d8d500e7 0x0f38eddd0bc7ef8 0x0bc41fd417446d6),
  (Fe.mk 0x2b3499464839805 0x3015d2b01dea70a 0x0d727d8087d9323 0x271e47ee6bc5b9e 0x31c2cae241e8cd2 0x047943bf7b994e2 0x161ccfd3175525e 0x31f775fc8549ff9 0x19f5c673ed90c11,
   Fe.mk 0x13a18775121e9fb 0x154eb2a4610e5d1 0x0d60fdb5b4a15ff 0x1325471650b74ac 0x24ed57685fc6078 0x029edb395ff8575 0x2737b4126154e4e 0x0a70acac938b517 0x1b03e8c98add837),
  (Fe.mk 0x3b7599aef8b564a 0x38a3a443df7dc13 0x3b418b42f51c648 0x102859a1faf519c 0x1312f66a6a8c5a5 0x37bf636d7ed3b3e 0x12bdc389982ef45 0x3445522bbc40db6 0x0d1a5694b27338f,
   Fe.mk 0x257566d2d14ea16 0x254f6af1dc29e40 0x2524c7e1e645769 0x2922366dbc69891 0x305e9875d0dd86d 0x05b0d3061ce85c4 0x3d0c943d86380fa 0x120b04c7551e9d9 0x003d67eb8a8e1ef),
  (Fe.mk 0x2669c5ec767dffc 0x374cd6d78408fb8 0x31eeb3a7e40d9dc 0x0a62151435641c6 0x1c51b052aa9a431 0x3f7b95032335b3e 0x3b5944aa7b09e1d 0x3312d04ba0ca327 0x1f61f78d090068c,
   Fe.mk 0x24e885d35a61c69 0x3fa55c64bff24c6 0x13647163416c2e0 0x184f462562bf2e9 0x1138ed578c2ef21 0x1dcce9d0841a92b 0x185631ebee066a6 0x131b241e1ab9bd9 0x1e26cb3441e774e),
  (Fe.mk 0x16c1e7478e91b2b 0x1587dd6f38b7ecf 0x1ae76e75d129074 0x11ed8bc10797ca7 0x381fb128e4f2f6c 0x08fd5a345d0a856 0x0d4c3cdc974fc01 0x28a91cd5377ca16 0x174246759c9e40f,
   Fe.mk 0x0e0b444006146c4 0x01f17f8d4da9ce3 0x03cd95357979837 0x352f6d6c3ac47bc 0x28233169a49c18a 0x19943071c5d03b8 0x21bc156964ae1b3 0x1da99c17db62cfe 0x002839f4b4c1975),
  (Fe.mk 0x19bf2e41f860863 0x2e55c60ca94f811 0x3d4d79cbbdc64d5 0x2e14fec3f74dc49 0x12da70c6b10413d 0x3e0e8292a64cd1a 0x2d305e495a2bb96 0x03f4f488210d008 0x05aab834de255e8,
   Fe.mk 0x2e367dee1cb0748 0x00dbccbecbeda20 0x1b25ad2671d9c90 0x062ec87fdf7578b 0x26fd2241af85629 0x24f69f6abc5a11d 0x2894107f660f005 0x27f32d7ba5fff1a 0x0fe3d1720a17a7a),
  (Fe.mk 0x11ddedf2e8a44c1 0x218952542bc8cb5 0x02f2dcc9dc2f046 0x23cb670936bad08 0x3d74c973b68982c 0x0acef4e483c9244 0x3f5f0d5114e7883 0x00b14aac8d41501 0x12176b918b4be4a,
   Fe.mk 0x09ab5d0a9508382 0x3087c9757ecfca3 0x124253c66aee88f 0x315ab52faf2fdc0 0x3301fb1acad19a3 0x157d6ce1a010378 0x1810396e753d85e 0x27fabdc6c493797 0x07d6f8bae886728),
  (Fe.mk 0x2361565f43e34d7 0x0c815a2267f5f58 0x2df0836929e53de 0x3c4ed50835e8ab3 0x3c4afc1b018b828 0x22c351f0c1f98d8 0x1e9ae2d01e86331 0x014c40efc3bc354 0x0237ccbb8e19f23,
   Fe.mk 0x211043774402581 0x147f2d450b107da 0x1e74b98e1160f91 0x1229832c769cce4 0x06904047220b52f 0x2c3b2837a759fb5 0x020ee498818ef83 0x37477f3c6abe4ac 0x0c0780d90d09b13),
  (Fe.mk 0x1b738e041a6b4c9 0x02c84b3d1e110a4 0x22dd61adc8e79bb 0x3481b2eeb130ab6 0x2cd953b3ea3c4ce 0x1566af8252b6e49 0x0fc4085feed9dff 0x18d69c40cc248bb 0x0062c6774dbdfc1,
   Fe.mk 0x2f1da5dcacd7716 0x3b18ceb6d1c1239 0x065eeea72b47406 0x2e2593821116e5d 0x26633363b94633a 0x3aa517f84e6cf64 0x13dad57de3ddf80 0x1f3fc84dcdc9b80 0x183295cb4f5a969),
  (Fe.mk 0x26844edfc9a5b79 0x3719904ff5474f9 0x08ae8ac757eb2bd 0x22a3deb2cca5330 0x261971f2bed7085 0x0c92845b7fe63fd 0x3393f7932b05d56 0x3ae8fb91bfa1416 0x1408c0e7457defd,
   Fe.mk 0x2d23ffd5b4eddd4 0x0713e7d91af1424 0x16c4aa7712164fb 0x24043e5859e6aab 0x2905fd54dfee09d 0x32c680dd5db6fcc 0x205d3dccdbafc1f 0x0a8bb34768376ad 0x04b53311b3ac4da),
  (Fe.mk 0x0edb5ad3402ee2d 0x1a90f2f52c71ef7 0x24b6506cfda1d43 0x1b1202a1916c005 0x3a056620ebf9d8e 0x395ed7bdfdd332e 0x140e29c8709072c 0x2e7e5ee71709111 0x0a248a9925f5fde,
   Fe.mk 0x1f99bd6e6a7fc45 0x0ccf43875d31641 0x1a611dcc140485b 0x1cb41f37491856e 0x27e8fa273ec52b4 0x21b91a76179e1c9 0x0b31dfdd6e729c7 0x1a369aa4cdb5bb9 0x1b592c96784c606),
  (Fe.mk 0x3cf39706fb919d2 0x0d06f0262a13dd4 0x008ed734c30d2ed 0x17927ae0308dc9a 0x0cc820df88eadec 0x294660d58cae479 0x0c14aa63c7c914c 0x1ea8675ee1d2937 0x125766038a1dc2c,
   Fe.mk 0x08979ec26ca5f53 0x106dd0572a8dc4d 0x2fba1888e85b45d 0x106bc11c2ca495f 0x27c60f5263dc8ea 0x0b06c0d10ed0f38 0x27fd74f360b41dd 0x154cb4e0f9d0afb 0x1136a10b39eabe1),
  (Fe.mk 0x1c1207efb5098f2 0x0fd7a00ce168df2 0x0496cf7bdac53f8 0x0b4e0c46e2d7d79 0x06a28e6e9fccce0 0x3c373cc6ab7238b 0x3ddd5980035fc01 0x072d7da0a88253a 0x1edb43ee219fa1e,
   Fe.mk 0x01b13a4ff0775c2 0x362295b1da447b6 0x164c6adf2232796 0x0a4263e58ae0a3a 0x014e84c98796870 0x19a7110a75c9265 0x2fb471c197b061a 0x372144e0444b781 0x04ed4f6014ead60),
  (Fe.mk 0x2c3c758ae7354f0 0x148baaee6fd2237 0x39316ce14d8834e 0x303a3720cb52567 0x0963e4bb9f9ceca 0x0ab013c9c921b70 0x0b8ae80b1fa5f1c 0x104ef690c32be81 0x0a5c4018c01a0a4,
   Fe.mk 0x11c15fa7d4a907e 0x3a15ef054a3d6a4 0x1be56e58f597ff3 0x3ef850b5d5b2045 0x1047c73ba9208eb 0x116d8e10b76c03e 0x0f0dd21faeb7795 0x239bb96930acfea 0x1d72aaac3c2f644),
  (Fe.mk 0x27c95957f80425b 0x0161a9dd88ab7fd 0x12de46501289536 0x0031673b83eec82 0x0517997a9efcf68 0x22c8d7dfc9c51b0 0x12717e7f3263800 0x272ecec0e1ec5fe 0x05bc87c22964987,
   Fe.mk 0x3d78d972225e801 0x1f398784ae6890b 0x01c7046fa43b111 0x16b077cfc16ebc6 0x3d24e94650ea6c9 0x2199fe08fdd95c1 0x244d9f68e47f69a 0x3f1fead2513ac30 0x03e86f106b928ac),
  (Fe.mk 0x3ae0ad5147067cc 0x3456a87177eaab8 0x0ac59abe53f5b0c 0x1f21f9389065a9e 0x17156d6b8723543 0x3e8f14824cc6d94 0x224d2fe33e07f8c 0x25960b0ad9c141b 0x0c152ea7bc64e23,
   Fe.mk 0x2c2a572e5f77641 0x39a6b00cd0cf250 0x145f48f2e68b429 0x2942978de01e70c 0x1e81dd80b8f1b5d 0x20c54852a44c362 0x0e83bd7f3b07305 0x0a9fd7c1b564334 0x1f33553355c12a5),
  (Fe.mk 0x3a03b516055a8d3 0x22db2958d2b745d 0x323e5def340d26e 0x1a5231dadb30b6a 0x0122e34c6878023 0x1fbfa9d3b3449ab 0x0a7c5ac783512fa 0x02e03fa4315a059 0x04acb8f4406cc6c,
   Fe.mk 0x338768c64faa0d3 0x08f9f5814800727 0x31d703f7e7f9574 0x0ed7adf93fd26f1 0x3156426a71b6477 0x17486419cf529d7 0x2e9d9dc5fe37ee6 0x0679190b1d1706b 0x0957422c1076154),
  (Fe.mk 0x01ecc4910ac6821 0x1305917bef19d98 0x1ed9170a06b9cb1 0x311e68975a3d692 0x18a73924dca1054 0x1c3f453be3249ab 0x22ccd74fbcab55f 0x341b2e89637ab66 0x170f91ba5f0f858,
   Fe.mk 0x21b0821991fd8ef 0x24cb16f8cadb64a 0x224aaf02ae42ac4 0x2b6b85c239856d1 0x322015154fd6e22 0x29ec3e4d82d39f0 0x076693ff5e48465 0x05f69ce96b0ea35 0x11c50c3a7082885),
  (Fe.mk 0x0c8bb33e54fb778 0x365350af03b344b 0x1ca36069b39cfe0 0x351cce0fbd236d2 0x0856f89344793fe 0x134075e919d87a3 0x08e3015ac665e0f 0x3b8d0610b51d5b7 0x1d0de2299f9a0eb,
   Fe.mk 0x1f79a181b5a17ed 0x033ea0e2bc05eb0 0x2d779fb69e131d4 0x0fdb2bf1047cf2e 0x2da3bb12f4db319 0x21dddb9107e11e2 0x017457d4d22669d 0x28ee704a30bf92f 0x142a653ca6022c9),
  (Fe.mk 0x3707ae3fd02986a 0x1ec1f64e4b4bfca 0x26f508e5d5dc211 0x3e3d832c318f3c0 0x20e14103f3aeba9 0x0fa1f8d9dcf0539 0x2d301d4d6bcba40 0x3eae4271f2849c6 0x009ddcce07951de,
   Fe.mk 0x18c559de5c3dd32 0x23a2d1a91957210 0x255be3766da12b3 0x3d8aff6c08273ff 0x1ebdf9786f8aab6 0x1367fe13620f406 0x02346aea4569a04 0x19ce04fe7a87074 0x14704b2e01dfd14),
  (Fe.mk 0x0a8dbed9614632d 0x2f8ed3c276dd09d 0x2fb41d9537fb002 0x1967be9c5661def 0x2d46c31911aaea6 0x02e5c79dcc282e2 0x2af2c9d5d9a618e 0x26a4c92984399d6 0x0fdc08502afc9b3,
   Fe.mk 0x3fc25f17339694b 0x223de08070660e0 0x3f7cbce6ae6fabb 0x24c7db0ac2c6256 0x0ac878123c7f05e 0x2c55f5f83e1294a 0x2c1ccd8a594a282 0x37f6a20d458afb8 0x195acbd177101e3),
  (Fe.mk 0x3a66806c574afb2 0x1b8bc1d253b6471 0x1ed816bcb39de64 0x3e8173a22e7ac3c 0x3d52bcbc29905c9 0x3cb0356af084772 0x0be95c11224f6eb 0x2ea126c88f2808b 0x13d6cec52270211,
   Fe.mk 0x15faec5d96bc480 0x0eb0b223840aeda 0x2cb3cfcaf3515f2 0x248cdf5a291a0ab 0x1680dc60056e0ed 0x0f9b5e6718474a8 0x10748cf691041d3 0x121e5e9f311aaa1 0x0ada61e777d271a),
  (Fe.mk 0x0be6ad737480a2c 0x0c1d7ffa243dbb5 0x0dcf1322950647d 0x3d63fde8e98b01d 0x10d361e6f574dc8 0x3545cdc43c15391 0x207557bda397c06 0x1baf360dbc0b0a8 0x180e066b40d119c,
   Fe.mk 0x17c8462a873b9c0 0x071bfcd12404521 0x097552b074c87a7 0x035c2b04d76e401 0x08f9dc02f84286a 0x1636fc65f51d2de 0x330ee17bf53cbfc 0x2c8f8432dfe3269 0x0d0457c0f1bce69),
  (Fe.mk 0x07e78268b255eeb 0x09fcb8d4a2f589d 0x36a9d666acf56db 0x27e4d7b57a09098 0x102f021c663a16c 0x04afc094a078223 0x357a84a68623144 0x0ae6a8add4e0685 0x1a5959a03b26005,
   Fe.mk 0x277e3c385fb0f8f 0x0e5f610001f250b 0x3d823b0e10e174e 0x09ba7dd534c9959 0x3470dc606cc0363 0x2aa6c5b481a21a2 0x109fd56b04449c8 0x120866a3a0bcc8f 0x14a48e11ccacef9),
  (Fe.mk 0x3e1b984ab38a9ed 0x0104e6799549364 0x3dd6f5260644ade 0x2f5794ca92a1516 0x08163e115362e32 0x0af8ae333853bef 0x0a450e283412e7a 0x3413c30e41ec1a8 0x0f7708fa800c68b,
   Fe.mk 0x2215403a38936c3 0x241425944840aaf 0x13043c61a1ff32b 0x0392364de3fe4bd 0x118ac9587f88461 0x2b7b2b99bf7e501 0x38a88df81cdec79 0x0db72ef16a6aec3 0x0e44243720aa3ab),
  (Fe.mk 0x21b97b52ffc4063 0x1a97cd50cc44547 0x0ad4274b06d9d55 0x159940563eeb1fc 0x389cad51554950b 0x0e180c2368335d1 0x3f57aae0b8432b1 0x296a82ddfaee520 0x1b4a8291b1ef2b6,
   Fe.mk 0x14c3331dc4d0f54 0x36fbd33eb833bf2 0x0fadda3f466e03c 0x19fd542ca7b3225 0x12048dc0704b598 0x2175ac28290a108 0x190b1665fbb5fb4 0x1d751a03462965a 0x0f8b28404b574c0),
  (Fe.mk 0x304853e22791c76 0x2aebb2176c3eebb 0x2f4715668d8bf88 0x21fc87891ac77ba 0x3b111b18e851198 0x0954756437ef127 0x13aaf3b400a5186 0x11b2f80d168fbd8 0x15c8af0fd29875a,
   Fe.mk 0x010ba0c442ae559 0x301968c775aae6a 0x0e772eb49db978b 0x288ed9880e02747 0x18b813e5a07a792 0x3dfc24bb80333bd 0x34ad721206cff3d 0x152112e9cf860f7 0x15a4a0f33f618df),
  (Fe.mk 0x1b2d1f79b84671d 0x3a555e83265217e 0x1ffc64be55c985c 0x2cceeb86505680c 0x3112e113c98c254 0x05afa998e0b8c13 0x1b81e9e79a71c4d 0x3f7e2d8e46a09ef 0x1c6c837e0e56830,
   Fe.mk 0x053596b99e6bd08 0x2ae0d7cba137380 0x0262afd054340a9 0x091c765231fc74e 0x06b899cbc8eb8bd 0x2fd73f18e38b079 0x0fcb10717a96be6 0x2fc58c9d0078a96 0x0cf0df2aacf9eba),
  (Fe.mk 0x38107bbb828a721 0x3e2896831954dac 0x1ff26a298ab30e7 0x3fa95901f2f30ff 0x3852ab49b3f58ea 0x1bd279233a0c7fd 0x2b3ed0034607b90 0x2ca36a846497414 0x007cf5252791f85,
   Fe.mk 0x23af7bffb4ed1a4 0x0056076b03f2112 0x025350952f9cc5d 0x18e57ddfc502e62 0x0594f9e59ed7aa4 0x3f0453a8a95f465 0x1a0bab40a60c225 0x0d4a4e6e338b246 0x073b3c31c15cdbc),
  (Fe.mk 0x161662ec3cde709 0x2d61af33d70e086 0x040b2f6d2bca524 0x32f366e490d1ec6 0x32f338238cb67b2 0x27fbf56920abc92 0x29f2f8beea0e994 0x391821988310d09 0x0cd480c63467fec,
   Fe.mk 0x317d3c40c6ddbc0 0x124737f51601362 0x122d34d907d0d99 0x2856bded910b1b9 0x02bc8b7a76241e6 0x1c7356072563016 0x1064f8c984a4667 0x2900554f3350e51 0x1c4744e7f555f22),
  (Fe.mk 0x04ab2ba92a85595 0x0100b7ab89e35d9 0x3817d3ec5edaee3 0x3b7e3316ad9516f 0x14eccf352260eb8 0x09dd42d91587d1e 0x3a030e06b75aaf5 0x39ef4a8b36e0c40 0x0a34040ece596d7,
   Fe.mk 0x2ff27966b2054af 0x1a7fdc28087db36 0x3fc191b308997ee 0x34994fdc0074d6c 0x3e9c30e6cef8907 0x3117822ab8beaec 0x1f7930f09f39993 0x1f211b4137d7c8e 0x0de342dde04f1af),
  (Fe.mk 0x2cb60853bfb8cb1 0x20a74c476369946 0x0f5549350612917 0x04c74268033809c 0x3f537052c3f0f55 0x2ed7c15726613eb 0x3174f29135305aa 0x392ec8574c7e995 0x0e9d738cbf1e8e8,
   Fe.mk 0x1fd96af6da08ed0 0x28ca7779fd75c01 0x3c5456414aef328 0x2dca4251e6dd3ff 0x2d085159d3f58f9 0x32f2ae4a9fb566d 0x2a4a810f0cfe5d5 0x28e31c07fa9a6c3 0x08a58537f4729a3),
  (Fe.mk 0x37e62554934eb71 0x3b182ae3a896b0e 0x19066016c3e52d2 0x21bb43862ee7ff5 0x14ede6af9b752b5 0x037ef088b19158c 0x323a278c57bed41 0x37d41fa1309cfa3 0x1d21bb70c4b7021,
   Fe.mk 0x18776755474068a 0x2687278aea43f0d 0x2fbbadcb4b30233 0x203a4af7bc07ad0 0x20bfff87ee229fd 0x36bfce27eb0b672 0x0af79c26a3e616c 0x34d7c515daa1939 0x1c03c99afb81894),
  (Fe.mk 0x28154ec130db1a8 0x0bd68089a44cbce 0x3164a6eb3a01a21 0x030e345b243057a 0x327adbcb8196315 0x1c720281432d455 0x087f43e9ae5557b 0x38a8da72af0e60e 0x1cc7de780bb9b5d,
   Fe.mk 0x0bf564e8c9aba68 0x3c78655195a2a5f 0x06b6bd840e3c414 0x311a59941af1e4b 0x1df7ee90cf6671a 0x06ad951b5de24cb 0x3bcbb74ec66a1f7 0x112eb37a59ee82b 0x15088ea47025bc9),
  (Fe.mk 0x3d1df124f060f81 0x0c6b83929e84bcf 0x299e990e6826c13 0x1ac8d3cc0e734b8 0x0f7507cb13acf62 0x33868c7d521de15 0x0da6ff4ffc429ae 0x05c196653a4b71b 0x02a7b3e056b958f,
   Fe.mk 0x3cf7087b4db271a 0x09cff328feb0497 0x08b793043b47b2e 0x2d911aedd3e1548 0x3e378515fded6c7 0x3ff626df85e0b48 0x2bc860ca9fcd438 0x059b2d64fa22825 0x1577ea50adde140),
  (Fe.mk 0x118e99f714eab36 0x2ffcb1806d21847 0x1009c998c38f767 0x187fa4ab0ae2573 0x31437ff0069f590 0x15cfc2fc7153e62 0x21cd06e5bcc1c5e 0x2b2de802875e399 0x15a98f350adb23d,
   Fe.mk 0x2753517b5ce959a 0x03f6880da54ffa7 0x054bdb5dae351ed 0x049347877a712b5 0x25d79b50bb5a8ea 0x3e8e2bfc095640c 0x063eaa6c30a1751 0x0929a6b7f5384e0 0x0621876aa06f735),
  (Fe.mk 0x142d9185ee11a7d 0x1fc7363b9542ebf 0x15d8d19a7f4abcd 0x2f6d87e98a36961 0x134ec89e3306207 0x1c1925674c528c5 0x3bdf545a42ef1c1 0x21b0459e6e3d176 0x18ffacb7ed42704,
   Fe.mk 0x3824d5f3fd7fdec 0x02c2624b8b59977 0x340f61d4ea7b76c 0x2626f975c2a7d04 0x38d3b3eaaa2fb1a 0x010059a001c0d50 0x37a0e6eac9b60b4 0x323a9661a6f5939 0x1f5057b55f1614e),
  (Fe.mk 0x14f8fd42628b1f7 0x1eb4e7c5c769369 0x184bf0f52f35c83 0x329494ebf7b91c6 0x1a1fa31019e24b1 0x0860804d56c475b 0x07350cde09c6c40 0x02e2890f2c7db4f 0x1c531b71a86d626,
   Fe.mk 0x3dc464d6ee84211 0x3c8d66871c934c6 0x3701232f3a62b9b 0x30a4121d78912fe 0x3cf58a813eaea0a 0x34073bae8feb42f 0x318f4c0a94e211e 0x200d44468a725fd 0x0d6421f35b8a8e1),
  (Fe.mk 0x1aa8cb57d71957d 0x2a7d9bda3eb4269 0x34b4b91d200fdf5 0x1ebcd834862525d 0x34bef7393167662 0x1770fcdf3bac053 0x2f2432c300a0bc7 0x2982d4aa25f2afb 0x0ae4f8c1277427b,
   Fe.mk 0x05c848e84fd4329 0x17bb9091df9e9a4 0x048161102aaec86 0x1dda7520175a2bf 0x3350cd2b106405e 0x07cd50b279ee953 0x0686192761bfb8a 0x23ac4df8e88548d 0x1d1bc69267f5184),
  (Fe.mk 0x0b979ca49c979be 0x2ee0b831eec2b02 0x078c3ce7cca19a5 0x092020db63e78b8 0x1f2bf6db0c92e9b 0x1df3119328a166d 0x080c7d432b20607 0x3fe4b9505e170ae 0x1cd86473e6d61b6,
   Fe.mk 0x25c0d29f10614fc 0x03d62de0c0beb78 0x09851dfec2826e7 0x391cb3af0aa5f76 0x1c1411c67a774af 0x3e55bfc4eb09d1d 0x004a7efe7e6f49a 0x173b8cff51c92f6 0x16b8407088104d0),
  (Fe.mk 0x1e44958dc08e102 0x385b1879e532c9e 0x3b811a7fb99f0e8 0x37f74d98f1ba3f2 0x32d0ac5adb9b947 0x01613557dd8538a 0x02c6cf195fa67f3 0x27e16befa1521a7 0x1db4b4d63ce6215,
   Fe.mk 0x3a653b062c0b29f 0x092e7adaa6777ba 0x19e69ec6151f65e 0x32f5529d3e2bff6 0x21be202480fc70c 0x2e34ef61fd06b9c 0x14923156a4356e6 0x00bcd64f0396fca 0x08959d16a6708f0),
  (Fe.mk 0x37f20ca12d39d48 0x2367b3da921d445 0x040f9b45f757093 0x3cbe13dc4d12720 0x04296cf4d4adf72 0x01d5f37f740e22d 0x1defe65feaf7c6b 0x2465ac422d25a41 0x1a8a6a67de39e63,
   Fe.mk 0x320cf3af7b4e7fa 0x02f1afd10652ee7 0x2b88a9aa23b945a 0x3fdb6538e364268 0x0e157300dbd8e35 0x159746e0f3b970f 0x2790d9b7de0a807 0x07642fdbe75d15d 0x117443e948b86a1),
  (Fe.mk 0x11aa754446224b7 0x09898d9bc3f5e22 0x0ba54bec9ecb5e0 0x312fcd4eca88e8b 0x31aeea498b43cc7 0x101dffc40500cbc 0x37518afcbdb112b 0x0a7228d18730905 0x1e156ad502f299a,
   Fe.mk 0x34da72123384140 0x3e98e4efa770774 0x2e8f6efec772c06 0x24978e5ba6d80e5 0x2d3f61d1c959da7 0x09e84a0d5e9984e 0x1938583710b40d4 0x3c7c70e0eab47eb 0x0ecea38052c0274),
  (Fe.mk 0x2be3d6da6c57361 0x1b1e5c46c6a14c5 0x0daa9d93095f449 0x28fba88f40aa131 0x0a4d5249b00441c 0x0d72ef801169f8f 0x19d24a9217e4018 0x1b696fe57004a09 0x150b1d6d5030692,
   Fe.mk 0x25abd4e12ff8e05 0x23a9cd4b39d49ee 0x11929f192fd903b 0x110e8aa4c8ddb1a 0x26ad7a73c24faf8 0x32193d64bcad339 0x305cef3d15e44fc 0x33433d4f861d01c 0x15ff1c421d04747),
  (Fe.mk 0x0047c19c2992961 0x24e27228f2a770d 0x17fd2f54dfd0eb0 0x3b07c069b2732cb 0x29dcad42f292818 0x216fb2d264313c3 0x3fbe954d418eec4 0x0b4a1f99858d577 0x13cfa8ddcd37cec,
   Fe.mk 0x32ed4c49ab2ed98 0x371d6184412ce35 0x310746ebe5ea83e 0x384b990bce671c8 0x34d1740e6595c4f 0x1e3cc1d82c143b6 0x2be23d269206245 0x323165900c918b6 0x15fee157cfdcc00),
  (Fe.mk 0x16e2f569f1b60fb 0x287e8b1bdb774eb 0x1a7bffb0db7b9b9 0x2a6ebc60da0310d 0x3d4ce95f6dcc6c8 0x036ebfcff05ed43 0x0b7d5723f3f855f 0x383bbec91b912da 0x0eba35e2356cd66,
   Fe.mk 0x2891fdecdccee39 0x183165b9d4524c5 0x25205dd2e5da04a 0x1c6f325f5d834f6 0x2abc0dca72980e8 0x133d390886c24d4 0x369979f342b89c4 0x177bfd095014faa 0x0417c967c19ec28),
  (Fe.mk 0x3b54a897044c46b 0x1c1f81992c057f3 0x305dd82afe329fb 0x26efc5c2ccb0676 0x2e7881a3688c6ea 0x0e306e3c980df50 0x131d2a619520068 0x3abf8514c89647d 0x1aa665ecbeb6e58,
   Fe.mk 0x2b3729f6237e71c 0x237144d32073320 0x0a47ba8b3a977fe 0x147578c0f00f8d7 0x215ad70559ec39e 0x0d83995245ae7d7 0x3f469ba7f532b93 0x31e14c653cc0258 0x0b3fc9a690d8d37),
  (Fe.mk 0x01f605d9fc3e8f1 0x3f5f36bbf988384 0x19e151ca0332dce 0x2bbdda18858a521 0x104eb8f40a0b056 0x2112786ba0ec3f5 0x2784e15a850c10b 0x3c7cd62dd624d31 0x0f4a46d8a4f730c,
   Fe.mk 0x0937eee19eb4cb2 0x250e528defd17da 0x3912ebaf7259346 0x2bcb430c3192442 0x10548101d1cfc63 0x1c1c3f3d72ca89f 0x1ec61cb985ce541 0x2369e06a9dab03a 0x06b03bb9cdf09f8),
  (Fe.mk 0x073514d86c024e4 0x27d63dcd1fd122d 0x2238a6f52f0400f 0x36dec5095489aca 0x0134e7ea3fde222 0x042a2cb9e4a1067 0x0ac49438be4f548 0x0a53f7dd2088167 0x0c0f1e605f4d1e2,
   Fe.mk 0x1c8fed17c7a2480 0x009db83cb0e5af5 0x22811a180f01a6e 0x27778cb4daca79a 0x20011968fab9f3c 0x081dd02c57ad242 0x059753f67b9deac 0x3e8f8ba3a06b76c 0x1839d0801766910),
  (Fe.mk 0x2925eeab8f3bd93 0x0bf13d1e8d98f08 0x328938255ecb82e 0x186866da251edce 0x2a37ccdf97b7a93 0x2c5ecc6ffe8e477 0x3eeb5e0e2f6602d 0x1da89b47d270251 0x049186ef3ff3780,
   Fe.mk 0x1a41b37b9c51ea0 0x206f8695f3f5480 0x13c20ab994f4d37 0x043567cee39b77c 0x1d8ce41980affdf 0x1e98e99ef50840c 0x25efcdc60ca5168 0x1fcb01de64acc27 0x0170425aeca61e6),
  (Fe.mk 0x046ad6d5ad7f452 0x18f58c2f116fe46 0x29448ae4735fc7f 0x1204f0dcef55ce3 0x1b507920c65461f 0x246ef82e77d1d20 0x2576ca75b1e2aac 0x350ced66e6c9931 0x0ae6e5bb0b3a359,
   Fe.mk 0x34b0407da44a569 0x045c36a9da469bc 0x1f9628a7a76de26 0x38f96458ddc8972 0x32bbb2ebb3e2f6d 0x2fa3b8ac9505559 0x1a210726b833742 0x22b005314a90ebe 0x1209713b2e50017),
  (Fe.mk 0x158ff61939f02ba 0x3a3834a6974b347 0x3230ce579098ff1 0x15830cdd7b2adb9 0x06503615db356d8 0x0320cad7b04beac 0x25ad7ded256223e 0x1265a486147d04c 0x1ec5262521f7428,
   Fe.mk 0x16539d68cb6220c 0x3bc02d81b7d2fb7 0x0dbf1cdc936d82f 0x3365b59b59067dc 0x156e095edb84241 0x2b679806de79c42 0x09f4e084948ead9 0x201642e047671fb 0x01e6462b28bc23d),
  (Fe.mk 0x1ddcbd7bed5617b 0x110d4a67f1f38fe 0x30cf726d1432387 0x0b4d665c5edd0f6 0x01ef1e1dc34c789 0x3509af86d4d52db 0x10ac5a06f21f18b 0x207f49a200fcd02 0x031d03214f4d0bc,
   Fe.mk 0x02ee1d164ac7dc5 0x13b9ecf4faf8358 0x037283aa26df4cc 0x1a34f813b94fec9 0x32ddab80b69df2a 0x224dfb6169fe2ee 0x0029e835fbed890 0x05257388a6557db 0x1a25dec1a5bd6d6),
  (Fe.mk 0x0106e0712d25e20 0x24de78193c22019 0x27663992e46a259 0x3afabdb00f50557 0x363e96521dfceff 0x21247f6084c7a7f 0x33a4b79005e7b03 0x2a5317d82d25682 0x12f112adfe16044,
   Fe.mk 0x08e25586d372ced 0x3601f682883ff59 0x11e9854e80058c2 0x0eca690ef11f0e5 0x09a410f8b7b1125 0x3233099b6ba4741 0x30425f8567eaf87 0x2972b63d3827ab3 0x00842a26b987ff0),
  (Fe.mk 0x28d8d88a312cbf1 0x1b48d94d3e02e28 0x2a8154a488011f2 0x3c80f537880b919 0x2a32d2315648bf1 0x365f0d444b83c43 0x0fc6969b53c6a7a 0x21204f39b292e10 0x0c3a8fb433e0075,
   Fe.mk 0x2721e26837a52d1 0x1fe753ce71d49d9 0x2ece353d5b746f6 0x0a79fa47ae70726 0x074ea059436e588 0x3e1d665a070c19f 0x2c40a02f3fb22fa 0x120b9979b1caecf 0x113edeb3cadc01a),
  (Fe.mk 0x0c3c1b23b2de7c0 0x2a84f5c1ea11b41 0x35ba5ff64717a79 0x0f621c932387d29 0x2455adcda33de4e 0x0a7fae6998882cd 0x3a36172917c0c6d 0x0ca7e398cfb67a4 0x1662ab24a85cd89,
   Fe.mk 0x103e90e01c94c07 0x1d9c7889905ef07 0x03f5d1ebee03af5 0x26d8a695125c87b 0x2960bfdc748b5cf 0x203117da214d26a 0x23fede3c4f65143 0x139c9de8ffa765d 0x0894b7b6da9c7b1),
  (Fe.mk 0x2285fc15bd459dc 0x23f3094943ddd38 0x33e086325f8a3a8 0x3bb31b6746d9304 0x014256364b42f9f 0x2db7fa7be5ec9cf 0x225b1c550da9b6b 0x13baf9b5a66478d 0x09eab948085a504,
   Fe.mk 0x1f8f6b27b1227d2 0x1185e5d26e282de 0x3571763f5ca4f31 0x190e50c4b727a76 0x11e0b9e0841601b 0x253e16cadbfca13 0x1e910adf6420608 0x0e4b15b07401838 0x079cc4c75ab29a6),
  (Fe.mk 0x2656ec59610c7c5 0x3152753497c434a 0x31bfd50e79a5d9e 0x3f2e90c719bd3d1 0x3d65cabf8dd8e6b 0x28552a67e53f4c4 0x2e5ab40a0593d74 0x246982325ab9919 0x038e88aa2334ad8,
   Fe.mk 0x02b969ef66f298a 0x304df0e062ce3f0 0x3f3251418cf5c89 0x245fee036f7bce2 0x1a5b0ddf8cf8824 0x0883b182ea19c18 0x0901f425371fd83 0x176ce5af140ec2a 0x1ae6488cad7794b),
  (Fe.mk 0x3c3443d84ae9b21 0x00e07cffb26b82d 0x15a3dc32c501d5a 0x1d665ff8d5dca16 0x0adbbb4ae520fcd 0x3b89ae93cd603f5 0x3963cf4fe523d52 0x3ec83cf5187fd61 0x1dcd8aa227907d3,
   Fe.mk 0x3f80c8fe8be5830 0x3f62b2260f53d01 0x11ae4c95fb49666 0x06ee6c784e5c929 0x009111d2d3a02ff 0x39ddc1f509301bd 0x38ce705d6980e8b 0x3f3e4e4f2090762 0x04573ebf15ac7f7),
  (Fe.mk 0x32bb175285033ea 0x2d85a9423f3aebc 0x128d4a54973a7e3 0x3a4bd92786f5f26 0x25e355c83b9eb1d 0x03dd3d163195410 0x3af4c6dea0d4d8d 0x0f8fec60d3718da 0x1d9ca51f7dc51c3,
   Fe.mk 0x31a7a08e9a1f79b 0x3863fb2c0a0d5df 0x0f6b9d31ef57ef9 0x180826464311002 0x1b05ca6b0ed50cc 0x1ef8833c05f4211 0x12b22500cbb153e 0x0a1365249042f29 0x1c85efe4141bd76),
  (Fe.mk 0x0f707810da9ef16 0x0a96ae0c52e6eff 0x1945296397068a1 0x15dff70e79e7d6b 0x21ced4492ef420a 0x38d54fa8ab084cc 0x019845f36d56cfe 0x1db8a8c634477a8 0x048781b077a8956,
   Fe.mk 0x10a1bee2fadd7e2 0x394fa613747daa6 0x0459767f35896a3 0x32cc884897d4d80 0x3c282624f82933a 0x015b2f80d834d64 0x207b708f557d88c 0x150e08e717e58ca 0x097a6ee2d757746),
  (Fe.mk 0x34c7951d7e3d3fd 0x1c873c6f0c749a4 0x1897df44101f6f3 0x0d5bac60c416ed8 0x0fdedc265467678 0x12669e8a3e403d3 0x1f56942738c033f 0x3d8afc0acde4f6a 0x186b797898a4b42,
   Fe.mk 0x37475f890774478 0x135fc82bb0f6f3c 0x1adb47ac1a270da 0x22dac9bae28040a 0x3ba26c7d09b8c74 0x1b6e486ada81590 0x3fd9f0a44fe1bc9 0x2ad5cbd40ebe3f3 0x1c3235939af0b81),
  (Fe.mk 0x33bb1536af77010 0x3bc9c200df299d7 0x047622ed190b5f3 0x19defc62a72f1f2 0x10c3fa40fcdf2ec 0x11643cdac23090c 0x00724af843b5a57 0x2e42940b4de90b7 0x1b4e7b4ce99e95c,
   Fe.mk 0x34ad5e7c2420c2a 0x3dcee681eff066d 0x28e942a25a99f22 0x213b0d083cd78df 0x1b50d929f66a73e 0x3b6a66e7b183a4b 0x0c40aa9ce3fe16e 0x02c7d317184d8ac 0x08e210650753738),
  (Fe.mk 0x176371e0b6f1ad4 0x12d071dfbb24ff7 0x1d11f3cfbfdc1b4 0x16755053b36fbb1 0x248fa8874725bcc 0x124124fa91a53fe 0x246915fd38ed2af 0x23cb66b94535d3f 0x1cf6f5f6ff40fb7,
   Fe.mk 0x0d7e50004a68b58 0x21206afe408824b 0x2eb94f9e19dcb8c 0x1bb554ceac11342 0x03ed3e0c56d46d9 0x06ec7e9126bfa3e 0x3dd372bc095b799 0x24594dbe4acaf35 0x141f9cc482f5039),
  (Fe.mk 0x2ce03a36be21887 0x209ff1e7980e433 0x3e43610349c9a4a 0x269cff68293b424 0x0e1cb4850038262 0x15b82ee03384284 0x15655d7f4f58e22 0x0ae0f6fbf9eefb5 0x1154e773f127c2d,
   Fe.mk 0x1818724315d7790 0x07a1a68766b38f3 0x2444663e7a2ff76 0x045a1635c162852 0x0a27073e5937394 0x0dd9f91f337b21e 0x0010ff58e51058d 0x31d6a69ca95b97a 0x139ed345152b26f),
  (Fe.mk 0x3851ea31fb6c6d0 0x001588e0c362345 0x1ea9f9770d43b14 0x00dbd6fa126e1f7 0x3924e971d326277 0x2e41958a8412507 0x2bda10aa1c7bd23 0x0b3b3fdf679facc 0x1ff1ae8418c5207,
   Fe.mk 0x02e9eecdbe0fab3 0x349248a1fce9264 0x2c35d22ddc7d1c6 0x2e243b12aee069c 0x266412bc2fd78da 0x299e858bba20bce 0x32fd6defdf8182c 0x21f15326d81a796 0x07c2bfa75e1730a),
  (Fe.mk 0x3bfbad7ddc553f3 0x148c7e044f61d35 0x3940bf49707bd1b 0x3a1d178df1488f3 0x187470b71a0f7d1 0x042b9761a3b0bf6 0x074a9d77b2302f1 0x1cac9dd36cc3ace 0x0f75b638caf3a1b,
   Fe.mk 0x33c566e376a27dc 0x055bfb07917f369 0x005e5ae04513b22 0x3eaa36f4dde0767 0x3e88270ee0a6bbc 0x1c07711f1039c99 0x37d5325fd389e1e 0x1432284e46bef44 0x0a54bc577fb924e),
  (Fe.mk 0x30a977aa7fa9c7e 0x198797d9e656979 0x02371d17e9dc05f 0x16e88ceb1b4e21e 0x3bfdac15793b0ea 0x2c7b3f758ac3ec8 0x07a24fd0ef008ce 0x39fa44ec0d35575 0x1596af2ad2c6ad5,
   Fe.mk 0x3389b31f41f2595 0x1a0af03f43e1ed8 0x305fccb1b49198c 0x18f80b11f78344c 0x1e54a102bf6342d 0x38180a1f498c45b 0x0b7b7498986657a 0x07e2c380be4b721 0x1af4e4b3db0fd7a),
  (Fe.mk 0x0d0cb2550bf97a0 0x0de31f8a093ccbe 0x1cca1752ac9c57d 0x0ea7201a5d3f6f3 0x2ae759fe4e7b1b2 0x2d79543653ff258 0x0c4ac615584b9e3 0x2f9f579815b02ad 0x0fb9aa5ed0c2478,
   Fe.mk 0x1e391e9aec0bcbc 0x0e132ebd05d77aa 0x31a13a29df92aca 0x20a69078b507793 0x1a269dcb1199a86 0x2be4386fce03cc7 0x23b2f0652d1976b 0x19e0a95a20df757 0x0cf2bc8dd495f3a),
  (Fe.mk 0x065582ba3f9cab8 0x35cf79162623e30 0x00a4a1b6db7c526 0x187b91745f77803 0x1a5d9238151b09b 0x26790a8f0834ae5 0x310b69b41d81bc4 0x190033a27b6bd37 0x0b577c64e247a8a,
   Fe.mk 0x161998c8d63860e 0x1896b340f51880b 0x02d12d2ed1b270b 0x3f34b6fba257166 0x0b65d922ce5f2c9 0x2a5203e1c1362ea 0x0ea27d3cb979767 0x12a6f6a2f043017 0x0ca0675dcf852b0),
  (Fe.mk 0x37159abeb832759 0x1f2ef414c78dc98 0x34807437570dbe5 0x10f14f99db396a3 0x3b6aad2b143062c 0x0ab1d237831efdd 0x300ba72c6710f67 0x1b4437df5d79a98 0x0cc835050af20d0,
   Fe.mk 0x0b918e97aceb1b5 0x14da89f2d100db0 0x35760732c39ec4b 0x15b01b98d48803a 0x2bab5c8455b2832 0x0ccd4a88b3ae739 0x02ab13b4a474d5c 0x1ee478b2a8aed65 0x1052ab3bf58b220),
  (Fe.mk 0x0355ca77fe2fe45 0x177688f6fb0fdcf 0x0fc322aeb0aa785 0x145b90d3b1f2344 0x2f84f8a73d430aa 0x30e3e2793d9394a 0x399b21a2bfc2a9f 0x11e56c3a9fbaee3 0x05c9fa19b1a3398,
   Fe.mk 0x20268bdb44c67c6 0x31d6b618acd8e58 0x05d96104f8c85d7 0x3ad1cdaaa349473 0x2e09801911fc006 0x37b8e8ab7a73629 0x0a49c6e809f29fd 0x1289478d770a780 0x001792de767c918),
  (Fe.mk 0x3e33560048fdb4d 0x3db5769bc58daca 0x221f2e79f429f5b 0x1f03ffeb719f5ce 0x1db73330d3acb2b 0x3551a7f16dbe452 0x2e21efeb2a3e817 0x054186085f22e3f 0x1ef86524fb70b60,
   Fe.mk 0x183a404309949fc 0x2acf1cfb334f777 0x0b5f34d40d62059 0x384e22760820013 0x2e7e7ddc2dd7244 0x102322a70503487 0x2f6c13f22287c43 0x1cedb3f368c88fb 0x142bbea4758826a),
  (Fe.mk 0x0d5fa0f38513e0a 0x256c017f9406865 0x3207fc05abc3024 0x04c72b610994216 0x2b338730ed71482 0x3e3f409ac6c44b1 0x2e4bae641d66980 0x289eff22b9b4462 0x07f9fa63cc9cd26,
   Fe.mk 0x189371cbbfe50a0 0x397ba88e030d77e 0x2fce2213c1db83c 0x1e9bd09fbfaad9b 0x33ce9c1f820af9e 0x3211752f332f427 0x22624c4350b8211 0x1af406d9b698924 0x0fda154bd8fad5a),
  (Fe.mk 0x2c9f621cd92910d 0x326bedd38b3f828 0x1aa2cdde5fd1c49 0x3ec5b8140f444d6 0x144d669e9249a2c 0x14f66cdb2ff4af0 0x0e1c1d0eda2c301 0x3fc04067b1b9acd 0x14d456360088593,
   Fe.mk 0x0e1cee214194edc 0x1fb6b0d72c66884 0x0d90a4b75707f8d 0x1a440832f51616d 0x07ae3f9bef058aa 0x364c57214687c4c 0x3314191bcc72756 0x328edd6d3c4ab81 0x15b25eb03fe8d4b),
  (Fe.mk 0x120c13083250124 0x01edfbefe91b3c5 0x0959a4ede20db5d 0x2caaa8772d9bf6d 0x09168e0bdf16ec4 0x256fb1bc0863c54 0x041d1ec024a5149 0x14255caf4820fe2 0x157f1f02a6f578d,
   Fe.mk 0x381fb443a3dd057 0x1d15570621425e3 0x3997b366a7810c1 0x07eede1d52ad597 0x353379d5822156a 0x2998e210c5d526f 0x2d2d8215afab09d 0x3dbe128028c0c2c 0x1ec7220820fdaec),
  (Fe.mk 0x312e8fe9ec2e06f 0x23a43d7d4259d66 0x2e2113e15101281 0x0d37f8ec1776108 0x2518b18e163396b 0x24b380fb0b961fb 0x23b2e30d34dae80 0x1b517591190ab73 0x0b097313f170c2a,
   Fe.mk 0x0d561d35de32fe7 0x3d20af49a50c675 0x0efc694475e37c5 0x00487d4f66e688e 0x37026b3aaf8264c 0x384a59b2a9491d8 0x32494bc98740197 0x12b2f631c5b653b 0x04a8f007403c98b),
  (Fe.mk 0x1f457096326b11d 0x174b548f6c6171a 0x06440052094df34 0x0b4217cbce23348 0x22d1a2c9bab81d4 0x316fe1b44fd1ba3 0x2a5ba177c2e2d0b 0x2a205b5f459bc45 0x013f925bfbbe527,
   Fe.mk 0x07bacc9b75f5141 0x38c40e71040c370 0x3097610b4e68a63 0x1cb94fa3673eb4b 0x2affbb4c4bfcf3a 0x37b35a9c14e3e1f 0x395611f886186cb 0x3e5bb46d4f04066 0x1ae4b1c5937ef76),
  (Fe.mk 0x30a508c6969ff57 0x30a4388fba106a9 0x2c4af110ea52453 0x0fdfaf691b686a9 0x171d725d919dfef 0x1aa54e9405ddd2b 0x30a7d4652e2e4f5 0x2dfb2dd03343c93 0x08ae1d0871e3f27,
   Fe.mk 0x34da5f4067cd9b8 0x0b742265f1b4f2a 0x1d726641662f37e 0x0375d65b578c3b0 0x2d1f5081b207bb1 0x3b1f91f323da97d 0x1c93f03eafc9cd7 0x36f9de706c595f9 0x1aa237cfe338c70),
  (Fe.mk 0x121ba1b40c14a18 0x1f62576a5ede2d6 0x36a844a5701d00d 0x133ae7e87fd5a5a 0x30646be33876721 0x17376defeb012c6 0x0022b2bc2e1b2eb 0x0296dcdc8f12cc2 0x0f7d03a45c85a26,
   Fe.mk 0x1291efc627fad25 0x1f1c0dc3e931226 0x30573af9eba72d1 0x3dc153bcd62ef1f 0x348f1f50f71d1e0 0x2122153f099bc7d 0x274a45de08d43da 0x0ebd9d77054aec7 0x003b09e371e429a),
  (Fe.mk 0x2428f9bf8be3b16 0x318a8234f99797f 0x05aa1bbc004efa0 0x284d77672149f83 0x30792330ad8a154 0x1a4c11e4e761490 0x1d6a1f5eb2ce291 0x0cd22b412d971f4 0x05afd7a1cb9c46e,
   Fe.mk 0x06015b531a11639 0x31fd95f956eeffd 0x0fac9960ed6080f 0x21d83e23aae25ce 0x2849bbb4df311b1 0x03097dcedc6382e 0x320e770388d7eee 0x231c19fd19bab88 0x02b2dc2a604b87c),
  (Fe.mk 0x1616887a140c507 0x18fbd25b1b1dc06 0x14958a2acd3b0bc 0x34fcb79687ad5f3 0x3360f48ddca9e7b 0x18b2ab3d9f4a9d1 0x0372eac14b4c847 0x296e4656541ca58 0x0e8d43fc9e61d35,
   Fe.mk 0x2367e633f95778b 0x2158fdc69515b7f 0x38b847e913db5a3 0x0fc0d7ed0d14d8c 0x28cba06e0d2e34b 0x1f264c95061f71c 0x0b3bea74e9bc71f 0x34477ae1d221cfc 0x04d7bed82c197e4),
  (Fe.mk 0x062bda273a95931 0x321eb97f1657a7f 0x340216158b617c4 0x18c45d7785988ea 0x287f759b450b68f 0x05d7189f4e41eea 0x33a5914a0841285 0x093ba666b1f096c 0x13148ccabcfae0f,
   Fe.mk 0x3c8b626e5fd696c 0x28198be905152d9 0x3a1f809c2e57ab9 0x30d713000738f61 0x2ae86eb8d1487c3 0x2df69a069f0916a 0x0f9e81714420616 0x0d4ccb6c145c2c0 0x1ff6b8853141045),
  (Fe.mk 0x31903f008ae9cf4 0x2c8885654cff3c8 0x10fe4e2538d2fd1 0x3fabca4f6d937aa 0x12afbddbaa0ca7d 0x15fcfce733ce031 0x047353ac3ecfa15 0x1c2b71b7c682c57 0x0f38b2a91b15bbd,
   Fe.mk 0x01d14a4e9898030 0x2f45c0e42952dcd 0x287bf896b39bfab 0x18c23e54c62b2d9 0x39d1b0deed8d025 0x20fd8e25edfc77e 0x38192438069d184 0x2bf15ff0aa29b27 0x1f9d10b4fc74254),
  (Fe.mk 0x2ac1280531eaef4 0x2b480b36714b97f 0x340b255d6c9f371 0x252ee563b09da9f 0x3189722e9ddd3ef 0x146e5e81fe37957 0x0d025dddb1d0c8a 0x0e294e3a021f3ea 0x184e37d9ccd1a85,
   Fe.mk 0x2283df683ba1634 0x3022c58cdc321e3 0x2c4981371665a3c 0x251a8042377edd2 0x182f5a21b567632 0x0eba8c42d57398b 0x3e3c967b39bff88 0x0f064a249267324 0x049f0ff4d5fe949),
  (Fe.mk 0x3d6821604b9ca33 0x010ee30ca4bac31 0x0c0dac63681c4bf 0x0d9642524b06422 0x2e7f40e09307f47 0x1d4bc307f337b0e 0x15264cf74cc5c01 0x3b7a426b8d9a807 0x1f6fe38df1008ed,
   Fe.mk 0x0da80d8b64c0af6 0x2c72671ea49886c 0x102a74053c60267 0x243f972ba6a6599 0x0e5ffd28c0e0bed 0x3d3f551a9d69729 0x2d8de8ffd7c751d 0x0b3223a19c41166 0x0109ca87ee3b3fa),
  (Fe.mk 0x0a1b462b5f89c7d 0x079cb1e82f35cdd 0x36cfae8274bd071 0x16a796dc5a4222a 0x0212fd78a5c96b8 0x07c516ad40088ba 0x2e04e8e24be9279 0x04c613f4bb6bdb1 0x0bf8c76b3421fe2,
   Fe.mk 0x2c3aafd2a73444d 0x130c0cbb1b25053 0x01520a8b746d724 0x321b3ac7699cb45 0x0e2e2e26b03f1a3 0x38bb07707ab38bb 0x12b91401882493c 0x0c5d4fd4b0c2d0c 0x0cb8976da9bc704),
  (Fe.mk 0x20b4665484cad94 0x17e2fd19b34a363 0x238731c99d11154 0x314d414b5b50e1b 0x2a352a7736beed1 0x3174fbff664935c 0x1b1358a337353b2 0x0fe4f3b0a648bdd 0x06ee15387454bb3,
   Fe.mk 0x03699b97f67cdfb 0x03f6c094df3d567 0x16f6ed1e978b70a 0x2116ff0255345ed 0x0402c3b9c36da2c 0x2c6615389f26c93 0x38fe2e0a5e08e94 0x0f2dbcad1b35efe 0x0ebfbf61cab31d6),
  (Fe.mk 0x39f6d41ba55ccf7 0x07776034fb39532 0x0cf4d4d3da68c1a 0x1d3497d039b9e65 0x22fc8fa6f257053 0x0bc7666d38d72f1 0x14a266ec81ef57e 0x07cad58df052820 0x0543ea24e322c85,
   Fe.mk 0x2be8eae6ca7a6e3 0x1e907e3eafcc4db 0x17b14362615accd 0x23a5bb84b629f56 0x3ca0e65d519c43c 0x3cba852ec247f88 0x25955fa1754db98 0x309fb594edc78bf 0x03f14f91b2a90cf),
  (Fe.mk 0x2e7399d7b0fe34c 0x159ea27be0c8da4 0x235d494a984cf16 0x0b28d3cc4f03aaf 0x3d5f938c9984c8c 0x084ee214845f557 0x27dd7b84194666f 0x1e23bae2a531c48 0x1855f5cabb7ddab,
   Fe.mk 0x29675aaf247f406 0x09da37c52c45f46 0x0f1ba6b4f0da9ce 0x3ba32718a8ad9a5 0x171a55b937d1fb7 0x175e0028bfccf30 0x0a9e2015c1ea80b 0x38b21ace8924aba 0x05374b0409f5eff),
  (Fe.mk 0x301509b1cdea702 0x22c7facfa0506ca 0x3435feb3704eb8d 0x05ca19de3454caf 0x04eb42c934afadd 0x3e1861f1bfbb198 0x24510769a7e55c4 0x1ac8188e42de95d 0x0a03b114c468994,
   Fe.mk 0x0d7f3f000a22cc4 0x183a2243ce46c3b 0x201d879864090dc 0x02a209985c08bdd 0x2d5c1914374d1df 0x0d6aa58c18109b1 0x3e482ddb2bac26e 0x01fbe848dcc0620 0x1e05b6d477284ec),
  (Fe.mk 0x038379a652e1b39 0x000505c8c6a8c72 0x2cf75532bdef411 0x281f49a3639ad32 0x114dd9f85fa0a6f 0x1c8d9947a03d9aa 0x1a2f7fc87dfd7aa 0x373259743324abd 0x12d4e2f8704a395,
   Fe.mk 0x3aa71b4adf8da2b 0x1cb5b847af0e47c 0x23deaf041820086 0x34e93204cde0805 0x1749f5bf2e890d1 0x13516e4d87b18e3 0x374a8f3cb9707ee 0x22256d34dee5910 0x12080012cf7dd47),
  (Fe.mk 0x334b472e501c90d 0x3aaa1435ca9099a 0x00e59db7f969a57 0x328070ced51712e 0x2dcae2f89c06d2a 0x392868f197e3006 0x32876cd978cc898 0x027f3edb91f2f20 0x1151b4edac48b52,
   Fe.mk 0x2680aa608e6b2c8 0x1f3e6459e6a2c62 0x061d5b4cb8b6610 0x30a1857e791df20 0x14691ca6bf88c36 0x1505a4596380557 0x38c529ddc5053ca 0x317a064d8a05aa3 0x040a6ede23b9be3),
  (Fe.mk 0x33ebcd07850a323 0x170c4053b61c1b7 0x0b4c98cdf23e60f 0x198bb9c8af6bb85 0x006d6b9e01ac68d 0x25bba48d4d5fcfa 0x168e81f8abd25a7 0x1bcf58f7beb5b58 0x05da0adc8a9e8c1,
   Fe.mk 0x3467137e4606081 0x1ec061e5d4976e6 0x1e9b68b2ac0eddf 0x256ccf2d92a7b6a 0x21be9259c06122e 0x05f3650d1ccdb17 0x3adc3c3bef18d68 0x02fbc0fb67b648c 0x0876627155ce41d),
  (Fe.mk 0x1052fdfd6f82acb 0x1b62117e13a3a8c 0x33c2ed1e118f0fb 0x128873813587cc9 0x28ee7b588d30eb2 0x0bd9f36d1781bdd 0x32be62dd660f57e 0x3386ed54920b731 0x0c090b463539706,
   Fe.mk 0x2e0b7d5ed433973 0x0e32801ec0f356e 0x3ae1fa7a6c917ff 0x01ff3ae0ac57108 0x1f1bb55b9380f3a 0x3b961724fadefd9 0x284e39626ab55f2 0x0605b49de0c4a38 0x03156a177d86cd1),
  (Fe.mk 0x2ec6c3ecf6cf4e9 0x30dc9a03626cfd6 0x034881406c2ad7d 0x23015020e7e9b00 0x1ab0b4f1235be83 0x2e82b3709df2964 0x1e9ab5cb52f3c16 0x3261d5ae6dc9b06 0x023dd7d2ef65578,
   Fe.mk 0x11543f276bb7bad 0x2404ecc6b6a57c5 0x3004ca631c62a2c 0x390e5aaa3c18d3c 0x24e33061dcda37f 0x2e19c722fe45a1e 0x2dbfc0138077a08 0x30cc28dc85cdd10 0x021932e538e9148),
  (Fe.mk 0x2a20c51373b8575 0x3f29f34ae0f1107 0x387038593e0ce9b 0x14c376e60702b07 0x167cf743bf05191 0x0077b73aa73b471 0x23bf9ff0a3a0a5c 0x0642e4c3af07e9f 0x1d8e82defda525a,
   Fe.mk 0x35edfd7d392e293 0x254b8b5dd00cacf 0x25f822d2ac6c8f3 0x3dcc3ac16623aa7 0x167013434385028 0x070f39b271fec69 0x2e2a6c955583469 0x2bb03b3d2d1576f 0x0a3bde86bd16a38),
  (Fe.mk 0x296475d110278d6 0x1b4006d0f329df8 0x0b912334cbfcf8d 0x0e512c7091f3975 0x1bca08855cc80de 0x2a631ef5f2bdb2b 0x3de1b41ff9a8de8 0x0c2410c3499e037 0x080f24a5dc8ac97,
   Fe.mk 0x2a111e516553967 0x281a857cf43adfe 0x3346e763da10fa2 0x33028e4db536a20 0x3f1853640156507 0x03bca123c9d6b63 0x398ee740eeafe3d 0x30bf42ec9473249 0x1b0e452f289b7ac),
  (Fe.mk 0x3f4e0101e493476 0x3e1a67c0faed435 0x3456c368c5a62eb 0x0ebd7246ccc6261 0x1dd1804e9749906 0x011c239d6a7ee4b 0x022e7890315061b 0x36992125f554623 0x1387c5e32d8dc74,
   Fe.mk 0x2a3d744db350853 0x0e676a6a0129301 0x100af79ee9be75f 0x24ca593380dfe48 0x0c18f22b2d650b3 0x0d45b049de38d56 0x0f134abedf342ac 0x08a30c92a43e8c3 0x030ecb6a06a0a9f),
  (Fe.mk 0x3bb21102fdf71f3 0x0d7699e3d242224 0x1481fc1243cabb5 0x35c4213238c0817 0x040d8458e784ed4 0x1524aa9e863ac04 0x05c30c067eda89e 0x07b2dc0d12e5623 0x17699faa6df5168,
   Fe.mk 0x0fca7a7244a8782 0x0a42c9c1a79dcee 0x30f765627aaab34 0x1cb7ea542e8167d 0x0056146e469d56a 0x0417ce5aeb87f3d 0x2e417d52867a175 0x177c08ea1dbe8f8 0x06bb1aae417439f),
  (Fe.mk 0x21580678dc93ee5 0x0c7895359d69121 0x1067da59f18da43 0x12ea2855c180926 0x2318a5dff14b4ae 0x32d0465afcd7204 0x3faae3d21b5aa5f 0x1e892657d292b25 0x0f7aa39f4a1b6f9,
   Fe.mk 0x0d54fc7b70a96b4 0x1a732e49cbce24e 0x0855238448ad588 0x2b5bdfce1c82725 0x2b7939dd1955a02 0x29b849f1c30a917 0x22a91fee5666e2f 0x212a31812481051 0x1aecb0aaa709e11),
  (Fe.mk 0x1803281dfcac595 0x0ccca9ef4b88146 0x25b0eb6c11d0790 0x0f5aaccc4d06828 0x316a7549ceac44f 0x128f716f7442678 0x0ad62e8dc24dedb 0x1e6c7641dea324a 0x197185789134609,
   Fe.mk 0x3b603cad96cf3f7 0x228ae557834a562 0x39d55b5ed9ddea4 0x31b12bbe5161d62 0x03a39e2001a797e 0x0a92f83e90bb000 0x0cbf2e45771660d 0x276e02bf20b5297 0x188d54adff2416f),
  (Fe.mk 0x2c6ff39268725d5 0x1aa96d9dcd51eba 0x30b7c7b8f2627c0 0x37a7e43976530a5 0x106972abbd6b6ad 0x0551df1fc9718d5 0x128a35a13867eb7 0x0cf3a33279ba43c 0x140dd603dffb801,
   Fe.mk 0x20dd4ac6cca3121 0x2336f61a5ba4e40 0x0d0a054c350db06 0x17ffff29f4df5c7 0x1d1d7a0158cdbe2 0x3a3fb200101c56d 0x2b984f4b9ac4262 0x3c5bc859c621f58 0x186344d4498cb48),
  (Fe.mk 0x37bf2e516a2cce1 0x3addb83410aa3f4 0x3111570f6900522 0x3eb6e1e2f453668 0x23b5ea1691fc8ec 0x1a769f9df5d5862 0x185751de5a197d6 0x13123599a84dd65 0x1b8d54a10001b2d,
   Fe.mk 0x355eb3413de7849 0x297f1c46800f67d 0x232975e9deadaf3 0x3a19dad40282c95 0x09f8abc9ab96e29 0x31c73d564cb85af 0x3e7bcef3bfccefb 0x3c5fca4483f81ce 0x023b81fdd8c50a7),
  (Fe.mk 0x22c4128a182d1ad 0x05e5b88245b1159 0x0272ba681647775 0x3eae4b217069dc1 0x3aefb2e07fac8b0 0x2186ccb481eacb7 0x2ed145c73530a07 0x292758f6fb59622 0x0bd547bcdca0a53,
   Fe.mk 0x3c1382f87056b51 0x247b6c4c3e644a9 0x1e46d3805b42c3d 0x3aff4c6a657df1f 0x0cd3fb8aa456101 0x3ac5ef387bf48ad 0x2c0c32fe391df79 0x3bbd2d353031985 0x11219f023be711b)
]

/-- Projective point lookup into `comb8TableFe`. -/
def comb8Pt (idx : Nat) : ProjPoint :=
  match comb8TableFe[idx]? with
  | some (fx, fy) => ⟨fx.toNat, fy.toNat, 1⟩
  | none => projInf

private def comb8PtFast (idx : Nat) : ProjPoint :=
  match comb8TableFe[idx]? with
  | some (fx, fy) => ⟨feToNatFast fx, feToNatFast fy, 1⟩
  | none => projInf

private theorem comb8PtFast_eq (idx : Nat) : comb8PtFast idx = comb8Pt idx := by
  unfold comb8PtFast comb8Pt
  cases comb8TableFe[idx]? with
  | none => rfl
  | some p => simp only [feToNatFast_eq]

/-- Lowest set bit index `j ∈ 0..6` for any `idx ∈ 1..127`. -/
def ctz7 (idx : Nat) : Nat :=
  if idx % 2 == 1 then 0
  else if (idx / 2) % 2 == 1 then 1
  else if (idx / 4) % 2 == 1 then 2
  else if (idx / 8) % 2 == 1 then 3
  else if (idx / 16) % 2 == 1 then 4
  else if (idx / 32) % 2 == 1 then 5
  else 6

theorem ctz7_spec (idx : Nat) (hlo : 1 ≤ idx) (hhi : idx < 128) :
    ctz7 idx < 7 ∧ (idx / 2 ^ ctz7 idx) % 2 = 1 ∧ 2 ^ ctz7 idx ≤ idx := by
  unfold ctz7
  split <;> try (rename_i h; simp only [beq_iff_eq] at h; omega)
  split <;> try (rename_i h; simp only [beq_iff_eq] at h; omega)
  split <;> try (rename_i h; simp only [beq_iff_eq] at h; omega)
  split <;> try (rename_i h; simp only [beq_iff_eq] at h; omega)
  split <;> try (rename_i h; simp only [beq_iff_eq] at h; omega)
  split <;> try (rename_i h; simp only [beq_iff_eq] at h; omega)
  simp_all [beq_iff_eq]
  omega

/-- Verify all 7 doubled basis points `2 * T_j = rcbDbl T_j` and lie on NIST P-521. -/
private def checkComb8TwoT : Bool :=
  (List.range 7).all fun j =>
    let (tx, ty) := comb8TwoT j
    projEqP P_HEX (rcbDblP P_HEX (comb8BasisPt j)) ⟨tx, ty, 1⟩ && onCurveP P_HEX tx ty

private theorem checkComb8TwoT_ok : checkComb8TwoT = true := rfl

theorem comb8_twoT_exact (j : Nat) (hj : j < 7) :
    projEq (rcbDbl (comb8BasisPt j)) ⟨(comb8TwoT j).1, (comb8TwoT j).2, 1⟩ = true ∧
    onCurve (comb8TwoT j).1 (comb8TwoT j).2 = true := by
  have hall := List.all_eq_true.mp checkComb8TwoT_ok j (List.mem_range.mpr hj)
  dsimp only at hall
  rw [projEqP_eq, rcbDblP_eq, onCurveP_eq] at hall
  exact (Bool.and_eq_true _ _).mp hall

/-- Exact base entry `T_7 - T_6 - T_5 - T_4 - T_3 - T_2 - T_1 - T_0` via `rcbAddMixed`. -/
def comb8Base0 : ProjPoint :=
  let p := comb8BasisPt 7
  let p := rcbAddMixed p t6X (fNeg t6Y)
  let p := rcbAddMixed p t5X (fNeg t5Y)
  let p := rcbAddMixed p t4X (fNeg t4Y)
  let p := rcbAddMixed p t3X (fNeg t3Y)
  let p := rcbAddMixed p t2X (fNeg t2Y)
  let p := rcbAddMixed p t1X (fNeg t1Y)
  rcbAddMixed p GX (fNeg GY)

private def comb8Base0Fast : ProjPoint :=
  let p := comb8BasisPt 7
  let p := rcbAddMixedP P_HEX p t6X (fNegP P_HEX t6Y)
  let p := rcbAddMixedP P_HEX p t5X (fNegP P_HEX t5Y)
  let p := rcbAddMixedP P_HEX p t4X (fNegP P_HEX t4Y)
  let p := rcbAddMixedP P_HEX p t3X (fNegP P_HEX t3Y)
  let p := rcbAddMixedP P_HEX p t2X (fNegP P_HEX t2Y)
  let p := rcbAddMixedP P_HEX p t1X (fNegP P_HEX t1Y)
  rcbAddMixedP P_HEX p GX (fNegP P_HEX GY)

private theorem comb8Base0Fast_eq : comb8Base0Fast = comb8Base0 := by
  unfold comb8Base0Fast comb8Base0
  simp only [rcbAddMixedP_eq, fNegP_eq]

private theorem comb8_entry_0_ok : projEqP P_HEX comb8Base0Fast (comb8PtFast 0) = true := rfl

/-- Theorem: `comb8[0] = T_7 - T_6 - T_5 - T_4 - T_3 - T_2 - T_1 - T_0`. -/
theorem comb8_entry_0_exact : projEq comb8Base0 (comb8Pt 0) = true := by
  have h := comb8_entry_0_ok
  rwa [projEqP_eq, comb8Base0Fast_eq, comb8PtFast_eq] at h

set_option maxRecDepth 2048 in
/-- Theorem: `comb8TableFe` has exactly 128 entries. -/
theorem comb8TableFe_length : comb8TableFe.length = 128 := rfl

private def checkComb8CanonicalAndCurve : Bool :=
  comb8TableFe.all fun (fx, fy) =>
    feIsCanonicalFast fx && feIsCanonicalFast fy &&
    onCurveP P_HEX (feToNatFast fx) (feToNatFast fy)

set_option maxRecDepth 2048 in
private theorem checkComb8CanonicalAndCurve_ok : checkComb8CanonicalAndCurve = true := rfl

/-- Theorem: Every entry of `comb8TableFe` has canonical 9x58 limbs (`< P`). -/
theorem comb8TableFe_canonical : ∀ p ∈ comb8TableFe, p.1.Canonical ∧ p.2.Canonical := by
  intro p hp
  have h := List.all_eq_true.mp checkComb8CanonicalAndCurve_ok p hp
  simp only [Bool.and_eq_true] at h
  exact ⟨feIsCanonicalFast_sound p.1 h.1.1, feIsCanonicalFast_sound p.2 h.1.2⟩

/-- Theorem: Every entry of `comb8TableFe` lies on NIST P-521. -/
theorem comb8TableFe_onCurve : ∀ p ∈ comb8TableFe, onCurve p.1.toNat p.2.toNat = true := by
  intro p hp
  have h := List.all_eq_true.mp checkComb8CanonicalAndCurve_ok p hp
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  rwa [onCurveP_eq, feToNatFast_eq, feToNatFast_eq] at hc

private def checkComb8Steps : Bool :=
  (List.range 127).all fun k =>
    let idx := k + 1
    let j := ctz7 idx
    let (tx, ty) := comb8TwoT j
    projEqP P_HEX (rcbAddMixedP P_HEX (comb8PtFast (idx - 2 ^ j)) tx ty) (comb8PtFast idx)

set_option maxRecDepth 2048 in
private theorem checkComb8Steps_ok : checkComb8Steps = true := rfl

/-- Theorem: Bit-flip recurrence for all 127 remaining comb entries `idx ∈ 1..127`:
    letting `j = ctz7 idx`, `comb8[idx] = comb8[idx - 2^j] + 2 * T_j`.
    Together with `comb8_entry_0_exact`, `comb8_twoT_exact`, and `comb8_basis_exact`,
    this proves every entry `comb8[idx]` equals `T_7 + sum_{j=0}^6 (± T_j)`. -/
theorem comb8_entry_step_exact (idx : Nat) (hlo : 1 ≤ idx) (hhi : idx < 128) :
    let j := ctz7 idx
    projEq (rcbAddMixed (comb8Pt (idx - 2 ^ j)) (comb8TwoT j).1 (comb8TwoT j).2) (comb8Pt idx) = true := by
  dsimp only
  have hmem : idx - 1 ∈ List.range 127 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkComb8Steps_ok (idx - 1) hmem
  have hidx : idx - 1 + 1 = idx := by omega
  dsimp only at h
  rw [hidx, projEqP_eq, rcbAddMixedP_eq, comb8PtFast_eq, comb8PtFast_eq] at h
  exact h

/-! ### Part 5: 32 kernel-verified odd multiples of `G` (`preG[i] = (2*i + 1) * G`, `i = 0..31`) -/

/-- Theorem: `⟨twoGX, twoGY, 1⟩ = 2 * G` and lies on NIST P-521. -/
theorem twoG_exact :
    projEq (rcbDbl ⟨GX, GY, 1⟩) ⟨twoGX, twoGY, 1⟩ = true ∧ onCurve twoGX twoGY = true :=
  comb8_twoT_exact 0 (by omega)

/-- All 32 precomputed affine odd multiples of `G`: `preG[i] = (2*i + 1) * G` for `i = 0..31`. -/
def preGTableFe : List (Fe × Fe) := [
  (Fe.mk 0x17e7e31c2e5bd66 0x22cf0615a90a6fe 0x0127a2ffa8de334 0x1dfbf9d64a3f877 0x06b4d3dbaa14b5e 0x14fed487e0a2bd8 0x15b4429c6481390 0x3a73678fb2d988e 0x0c6858e06b70404,
   Fe.mk 0x0be94769fd16650 0x31c21a89cb09022 0x39013fad0761353 0x2657bd099031542 0x3273e662c97ee72 0x1e6d11a05ebef45 0x3d1bd998f544495 0x3001172297ed0b1 0x11839296a789a3b),
  (Fe.mk 0x1919d2ede37ad7d 0x124218b0cba8169 0x3d16b59fe21baeb 0x128e920c814769a 0x12d7a8dd1ad3f16 0x08f66ae796b5e84 0x159479b52a6e5b1 0x065776475a992d6 0x1a73d352443de29,
   Fe.mk 0x3588ca1ee86c0e5 0x1726f24e9641097 0x0ed1dec3c70cf10 0x33e3715d6c0b56b 0x3a355ceec2e2dd4 0x2a740c5f4be2ac7 0x3814f2f1557fa82 0x377665e7e1b1b2a 0x13e9b03b97dfa62),
  (Fe.mk 0x1ab5096ec8f3078 0x1f879b624c5ce35 0x3eaf137e79a329d 0x1b578c0508dc44b 0x0f177ace4383c0c 0x14fc34933c0f6ae 0x0eb0bf7a596efdb 0x0cb1cf6f0ce4701 0x0652bf3c52927a4,
   Fe.mk 0x33cc3e8deb090cb 0x001c95cd53dfe05 0x00211cf5ff79d1f 0x3241cb3cdd0c455 0x1a0347087bb6897 0x1cb80147b7605f2 0x0112911cd8fe8e8 0x35bb228adcc452a 0x15be6ef1bdd6601),
  (Fe.mk 0x1cead882816ecd4 0x14fd43f70986680 0x1f30dce3bbc46f9 0x02aff1a6363269b 0x2f7114c5d8c308d 0x1520c8a3c0634b0 0x073a0c5f22e0e8f 0x18d1bbad97f682c 0x056d5d1d99d5b7f,
   Fe.mk 0x06b8bc90525251b 0x19c4a9777bf1ed7 0x234591ce1a5f9e7 0x24f37b278ae548e 0x226cbde556bd0f2 0x2093c375c76f662 0x168478b5c582d02 0x284434760c5e8e7 0x03d2d1b7d9baaa2),
  (Fe.mk 0x345627967cbe207 0x02eaf61734a1987 0x16df725a318f4f5 0x0e584d368d7cf15 0x1b8c6b6657429e1 0x221d1a64b12ac51 0x16d488ed34541b9 0x0609a8bd6fc55c5 0x1585389e359e1e2,
   Fe.mk 0x2a0ea86b9ad2a4e 0x30aba4a2203cd0e 0x2ecf4abfd87d736 0x1d5815eb2103fd5 0x23ddb446e0d69e5 0x3873aedb2096e89 0x2e938e3088a654e 0x3ce7c2d5555e89e 0x02a2e618c9a8aed),
  (Fe.mk 0x0c0e02dda0cdb9a 0x30093e9326a40bb 0x1aebe3191085015 0x0cc998f686f466c 0x0f2991652f3dbc5 0x305e12550fbcb15 0x0315cfed5dc7ed7 0x3fd51bc68e55ced 0x08a75841259fded,
   Fe.mk 0x0874f92ce48c808 0x32038fd2066d756 0x331914a95336dca 0x03a2d0a92ace248 0x0e0b9b82b1bc8a9 0x02f4124fb4ba575 0x0fb2293add56621 0x0a6127432a1dc15 0x096fb303fcbba21),
  (Fe.mk 0x087848d32fbcda7 0x30ec02ace3bfe06 0x25e79ab88ee94be 0x02380f265a8d542 0x2af5b866132c459 0x06d308e13bb74af 0x24861a93f736cde 0x2b6735e1974ad24 0x07e3e98f984c396,
   Fe.mk 0x11a01fb022a71c9 0x27aabe445fa7dca 0x1d351cbfbbc3619 0x160e2f1d8fc9b7f 0x25c1e212ac1bd5d 0x3550871a71e99eb 0x2d5a08ced50a386 0x3b6a468649b6a8f 0x108ee58eb6d781f),
  (Fe.mk 0x1afe337bcb8db55 0x365a6078fe4af7a 0x3d1c8fc0331d9b8 0x09f6f403ff9e1d6 0x2df128e11b91cce 0x1028214b5a5ed4c 0x14300fb8fbcc30b 0x197c105563f151b 0x06b6ad89abcb924,
   Fe.mk 0x2343480a1475465 0x36433111aaf7655 0x22232c96c99246f 0x322651c2a008523 0x197485ed57e9062 0x2b4832e92d8841a 0x2dbf63df0496a9b 0x075a9f399348ccf 0x1b468da27157139),
  (Fe.mk 0x2f817a853110ae0 0x0c10abc3469041d 0x399b5681380ff8c 0x399d3f80a1f7d39 0x269250858760a69 0x3e8aced3599493c 0x23906a99ee9e269 0x3684e82e1d19164 0x1b00ddb707f130e,
   Fe.mk 0x1b9cb7c70e64647 0x0156530add57d4d 0x357f16adf420e69 0x13bdb742fc34bd9 0x322a1323df9da56 0x1a6442a635a2b0a 0x1dd106b799534cf 0x1db6f04475392bb 0x085683f1d7db165),
  (Fe.mk 0x0ff0b2418d6a19b 0x3d0c79c96ef791e 0x157d7a45970dfec 0x258d899a59e48c9 0x33790e7f1fa3b30 0x177d51fbffc2b36 0x21a07245b77e075 0x0d21f03e5230b56 0x0998dcce486419c,
   Fe.mk 0x1091a695bfd0575 0x13627aa7eff912a 0x39991631c377f5a 0x0ffcbae33e6c3b0 0x36545772773ad96 0x2def3d2b3143bb8 0x1b245d67d28aee2 0x3b5730e50925d4d 0x137d5da0626a021),
  (Fe.mk 0x2ef399693c8c9ed 0x32480e4e91b4b50 0x3eaed827d75b37a 0x2b9358a8c276525 0x19c467fa946257e 0x3b457a606548f9d 0x2d3b10268bb98c2 0x34becf321542167 0x1a1cbb2c11a742b,
   Fe.mk 0x20bc43c9cba4df5 0x2c3c5d92732d879 0x3a372c63eec57c9 0x14f6920ca56fad0 0x36bafa7f7df741a 0x1464f9b06028a5b 0x00ce62e83c0059c 0x0f520b04b69f179 0x11a209d7d4f8eeb),
  (Fe.mk 0x1c6a5ece2af535c 0x07c6b09ab9601a8 0x38e9a5ec53e207e 0x3f26bd6c2bfa78f 0x10cdd45101f6f83 0x217eca0924348d3 0x147b8eee7a39ba7 0x24ddb6c72b3b17d 0x1ae0b275d729015,
   Fe.mk 0x015c3536fa0d000 0x2d1142a348e15b6 0x327bb07dd0c2213 0x187ba5ff3d0f09e 0x044c2dc0e108433 0x034160cad0c591e 0x28471c7d759ff89 0x0e019a28a163f01 0x0f2c97a825e5385),
  (Fe.mk 0x38c2460bf70ace0 0x383ac70974fec4f 0x3e2aa648ff27e41 0x245f0dbb9355ba1 0x05499994aa91856 0x06c41ec471dcb23 0x1ff9d2007310265 0x060d28d61d29bd7 0x154e84c6d5c5a9a,
   Fe.mk 0x325bce404c78230 0x38a9519cb9adb50 0x370a6a5972f5eed 0x0d5cbef06834788 0x0151666a6dee354 0x008a831fd9b0a22 0x360d3f15a923eb0 0x11ceb88a8a3e02e 0x0cd0fdce9171910),
  (Fe.mk 0x17643017002d68b 0x1581124bb115a0d 0x3aeda0d3163cb21 0x0f69c67520d44d4 0x3e135854d80b212 0x393e18b0cfcd461 0x1e646f8739535d0 0x2da9d8a9353ae22 0x160373edf8218f9,
   Fe.mk 0x3e6aeca5d90b740 0x3ff9c27516b2cfc 0x34f4a8bb572e463 0x07b64baf1504ee1 0x21a1b22011efa49 0x3d4b0eed295bde3 0x06a3fa9fd193c5c 0x38717960a1006b0 0x0f1597050014dcf),
  (Fe.mk 0x03927618eda25dc 0x361657547db658b 0x2b8e847ffb9ef33 0x01a1db5ca45000e 0x37664a1305ca9bc 0x218997b0a2fbce3 0x1a085ff9f45131e 0x0a1f6cf07eff2d9 0x174c644d6c94b68,
   Fe.mk 0x07bbbc4821a0c30 0x2649f09baefef46 0x332d706d303f067 0x254b383642d4309 0x395ad34b7be0e21 0x2d9107f2d73d7ad 0x37b7820233ef8fc 0x279a016b3256d06 0x11af3a7c2f87f41),
  (Fe.mk 0x257d0e0c16a8803 0x3ed792238920488 0x01ac09cd6b220dc 0x2a4132750a7f053 0x0a5e7726cd65543 0x1f0a9985c982a0f 0x307b7db57458965 0x1985401a96336dc 0x0d8e9920cf30f0c,
   Fe.mk 0x24677c739792d19 0x2f65f1ed50c62b2 0x068cae4cc263aa1 0x0c913451e404e6a 0x0bed1aa30f76b8c 0x3c4320182bbedcb 0x0a30ec8b5406328 0x0e61f7c2704e885 0x127b023b5454a66),
  (Fe.mk 0x2a2e1fc649f308d 0x316461acbb44b57 0x19a57aa53ac2a5e 0x1f8addfbc6ba694 0x274236df0abdbea 0x2fa4984fce05086 0x36f58e52086d482 0x1a79a31dbad38f1 0x0284195f0978fb9,
   Fe.mk 0x3e95a3dd3e11c4d 0x3ff5708a2d63cda 0x3216c16deb3a88e 0x32fcf44e2fc02f5 0x1614ac5f2e7656e 0x018f198e78059da 0x056d3a24d513abe 0x18dadede8ef21a4 0x07e43eb08c656dc),
  (Fe.mk 0x01039c9ccd7d718 0x3fd852d77323637 0x218608f6b2cea92 0x213f69d008fb929 0x16f97392bb4806c 0x164f82ff129e02d 0x0ba392a267a642b 0x029e0e62d881a78 0x0ddc30075754963,
   Fe.mk 0x2b1d3ef241e07f4 0x2936d089902934f 0x2522ee69e797deb 0x22f4b1c05097084 0x11a31db509ab117 0x17616f3d189e596 0x30dbbfa510936cb 0x317306e0d0c7c30 0x0c1bd2d07f6ac7f),
  (Fe.mk 0x1ac4d59b557a36f 0x139dab91e009cfc 0x226ee0980df28c6 0x18e8a2158103963 0x2af9d5749bd4457 0x07567908a7b42b9 0x2d5867c35c5d56c 0x2d9c4e79e60d4b7 0x0944f64a6c21832,
   Fe.mk 0x12bf98394fb2a03 0x12f9015a620a58c 0x164995a057c331a 0x091c720fe06e171 0x2b7991305dcbdbc 0x2197e16498c5f69 0x2cb192fe4e6ff21 0x2dd04312e5893c9 0x150b7ee1b02028a),
  (Fe.mk 0x3704119ee33b77c 0x3e8752020ebd9c2 0x3434e5fa31795b4 0x316189a878ab02f 0x2359c6ea7256b0c 0x2d6e41c8e367f58 0x2499029e9661a49 0x181d54990498d5a 0x124a0b8f411fbad,
   Fe.mk 0x0dcdc61228b61a6 0x0b9d2da63902af6 0x32415944e762f21 0x3fae5a096aa8f2b 0x0c690db4818dc59 0x1e585533702c490 0x3d399c68937baa8 0x3738d80aa6901ae 0x01029616edc7335),
  (Fe.mk 0x200ce952624381e 0x3686948b30abda3 0x03ddc8297bfaddf 0x3abd25733393023 0x3864a60c816b931 0x0a26629a16e17c8 0x03082552a523e4b 0x0929d8faff674a2 0x175a140ed79e85e,
   Fe.mk 0x3eb760ec1028ecf 0x375d639fce8fb3a 0x2e551fa28ebdf75 0x047b3cc9f6814a9 0x322c82111b39e0e 0x27b958c88f7a086 0x399be7ab59e580e 0x353b4dbc84d0f28 0x1b09696d71855e2),
  (Fe.mk 0x13e3083224f497e 0x02d8bf7b81f481c 0x0e7a9b3d85ca51f 0x1ebb5f4df768e9d 0x038fea396fc66ad 0x305066be3bc3e51 0x04d8a070678aa2e 0x393fb55408b6415 0x18c0148a165ec58,
   Fe.mk 0x15829067683adbf 0x36e4bddada234a2 0x202b547ce17a94e 0x2621e6c73c64cb5 0x19f1a0bec67fd60 0x07451335e8c0de0 0x23bf242677e91db 0x21a6bafdea0f1ea 0x10abbaa1f099e78),
  (Fe.mk 0x32dec600fc95c1a 0x15181ed9adc3128 0x21ace5703f0fc29 0x1f7e287cb67723a 0x3f197286779189b 0x3051f301ecb7d78 0x2bc0207a58f7f28 0x14ee1e565ae3ffc 0x04969d186aca09e,
   Fe.mk 0x098a7cd000903a9 0x0fd7642cdd593e5 0x1e879be328e1346 0x200bab6ba179bb6 0x3bcdb40a9b8d5b2 0x09c22104d561286 0x09fc7b15862a423 0x211f535ab087cc5 0x1e81ec9b50cd8d3),
  (Fe.mk 0x3da63c9abd59d11 0x1a84c347b2ed9cb 0x35a3a9c4dd660a5 0x282e7a48ab273b9 0x2c71dd0b2381864 0x100cffe25c8cc41 0x35882ce4e4fe271 0x3f57e73d420fb30 0x0afe31f8907048a,
   Fe.mk 0x3065d2f1d90e1d6 0x2905667c419cef4 0x20f478d825e711c 0x02e41260a9baedd 0x276f06497927608 0x24827e23b3a9fcc 0x0ff69a605f07934 0x3fa76d0a432eed5 0x012f95dc8657275),
  (Fe.mk 0x08cb45049efc0ad 0x236ac6b13013283 0x084e2e345fa8725 0x37d4bd8a10a4763 0x111dea9eb6bc2a2 0x392660e7d606e2c 0x2ba0d39d45c347a 0x0755f2e90298eee 0x0a5cb98fa3c0b8c,
   Fe.mk 0x39bf46a2c8884b4 0x18fefec2e22c742 0x32ceebb72bb44b9 0x1550f55d7083043 0x19da8bf835dd977 0x1df96dfac1cb0e7 0x2e151b749ee4678 0x1ee5c5026c06fdc 0x015dc95654090d7),
  (Fe.mk 0x0d916fffbcc9504 0x1a27bc75ef8b76a 0x2e1b1054cbc0fba 0x1abc1ce437c4c86 0x3f9beea26c2edfe 0x0d3fa6e8ee8c5b2 0x05f3ccfdf9f5bde 0x0568809764eda05 0x168395ba51e2784,
   Fe.mk 0x2b9c45edd5c087b 0x02aafb4ea278623 0x36096e3aeba5060 0x1a2eb6d80321270 0x0adeb9b3c97bc2b 0x071203389396c5d 0x13f57952dd878f2 0x09158e7654c650b 0x071cc10f3ca041a),
  (Fe.mk 0x285684cccb69906 0x14f6a7262020598 0x181fba4fe12b081 0x18dc8269e3b4ebd 0x3948100c44e210e 0x1a257edc9fa0bdb 0x0306dff8688be91 0x24fddecf43ff4c4 0x143f6e249195ee6,
   Fe.mk 0x16ddaddd40c7861 0x28f7ef12afb9abf 0x3a9de3b4cf8c040 0x3d40f3ceecc3da9 0x053d10cb14fdf64 0x10b085a4d50dfa0 0x1109877dc73fdde 0x0a9d3158468095d 0x1053e8fcc9618eb),
  (Fe.mk 0x0ad7ccebd470f5e 0x26ad2f6a5ab13a1 0x086b1e0b549a7fe 0x245f2b49f9af85d 0x28e8da1a18cca93 0x27429e7591cb500 0x2daca97cb03e9fd 0x39f12d547905571 0x04b52fc4b6d310c,
   Fe.mk 0x2196cd230a36ef2 0x0e88c01a825ba9e 0x09e345b53586fa0 0x225716821335a58 0x27dbae15510aa85 0x285a82d803ec452 0x1a7b2e619f44311 0x2b884e17a9e41e8 0x03585e54fe81461),
  (Fe.mk 0x075330a4e9a13e2 0x0b23ffe5721140d 0x15bc64b8a520837 0x2ef7a4462cbd9bf 0x3a521b9f84af300 0x39b6fe17bcf1b5d 0x325ffa5a8defe72 0x00b81118f69d7be 0x0dc53c3e7fcf3c9,
   Fe.mk 0x3ad7f7fd9c4248f 0x24c64318a954c8c 0x02056a929f73a94 0x03434ef61a928fe 0x390dff3ea348253 0x2be76626d8b9fac 0x14f8f7b13d0dd2c 0x264ada01cfb9b13 0x074e88fccd4fdbd),
  (Fe.mk 0x3be8a26eb16686b 0x21493b0d1c82218 0x342d64373a8acba 0x326c4d131a46a40 0x34c222920055693 0x22406666ab970a4 0x329eadc7223c5d9 0x19dcc18f180d0b7 0x035aeb454ad3187,
   Fe.mk 0x34aa03c5381fa2e 0x0b0e33ebff946b3 0x1fddd64ffec3fd8 0x112f20f42e327f5 0x3cb6efd45b8cf8c 0x18240fd388bcbbc 0x31ba7f15a48db36 0x10ed36c2c3282bf 0x0187ecbec147e7e),
  (Fe.mk 0x353d8cfcfc376a1 0x2eb459c550f1072 0x3ce59a7b32d7952 0x069df702ce6979f 0x1be8b17177193c1 0x2d983469335c92c 0x1c7d8f8b6cd17d5 0x109724b29f1cca8 0x115544c4a011407,
   Fe.mk 0x0eff8cd4a17604b 0x08bba70ff97892e 0x3f603afa032b56f 0x152dfd54ea2a0d3 0x2ed58c6a003f78d 0x3d08b2ffb025e8e 0x1c872c79af485fe 0x216cc1e65b4a8e6 0x1153df9c6c0ac64),
  (Fe.mk 0x35beb6fce8888e5 0x3df4095dc2b2343 0x16847586265e75a 0x184c238497b18e6 0x0d51b08453ae996 0x3e8377079fd53f9 0x0a6e8e1ca21b5af 0x115ffa0bde66b2c 0x1c132753b64640c,
   Fe.mk 0x1d15ad2a03dba15 0x15ed6fd9928ab3a 0x0f82f0071283af6 0x373b0625af04fde 0x13aa2238005d3db 0x19050019657a30d 0x05d7961a9e09328 0x0e05db606b226c8 0x15347e184197a05)
]

/-- Projective point lookup into `preGTableFe`. -/
def preGPt (i : Nat) : ProjPoint :=
  match preGTableFe[i]? with
  | some (fx, fy) => ⟨fx.toNat, fy.toNat, 1⟩
  | none => projInf

private def preGPtFast (i : Nat) : ProjPoint :=
  match preGTableFe[i]? with
  | some (fx, fy) => ⟨feToNatFast fx, feToNatFast fy, 1⟩
  | none => projInf

private theorem preGPtFast_eq (i : Nat) : preGPtFast i = preGPt i := by
  unfold preGPtFast preGPt
  cases preGTableFe[i]? with
  | none => rfl
  | some p => simp only [feToNatFast_eq]

/-- Theorem: `preGTableFe` has exactly 32 entries. -/
theorem preGTableFe_length : preGTableFe.length = 32 := rfl

private def checkPreGCanonicalAndCurve : Bool :=
  preGTableFe.all fun (fx, fy) =>
    feIsCanonicalFast fx && feIsCanonicalFast fy &&
    onCurveP P_HEX (feToNatFast fx) (feToNatFast fy)

private theorem checkPreGCanonicalAndCurve_ok : checkPreGCanonicalAndCurve = true := rfl

/-- Theorem: Every entry of `preGTableFe` has canonical 9x58 limbs (`< P`). -/
theorem preGTableFe_canonical : ∀ p ∈ preGTableFe, p.1.Canonical ∧ p.2.Canonical := by
  intro p hp
  have h := List.all_eq_true.mp checkPreGCanonicalAndCurve_ok p hp
  simp only [Bool.and_eq_true] at h
  exact ⟨feIsCanonicalFast_sound p.1 h.1.1, feIsCanonicalFast_sound p.2 h.1.2⟩

/-- Theorem: Every entry of `preGTableFe` lies on NIST P-521. -/
theorem preGTableFe_onCurve : ∀ p ∈ preGTableFe, onCurve p.1.toNat p.2.toNat = true := by
  intro p hp
  have h := List.all_eq_true.mp checkPreGCanonicalAndCurve_ok p hp
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  rwa [onCurveP_eq, feToNatFast_eq, feToNatFast_eq] at hc

private theorem preG_entry_0_ok : projEqP P_HEX (preGPtFast 0) ⟨GX, GY, 1⟩ = true := rfl

/-- Theorem: `preG[0] = 1 * G = G`. -/
theorem preG_entry_0_exact : projEq (preGPt 0) ⟨GX, GY, 1⟩ = true := by
  have h := preG_entry_0_ok
  rwa [projEqP_eq, preGPtFast_eq] at h

private def checkPreGSteps : Bool :=
  (List.range 31).all fun k =>
    let i := k + 1
    projEqP P_HEX (rcbAddMixedP P_HEX (preGPtFast k) twoGX twoGY) (preGPtFast i)

private theorem checkPreGSteps_ok : checkPreGSteps = true := rfl

/-- Theorem: For every `i ∈ 1..31`, `preG[i] = preG[i - 1] + 2 * G`.
    Together with `preG_entry_0_exact` and `twoG_exact`, this proves
    `preG[i] = (2*i + 1) * G` for all `i = 0..31`. -/
theorem preG_entry_step_exact (i : Nat) (hlo : 1 ≤ i) (hhi : i < 32) :
    projEq (rcbAddMixed (preGPt (i - 1)) twoGX twoGY) (preGPt i) = true := by
  have hmem : i - 1 ∈ List.range 31 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkPreGSteps_ok (i - 1) hmem
  have hi : i - 1 + 1 = i := by omega
  dsimp only at h
  rw [hi, projEqP_eq, rcbAddMixedP_eq, preGPtFast_eq, preGPtFast_eq] at h
  exact h

end Secp521r1.Comb8
