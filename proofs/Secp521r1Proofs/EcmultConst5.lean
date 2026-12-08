/-
  Formal verification of constant-time 5-bit signed-odd-window Jacobian (`a = -3`)
  arbitrary-point scalar multiplication (`secp521r1_ecmult_const`) over NIST P-521.

  Every theorem in this module is fully kernel-checked using only standard Lean foundations:

    - Scalar recoding `recode5Scalar q = ((q + (2^525 - 1) % N) * ((N + 1) / 2)) % N`
      and exact roundtrip mod `N` (`ecmultConst5_recode_mod`, both `Nat` and `Int` forms).
    - 105-window 5-bit signed-odd digit decomposition `digit5 s k ∈ {±1, ±3, ..., ±31}`
      and constant-time C99 sign/index mapping (`digit5_sign_idx_exact`).
    - Top-down Horner partial scalar recurrence (`partialScalar_top`, `partialScalar_step`,
      `partialScalar_final`, `partialScalar_final_mod_N`).
    - Universal zero-collision invariant (`ecmultConst5_no_collision`): for EVERY canonical
      scalar `s < N` and EVERY window `k ∈ [1, 103]`, `32 * partialScalar s (k + 1)` lies
      strictly in `(-N + 31, -31)`, and all 5 intermediate doublings stay strictly in
      `(-N, 0)`. Therefore `dbl-2001-b` and `madd-2007-bl` NEVER encounter infinity,
      doubling collision, or negation collision on any of the 103 Jacobian windows.
    - Final-window (`k = 0`) doubling non-vanishing (`ecmultConst5_final_doublings_nonzero`):
      all 5 Jacobian doublings before the final complete RCB mixed addition stay nonzero
      mod `N` (since `N` is odd).
    - Precomputation zero-collision invariant (`ecmultConst5_precomp_no_collision`):
      building `pre[0] = A`, `d = 2*A`, `pre[i] = pre[i-1] + d` for `i = 1..15` never hits
      infinity, doubling, or negation.
    - Exactness of branchless `jacDblBranchless` (`dbl-2001-b`) and `jacAddMixedBranchless`
      (`madd-2007-bl`) against `Jacobian.jacDbl` / `Jacobian.jacAddMixed` and complete RCB.
-/

import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Group
import Secp521r1Proofs.Jacobian

set_option exponentiation.threshold 1024

namespace Secp521r1.EcmultConst5

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.Prime
open Secp521r1.RCB
open Secp521r1.Jacobian

/-! ### Part 1: Constants and Scalar Recoding -/

/-- Offset `(2^525 - 1) mod N` for 105 five-bit signed-odd windows (`105 * 5 = 525`). -/
def ECMULT_CONST5_OFFSET : Nat := (2 ^ 525 - 1) % N

/-- Modular inverse of `2` modulo the odd prime group order `N`. -/
def ECMULT_CONST5_INV2 : Nat := (N + 1) / 2

/-- Constant-time scalar recoding `s = (q + 2^525 - 1) / 2 (mod N)`. -/
def recode5Scalar (q : Nat) : Nat :=
  ((q + ECMULT_CONST5_OFFSET) * ECMULT_CONST5_INV2) % N

theorem ecmultConst5_offset_lt_N : ECMULT_CONST5_OFFSET < N :=
  Nat.mod_lt _ N_pos

theorem ecmultConst5_inv2_exact : (2 * ECMULT_CONST5_INV2) % N = 1 := by
  unfold ECMULT_CONST5_INV2 N
  omega

theorem recode5Scalar_lt_N (q : Nat) : recode5Scalar q < N :=
  Nat.mod_lt _ N_pos

theorem recode5Scalar_lt_2_521 (q : Nat) : recode5Scalar q < 2 ^ 521 :=
  Nat.lt_trans (recode5Scalar_lt_N q) N_lt_2_521

private theorem ecmultConst5_two_mul_recode (q : Nat) :
    (2 * recode5Scalar q) % N = (q + (2 ^ 525 - 1)) % N := by
  unfold recode5Scalar
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hmul : 2 * ((q + ECMULT_CONST5_OFFSET) * ECMULT_CONST5_INV2) =
      (q + ECMULT_CONST5_OFFSET) * (2 * ECMULT_CONST5_INV2) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
  rw [hmul, Nat.mul_mod, ecmultConst5_inv2_exact, Nat.mul_one, Nat.mod_mod]
  unfold ECMULT_CONST5_OFFSET
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- Exact `Nat` roundtrip for 5-bit signed-odd scalar recoding. -/
theorem ecmultConst5_recode_nat (q : Nat) (hq : q < N) :
    (2 * recode5Scalar q + (N - (2 ^ 525 - 1) % N)) % N = q := by
  have hoff : ECMULT_CONST5_OFFSET < N := ecmultConst5_offset_lt_N
  have h2s : (2 * recode5Scalar q) % N = (q + ECMULT_CONST5_OFFSET) % N := by
    rw [ecmultConst5_two_mul_recode]
    unfold ECMULT_CONST5_OFFSET
    rw [Nat.add_mod q ((2 ^ 525 - 1) % N) N, Nat.mod_mod, ← Nat.add_mod]
  change (2 * recode5Scalar q + (N - ECMULT_CONST5_OFFSET)) % N = q
  rw [Nat.add_mod, h2s, ← Nat.add_mod]
  have hre : q + ECMULT_CONST5_OFFSET + (N - ECMULT_CONST5_OFFSET) = q + N * 1 := by omega
  rw [hre, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq]

/-- Exact `Int` congruence for 5-bit signed-odd scalar recoding:
    `(2 * recode5Scalar q - (2^525 - 1)) % N = q` for every canonical scalar `q < N`. -/
theorem ecmultConst5_recode_int (q : Nat) (hq : q < N) :
    (2 * (recode5Scalar q : Int) - (2 ^ 525 - 1 : Int)) % (N : Int) = (q : Int) := by
  have h2s := ecmultConst5_two_mul_recode q
  have hNpos : 0 < (N : Int) := by have := N_pos; omega
  have hdiv1 := Nat.div_add_mod (2 * recode5Scalar q) N
  have hdiv2 := Nat.div_add_mod (q + (2 ^ 525 - 1)) N
  have hpow : ((2 ^ 525 - 1 : Nat) : Int) = (2 ^ 525 - 1 : Int) := by
    have h1 : 1 ≤ 2 ^ 525 := Nat.one_le_two_pow
    omega
  have hdiff :
      2 * (recode5Scalar q : Int) - (2 ^ 525 - 1 : Int) =
      (q : Int) + (N : Int) * (((2 * recode5Scalar q) / N : Nat) - ((q + (2 ^ 525 - 1)) / N : Nat)) := by
    rw [Int.mul_sub]
    omega
  rw [hdiff, Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg q) (Int.ofNat_lt.mpr hq)

/-- Theorem (Universal 5-bit Signed-Odd Scalar Recoding Soundness):
    For EVERY canonical scalar `q < N`, `recode5Scalar q` satisfies both the `Nat`
    and `Int` modular roundtrip identities recovering `q` modulo `N`. -/
theorem ecmultConst5_recode_mod (q : Nat) (hq : q < N) :
    (2 * recode5Scalar q + (N - (2 ^ 525 - 1) % N)) % N = q ∧
    (2 * (recode5Scalar q : Int) - (2 ^ 525 - 1 : Int)) % (N : Int) = (q : Int) :=
  ⟨ecmultConst5_recode_nat q hq, ecmultConst5_recode_int q hq⟩

/-! ### Part 2: 5-Bit Signed-Odd Digit Decomposition & C99 Sign/Index Encoding -/

/-- Unsigned 5-bit window `k` (`0 ≤ k ≤ 104`) of scalar `s`, in `0..31`. -/
def digit5U (s k : Nat) : Nat := (s / 32 ^ k) % 32

/-- Signed odd digit `2 * digit5U s k - 31 ∈ {-31, -29, ..., -1, +1, ..., +31}`. -/
def digit5 (s k : Nat) : Int := 2 * (digit5U s k : Int) - 31

/-- Constant-time C99 sign predicate: `true` (negate) iff `u < 16` (bit 4 is 0). -/
def digit5SignNeg (u : Nat) : Bool := u < 16

/-- Constant-time C99 table index in `0..15`, selecting `(2 * idx + 1) * A` from `pre[0..15]`. -/
def digit5Idx (u : Nat) : Nat := if u < 16 then 15 - u else u - 16

theorem digit5U_lt_32 (s k : Nat) : digit5U s k < 32 :=
  Nat.mod_lt _ (by omega)

theorem digit5_bounds (s k : Nat) :
    -31 ≤ digit5 s k ∧ digit5 s k ≤ 31 ∧
    digit5 s k ≠ 0 ∧ digit5 s k % 2 = 1 ∧
    1 ≤ (digit5 s k).natAbs ∧ (digit5 s k).natAbs ≤ 31 := by
  have hu : digit5U s k < 32 := digit5U_lt_32 s k
  unfold digit5
  omega

theorem digit5Idx_lt_16 (u : Nat) (hu : u < 32) : digit5Idx u < 16 := by
  unfold digit5Idx
  split <;> omega

theorem digit5SignNeg_eq_bit4_zero (u : Nat) (hu : u < 32) :
    digit5SignNeg u = ((u / 16) % 2 == 0) := by
  unfold digit5SignNeg
  by_cases h : u < 16
  · have hdiv : (u / 16) % 2 = 0 := by omega
    simp [h, hdiv]
  · have hdiv : (u / 16) % 2 = 1 := by omega
    simp [h, hdiv]

/-- Theorem (Constant-Time C99 Sign/Index Encoding Exactness):
    For EVERY 5-bit unsigned window `u < 32`, selecting `(2 * digit5Idx u + 1)` with sign
    `digit5SignNeg u` equals the signed odd digit `2 * u - 31`. -/
theorem digit5_sign_idx_exact (u : Nat) (hu : u < 32) :
    (if digit5SignNeg u then -(2 * (digit5Idx u : Int) + 1) else (2 * (digit5Idx u : Int) + 1)) =
    2 * (u : Int) - 31 := by
  unfold digit5SignNeg digit5Idx
  by_cases h : u < 16
  · simp only [h, decide_true, ↓reduceIte]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-! ### Part 3: Top-Down Horner Partial Scalar Recurrence (`k = 104` down to `0`) -/

/-- Exact scalar multiple held in the accumulator after processing windows `104, 103, ..., k`. -/
def partialScalar (s : Nat) (k : Nat) : Int :=
  2 * ((s / 32 ^ k : Nat) : Int) - ((32 ^ (105 - k) - 1 : Nat) : Int)

private theorem pow32_104_mul_2 : 2 * 32 ^ 104 = 2 ^ 521 := by omega
private theorem pow32_105_eq_2_525 : 32 ^ 105 = 2 ^ 525 := by omega

/-- Helper: for any 521-bit scalar `s < 2^521` and `m ≤ 104`, `s / 32^m < 2 * 32^(104 - m)`. -/
private theorem div_pow32_lt (s m : Nat) (hs : s < 2 ^ 521) (hm : m ≤ 104) :
    s / 32 ^ m < 2 * 32 ^ (104 - m) := by
  apply Nat.div_lt_of_lt_mul
  have hpow : 32 ^ m * (2 * 32 ^ (104 - m)) = 2 ^ 521 := by
    calc 32 ^ m * (2 * 32 ^ (104 - m))
        = 2 * (32 ^ m * 32 ^ (104 - m)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (32 ^ m) 2, Nat.mul_assoc]
      _ = 2 * 32 ^ (m + (104 - m)) := by rw [← Nat.pow_add]
      _ = 2 * 32 ^ 104 := by rw [Nat.add_sub_of_le hm]
      _ = 2 ^ 521 := pow32_104_mul_2
  rw [hpow]
  exact hs

/-- Theorem (Top Window Initialization, `k = 104`):
    For EVERY 521-bit scalar `s < 2^521`, the initial accumulator scalar `partialScalar s 104`
    equals `digit5 s 104`, and is strictly `-31` or `-29` (always nonzero). -/
theorem partialScalar_top (s : Nat) (hs : s < 2 ^ 521) :
    partialScalar s 104 = digit5 s 104 ∧
    (partialScalar s 104 = -31 ∨ partialScalar s 104 = -29) := by
  have hlt : s / 32 ^ 104 < 2 := by
    have h := div_pow32_lt s 104 hs (Nat.le_refl 104)
    simpa using h
  have hmod : (s / 32 ^ 104) % 32 = s / 32 ^ 104 := Nat.mod_eq_of_lt (by omega)
  unfold partialScalar digit5 digit5U
  rw [hmod]
  constructor
  · omega
  · omega

/-- Theorem (Horner Step Recurrence, `k < 104`):
    Each 5-doubling + signed-odd-digit addition advances `partialScalar s (k + 1)`
    to `partialScalar s k = 32 * partialScalar s (k + 1) + digit5 s k`. -/
theorem partialScalar_step (s k : Nat) (hk : k < 104) :
    partialScalar s k = 32 * partialScalar s (k + 1) + digit5 s k := by
  unfold partialScalar digit5 digit5U
  have hdiv : s / 32 ^ (k + 1) = (s / 32 ^ k) / 32 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hdm : 32 * ((s / 32 ^ k) / 32) + (s / 32 ^ k) % 32 = s / 32 ^ k :=
    Nat.div_add_mod (s / 32 ^ k) 32
  have hexp : 105 - k = (105 - (k + 1)) + 1 := by omega
  have hpow : 32 ^ (105 - k) = 32 * 32 ^ (105 - (k + 1)) := by
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  have hpow_pos : 1 ≤ 32 ^ (105 - (k + 1)) := Nat.one_le_pow _ _ (by omega)
  rw [hdiv, hpow]
  omega

/-- Theorem (Final Window Evaluation, `k = 0`):
    After all 105 windows (`k = 104` down to `0`), `partialScalar s 0 = 2 * s - (2^525 - 1)`. -/
theorem partialScalar_final (s : Nat) :
    partialScalar s 0 = 2 * (s : Int) - ((2 ^ 525 - 1 : Nat) : Int) := by
  unfold partialScalar
  simp only [Nat.pow_zero, Nat.div_one, Nat.sub_zero, pow32_105_eq_2_525]

/-- Corollary (End-to-End Scalar Reconstruction Modulo `N`):
    Running the 105-window Horner loop on `recode5Scalar q` recovers `q (mod N)` for all `q < N`. -/
theorem partialScalar_final_mod_N (q : Nat) (hq : q < N) :
    partialScalar (recode5Scalar q) 0 % (N : Int) = (q : Int) := by
  rw [partialScalar_final]
  have hpow : ((2 ^ 525 - 1 : Nat) : Int) = (2 ^ 525 - 1 : Int) := by
    have h1 : 1 ≤ 2 ^ 525 := Nat.one_le_two_pow
    omega
  rw [hpow]
  exact ecmultConst5_recode_int q hq

/-! ### Part 4: Flagship Zero-Collision Invariant (`k = 103` down to `1`) & `k = 0` Doublings -/

private theorem pow32_104_lt_N : 32 ^ 104 < N := by unfold N; omega

private theorem partialScalar_upper_le_neg29 (s m : Nat) (hs : s < 2 ^ 521) (hm : m ≤ 104) :
    partialScalar s m ≤ -29 := by
  have hdiv : s / 32 ^ m < 2 * 32 ^ (104 - m) := div_pow32_lt s m hs hm
  have hexp : 105 - m = (104 - m) + 1 := by omega
  have hpow : 32 ^ (105 - m) = 32 * 32 ^ (104 - m) := by
    rw [hexp, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ 32 ^ (104 - m) := Nat.one_le_pow _ _ (by omega)
  unfold partialScalar
  rw [hpow]
  omega

private theorem emod_ne_zero_of_neg_range (x : Int) (hlo : -(N : Int) < x) (hhi : x < 0) :
    x % (N : Int) ≠ 0 := by
  have hNpos : 0 < (N : Int) := by have := N_pos; omega
  have heq : x % (N : Int) = x + (N : Int) := by
    have h1 : (x + (N : Int) * 1) % (N : Int) = x % (N : Int) := Int.add_mul_emod_self_left x (N : Int) 1
    rw [Int.mul_one] at h1
    rw [← h1]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- Theorem (Flagship Zero-Collision Invariant for Constant-Time 5-Bit Jacobian Scalar Mul):
    For EVERY canonical scalar `s < N` and EVERY Jacobian window `k` with `1 ≤ k ≤ 103`:
    1. `-(N : Int) + 31 < 32 * partialScalar s (k + 1) < -31`
    2. `-(N : Int) < partialScalar s (k + 1) < 0`
    3. Every intermediate doubling `2^j * partialScalar s (k + 1)` (`j = 0..5`) stays strictly
       in `(-N, 0)` and is nonzero modulo `N` (never hits the point at infinity `∞`).
    4. `32 * partialScalar s (k + 1)` is nonzero modulo `N`, and differs from both
       `+digit5 s k` and `-digit5 s k` modulo `N` (never hits a doubling or negation collision).

    Consequently, branchless Jacobian `a = -3` `dbl-2001-b` and `madd-2007-bl` are
    universally exact on all 103 windows `k = 103 .. 1`. -/
theorem ecmultConst5_no_collision (s k : Nat) (hs : s < N) (hk1 : 1 ≤ k) (hk103 : k ≤ 103) :
    -(N : Int) + 31 < 32 * partialScalar s (k + 1) ∧
    32 * partialScalar s (k + 1) < -31 ∧
    -(N : Int) < partialScalar s (k + 1) ∧
    partialScalar s (k + 1) < 0 ∧
    (∀ j : Nat, j ≤ 5 →
      -(N : Int) < (2 ^ j : Int) * partialScalar s (k + 1) ∧
      (2 ^ j : Int) * partialScalar s (k + 1) < 0 ∧
      ((2 ^ j : Int) * partialScalar s (k + 1)) % (N : Int) ≠ 0) ∧
    (32 * partialScalar s (k + 1)) % (N : Int) ≠ 0 ∧
    (32 * partialScalar s (k + 1) - digit5 s k) % (N : Int) ≠ 0 ∧
    (32 * partialScalar s (k + 1) + digit5 s k) % (N : Int) ≠ 0 := by
  have hs521 : s < 2 ^ 521 := Nat.lt_trans hs N_lt_2_521
  have hup : partialScalar s (k + 1) ≤ -29 :=
    partialScalar_upper_le_neg29 s (k + 1) hs521 (by omega)
  have hpow_le : 32 ^ (105 - (k + 1)) ≤ 32 ^ 103 :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h32_103 : 32 * 32 ^ 103 = 32 ^ 104 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  have h104_lt_N : 32 ^ 104 < N := pow32_104_lt_N
  have hpow_pos : 1 ≤ 32 ^ (105 - (k + 1)) := Nat.one_le_pow _ _ (by omega)
  have hlow_ps : -((32 ^ 103 - 1 : Nat) : Int) ≤ partialScalar s (k + 1) := by
    unfold partialScalar
    have hnonneg : (0 : Int) ≤ ((s / 32 ^ (k + 1) : Nat) : Int) := Int.natCast_nonneg _
    have hsub_le : ((32 ^ (105 - (k + 1)) - 1 : Nat) : Int) ≤ ((32 ^ 103 - 1 : Nat) : Int) := by
      omega
    omega
  have hlow32 : -(N : Int) + 31 < 32 * partialScalar s (k + 1) := by
    have h103_pos : 1 ≤ 32 ^ 103 := Nat.one_le_pow _ _ (by omega)
    omega
  have hhi32 : 32 * partialScalar s (k + 1) < -31 := by omega
  have hlow1 : -(N : Int) < partialScalar s (k + 1) := by omega
  have hhi1 : partialScalar s (k + 1) < 0 := by omega
  have hdb : -31 ≤ digit5 s k ∧ digit5 s k ≤ 31 :=
    ⟨(digit5_bounds s k).1, (digit5_bounds s k).2.1⟩
  have hdoublings : ∀ j : Nat, j ≤ 5 →
      -(N : Int) < (2 ^ j : Int) * partialScalar s (k + 1) ∧
      (2 ^ j : Int) * partialScalar s (k + 1) < 0 ∧
      ((2 ^ j : Int) * partialScalar s (k + 1)) % (N : Int) ≠ 0 := by
    intro j hj
    have hcast : ((2 ^ j : Nat) : Int) = (2 ^ j : Int) := by
      rw [Int.natCast_pow]; rfl
    have h2j_ge : (1 : Int) ≤ (2 ^ j : Int) := by
      have : 1 ≤ (2 ^ j : Nat) := Nat.one_le_two_pow
      rw [← hcast]; omega
    have h2j_le : (2 ^ j : Int) ≤ 32 := by
      have hle : (2 ^ j : Nat) ≤ 2 ^ 5 := Nat.pow_le_pow_right (by omega) hj
      rw [← hcast]; omega
    have hmul_lo : 32 * partialScalar s (k + 1) ≤ (2 ^ j : Int) * partialScalar s (k + 1) := by
      have hdiff : (32 - (2 ^ j : Int)) * partialScalar s (k + 1) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have hexp : (32 - (2 ^ j : Int)) * partialScalar s (k + 1) =
          32 * partialScalar s (k + 1) - (2 ^ j : Int) * partialScalar s (k + 1) :=
        Int.sub_mul 32 (2 ^ j : Int) (partialScalar s (k + 1))
      omega
    have hmul_hi : (2 ^ j : Int) * partialScalar s (k + 1) < 0 :=
      Int.mul_neg_of_pos_of_neg (by omega) hhi1
    have hlo_j : -(N : Int) < (2 ^ j : Int) * partialScalar s (k + 1) := by omega
    exact ⟨hlo_j, hmul_hi, emod_ne_zero_of_neg_range _ hlo_j hmul_hi⟩
  refine ⟨hlow32, hhi32, hlow1, hhi1, hdoublings, ?_, ?_, ?_⟩
  · exact emod_ne_zero_of_neg_range _ (by omega) (by omega)
  · exact emod_ne_zero_of_neg_range _ (by omega) (by omega)
  · exact emod_ne_zero_of_neg_range _ (by omega) (by omega)

/-- Helper: because `N` is odd, multiplying by `2` preserves non-vanishing modulo `N`. -/
private theorem two_mul_emod_ne_zero (x : Int) (hx : x % (N : Int) ≠ 0) :
    (2 * x) % (N : Int) ≠ 0 := by
  intro h2x
  have hinv : (2 * (ECMULT_CONST5_INV2 : Int)) % (N : Int) = 1 := by
    have h := ecmultConst5_inv2_exact
    have hcast : ((2 * ECMULT_CONST5_INV2 : Nat) : Int) % (N : Int) = (1 : Int) := by
      rw [← Int.natCast_emod, h]; rfl
    simpa using hcast
  have h0 : ((ECMULT_CONST5_INV2 : Int) * (2 * x)) % (N : Int) = 0 := by
    rw [Int.mul_emod, h2x, Int.mul_zero, Int.zero_emod]
  have h1 : ((ECMULT_CONST5_INV2 : Int) * (2 * x)) % (N : Int) = x % (N : Int) := by
    have hre : (ECMULT_CONST5_INV2 : Int) * (2 * x) = (2 * (ECMULT_CONST5_INV2 : Int)) * x := by
      rw [← Int.mul_assoc, Int.mul_comm (ECMULT_CONST5_INV2 : Int) 2]
    rw [hre, Int.mul_emod, hinv, Int.one_mul, Int.emod_emod]
  exact hx (h1.symm.trans h0)

/-- Theorem (Final Window `k = 0` Doublings Never Hit Infinity):
    For EVERY canonical scalar `s < N`, `partialScalar s 1 ∈ (-N, 0)`, and therefore
    ALL subsequent doublings `2^j * partialScalar s 1` (including the 5 Jacobian doublings
    at `k = 0` before projecting to RCB for the final complete addition) are nonzero mod `N`. -/
theorem ecmultConst5_final_doublings_nonzero (s : Nat) (hs : s < N) :
    -(N : Int) < partialScalar s 1 ∧
    partialScalar s 1 < 0 ∧
    (∀ j : Nat, ((2 ^ j : Int) * partialScalar s 1) % (N : Int) ≠ 0) := by
  have hs521 : s < 2 ^ 521 := Nat.lt_trans hs N_lt_2_521
  have hup : partialScalar s 1 ≤ -29 :=
    partialScalar_upper_le_neg29 s 1 hs521 (by omega)
  have h104_lt_N : 32 ^ 104 < N := pow32_104_lt_N
  have hlow : -(N : Int) < partialScalar s 1 := by
    unfold partialScalar
    have hpow_pos : 1 ≤ 32 ^ 104 := Nat.one_le_pow _ _ (by omega)
    omega
  have hhi : partialScalar s 1 < 0 := by omega
  have hbase : partialScalar s 1 % (N : Int) ≠ 0 :=
    emod_ne_zero_of_neg_range _ hlow hhi
  refine ⟨hlow, hhi, ?_⟩
  intro j
  induction j with
  | zero => simpa using hbase
  | succ m ih =>
    have hstep : ((2 ^ (m + 1) : Int) * partialScalar s 1) =
        2 * ((2 ^ m : Int) * partialScalar s 1) := by
      rw [Int.pow_succ, Int.mul_comm ((2 : Int) ^ m) 2, Int.mul_assoc]
    rw [hstep]
    exact two_mul_emod_ne_zero _ ih

/-! ### Part 5: Precomputation Table Zero-Collision Invariant (`pre[0..15]`) -/

private theorem N_gt_100 : 100 < N := by unfold N; omega

/-- Theorem (Precomputation Zero-Collision Invariant):
    When building the 16-entry odd-multiple table `pre[0] = A`, `d = 2 * A`,
    `pre[i] = pre[i - 1] + d = (2 * i + 1) * A` for `i = 1..15`, neither operand is `∞`,
    no step collides with doubling (`pre[i - 1] ≠ d`), no step collides with negation
    (`pre[i - 1] ≠ -d`), and every `pre[i] ≠ ∞` (so all `Z_i ≠ 0` for Montgomery batch
    inversion). -/
theorem ecmultConst5_precomp_no_collision (i : Nat) (h1 : 1 ≤ i) (h15 : i ≤ 15) :
    (2 * i - 1) % N ≠ 0 ∧
    2 % N ≠ 0 ∧
    (2 * i + 1) % N ≠ 0 ∧
    ((2 * (i : Int) - 1) - 2) % (N : Int) ≠ 0 ∧
    ((2 * (i : Int) - 1) + 2) % (N : Int) ≠ 0 ∧
    (2 * (i : Int) - 1) % (N : Int) ≠ (2 : Int) % (N : Int) ∧
    (2 * (i : Int) - 1) % (N : Int) ≠ (-2 : Int) % (N : Int) := by
  have hN := N_gt_100
  have h2m : (2 : Int) % (N : Int) = 2 := Int.emod_eq_of_lt (by omega) (by omega)
  have hneg2m : (-2 : Int) % (N : Int) = (N : Int) - 2 := by
    have h := Int.add_mul_emod_self_left (-2 : Int) (N : Int) 1
    rw [Int.mul_one] at h
    rw [← h]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hodd : (2 * (i : Int) - 1) % (N : Int) = 2 * (i : Int) - 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hadd2 : ((2 * (i : Int) - 1) + 2) % (N : Int) = (2 * (i : Int) - 1) + 2 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have hsub2 : ((2 * (i : Int) - 1) - 2) % (N : Int) ≠ 0 := by
    by_cases hi1 : i = 1
    · subst hi1
      have hneg1 : ((2 * ((1 : Nat) : Int) - 1) - 2) % (N : Int) = (N : Int) - 1 := by
        have h := Int.add_mul_emod_self_left (-1 : Int) (N : Int) 1
        rw [Int.mul_one] at h
        have h' : (2 * ((1 : Nat) : Int) - 1) - 2 = -1 := by omega
        have h'' : -1 + (N : Int) = (N : Int) - 1 := by omega
        rw [h', ← h, ← h'']
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hneg1]; omega
    · have hpos : ((2 * (i : Int) - 1) - 2) % (N : Int) = (2 * (i : Int) - 1) - 2 :=
        Int.emod_eq_of_lt (by omega) (by omega)
      omega
  refine ⟨?_, ?_, ?_, hsub2, ?_, ?_, ?_⟩
  · have hlt : 2 * i - 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hlt : 2 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hlt : 2 * i + 1 < N := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · omega
  · rw [hodd, h2m]; omega
  · rw [hodd, hneg2m]; omega

/-! ### Part 6: Branchless Jacobian `dbl-2001-b` and `madd-2007-bl` Exactness -/

/-- Branchless EFD `dbl-2001-b` Jacobian doubling (`a = -3`, `3M + 5S`), matching C99
    `secp521r1_gej_double_var` / constant-time doubling loop with zero control flow. -/
def jacDblBranchless (p : JacPoint) : JacPoint :=
  let X1 := p.x % P; let Y1 := p.y % P; let Z1 := p.z % P
  let delta  := fMul Z1 Z1
  let gamma  := fMul Y1 Y1
  let beta   := fMul X1 gamma
  let alpha  := fMul 3 (fMul (fSub X1 delta) (fAdd X1 delta))
  let X3     := fSub (fMul alpha alpha) (fMul 8 beta)
  let Z3     := fSub (fSub (fMul (fAdd Y1 Z1) (fAdd Y1 Z1)) gamma) delta
  let gamma2 := fMul gamma gamma
  let Y3     := fSub (fMul alpha (fSub (fMul 4 beta) X3)) (fMul 8 gamma2)
  ⟨X3, Y3, Z3⟩

/-- Branchless EFD `madd-2007-bl` Jacobian + Affine mixed addition (`7M + 4S`), matching
    C99 constant-time inner window loop with zero control flow. -/
def jacAddMixedBranchless (p : JacPoint) (x2 y2 : Nat) : JacPoint :=
  let X1 := p.x % P; let Y1 := p.y % P; let Z1 := p.z % P
  let x2 := x2 % P;  let y2 := y2 % P
  let Z1Z1 := fMul Z1 Z1
  let U2   := fMul x2 Z1Z1
  let S2   := fMul y2 (fMul Z1 Z1Z1)
  let H    := fSub U2 X1
  let R    := fMul 2 (fSub S2 Y1)
  let HH   := fMul H H
  let I    := fMul 4 HH
  let J    := fMul H I
  let V    := fMul X1 I
  let X3   := fSub (fSub (fMul R R) J) (fMul 2 V)
  let Y3   := fSub (fMul R (fSub V X3)) (fMul 2 (fMul Y1 J))
  let Z3   := fSub (fSub (fMul (fAdd Z1 H) (fAdd Z1 H)) Z1Z1) HH
  ⟨X3, Y3, Z3⟩

private theorem cr_jac_y0_implies_2torsion {R : Type} [Lean.Grind.CommRing R]
    (b X Z invZ : R) (hi : Z * invZ = 1)
    (hc : (0 : R) * 0 = X * X * X - 3 * X * Z * Z * Z * Z + b * Z * Z * Z * Z * Z * Z) :
    let x := X * (invZ * invZ)
    x * x * x - 3 * x + b = 0 := by
  dsimp only
  grind

/-- Every finite Jacobian point on NIST P-521 has `Y % P ≠ 0` (no 2-torsion on P-521). -/
theorem jacOnCurve_finite_y_ne_zero (p : JacPoint) (hp : jacOnCurve p = true) (hz : p.z % P ≠ 0) :
    p.y % P ≠ 0 := by
  intro hy
  have hznz : toFp p.z ≠ 0 := fun h => hz (by have := congrArg Fin.val h; simpa [toFp_val] using this)
  have hy0 : toFp p.y = 0 := Fin.ext hy
  have hfp := (jacOnCurve_iff_Fp p).mp hp
  rcases hfp with hz0 | hc
  · exact hznz hz0
  · unfold jacOnCurveR at hc
    rw [hy0] at hc
    let invZ := toFp (feInvNat (toFp p.z).val)
    have hi : toFp p.z * invZ = 1 := Fp_mul_inv (toFp p.z) hznz
    exact curve_no_2torsion (toFp p.x * (invZ * invZ))
      (cr_jac_y0_implies_2torsion (toFp CURVE_B) (toFp p.x) (toFp p.z) invZ hi hc)

/-- Theorem (Exactness of Branchless `dbl-2001-b`):
    For EVERY finite Jacobian point `p` on NIST P-521 (`p.z % P ≠ 0`), `jacDblBranchless p`
    is identically equal to `jacDbl p`, stays on curve, and matches complete `rcbDbl`. -/
theorem jacDblBranchless_eq_jacDbl (p : JacPoint) (hp : jacOnCurve p = true) (hz : p.z % P ≠ 0) :
    jacDblBranchless p = jacDbl p := by
  have hy : p.y % P ≠ 0 := jacOnCurve_finite_y_ne_zero p hp hz
  unfold jacDblBranchless jacDbl
  simp only [beq_false_of_ne hz, beq_false_of_ne hy, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

theorem jacDblBranchless_sound (p : JacPoint) (hp : jacOnCurve p = true) (hz : p.z % P ≠ 0) :
    jacOnCurve (jacDblBranchless p) = true ∧
    projEq (jacToProj (jacDblBranchless p)) (rcbDbl (jacToProj p)) = true := by
  rw [jacDblBranchless_eq_jacDbl p hp hz]
  exact ⟨jacDbl_onCurve p hp, jacDbl_sound p hp⟩

/-- Theorem (Exactness of Branchless `madd-2007-bl`):
    Whenever `p` is finite (`p.z % P ≠ 0`) and has distinct x-coordinate from affine `(x2, y2)`
    (`H = x2 * Z1^2 - X1 ≠ 0 mod P`, guaranteed by `ecmultConst5_no_collision`),
    `jacAddMixedBranchless p x2 y2` is identically equal to `jacAddMixed p x2 y2`, stays on
    curve, and matches complete RCB Algorithm 5 (`rcbAddMixed`). -/
theorem jacAddMixedBranchless_eq_jacAddMixed (p : JacPoint) (x2 y2 : Nat)
    (hz : p.z % P ≠ 0)
    (hH : fSub (fMul (x2 % P) (fMul (p.z % P) (p.z % P))) (p.x % P) ≠ 0) :
    jacAddMixedBranchless p x2 y2 = jacAddMixed p x2 y2 := by
  unfold jacAddMixedBranchless jacAddMixed
  simp only [beq_false_of_ne hz, beq_false_of_ne hH, Bool.false_eq_true, ↓reduceIte]

theorem jacAddMixedBranchless_sound (p : JacPoint) (x2 y2 : Nat)
    (hp : jacOnCurve p = true) (h2 : onCurve x2 y2 = true)
    (hz : p.z % P ≠ 0)
    (hH : fSub (fMul (x2 % P) (fMul (p.z % P) (p.z % P))) (p.x % P) ≠ 0) :
    jacOnCurve (jacAddMixedBranchless p x2 y2) = true ∧
    projEq (jacToProj (jacAddMixedBranchless p x2 y2)) (rcbAddMixed (jacToProj p) x2 y2) = true := by
  rw [jacAddMixedBranchless_eq_jacAddMixed p x2 y2 hz hH]
  exact ⟨jacAddMixed_onCurve p x2 y2 hp h2, jacAddMixed_sound p x2 y2 hp h2⟩

end Secp521r1.EcmultConst5
