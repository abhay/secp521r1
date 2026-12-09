/-
  Fiat-Crypto-style verified straight-line arithmetic IR and C99 code generator
  for NIST P-521 9x58-bit field arithmetic and 9x64-bit scalar arithmetic.

  The exact same Lean 4 IR schedules (`feNormWeakSchedule`, `feNormFullSchedule`,
  `feNegateRaw`, `feSubRaw`, `feMulColsIR`, `feSqrColsIR`, `add9`/`csubN9WithFlag`,
  `scalarSubN9`, `scalarMulColsIR`, `scalarSqrColsIR`, `scalarFold1ColsIR`,
  `scalarFold2ColsIR`, `scalarFold3ColsIR`) are BOTH:
    1. Evaluated and universally proved correct and overflow-free in Lean 4.
    2. Mechanically pretty-printed to strict ISO C99, constant-time routines.
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar

set_option exponentiation.threshold 2048

namespace Secp521r1.ArithIR

open Secp521r1.Field
open Secp521r1.Scalar

def B64 : Nat := 2 ^ 64
def B128 : Nat := 2 ^ 128

/-! ============================================================================
    Part 1: Verified 9x58-bit Field Arithmetic IR (F_{2^521 - 1})
    ============================================================================ -/

/-- Access the `i`-th limb of a 9-limb field element. -/
def feLimb (a : Fe) : Nat → Nat
  | 0 => a.n0
  | 1 => a.n1
  | 2 => a.n2
  | 3 => a.n3
  | 4 => a.n4
  | 5 => a.n5
  | 6 => a.n6
  | 7 => a.n7
  | 8 => a.n8
  | _ => 0

/-- Update the `i`-th limb of a 9-limb field element. -/
def feSetLimb (a : Fe) (i v : Nat) : Fe :=
  match i with
  | 0 => { a with n0 := v }
  | 1 => { a with n1 := v }
  | 2 => { a with n2 := v }
  | 3 => { a with n3 := v }
  | 4 => { a with n4 := v }
  | 5 => { a with n5 := v }
  | 6 => { a with n6 := v }
  | 7 => { a with n7 := v }
  | 8 => { a with n8 := v }
  | _ => a

/-- Uniform upper bound on all 9 limbs of a field element. -/
def FeLimbsLt (a : Fe) (bound : Nat) : Prop :=
  a.n0 < bound ∧ a.n1 < bound ∧ a.n2 < bound ∧
  a.n3 < bound ∧ a.n4 < bound ∧ a.n5 < bound ∧
  a.n6 < bound ∧ a.n7 < bound ∧ a.n8 < bound

/-- Limb bit-width in a 9x58-bit field carry schedule (58 for limbs 0..7, 57 for limb 8). -/
inductive FeLimbWidth where
  | w58
  | w57
  deriving Repr, DecidableEq

def FeLimbWidth.base : FeLimbWidth → Nat
  | .w58 => B58
  | .w57 => B57

def FeLimbWidth.bits : FeLimbWidth → Nat
  | .w58 => 58
  | .w57 => 57

/-- One carry-propagation step in a straight-line field carry schedule. -/
structure FeCarryStep where
  src   : Nat
  dst   : Nat
  width : FeLimbWidth
  deriving Repr, DecidableEq

/-- Exact straight-line carry schedule for `secp521r1_fe_normalize_weak`. -/
def feNormWeakSchedule : List FeCarryStep :=
  [ ⟨0, 1, .w58⟩, ⟨1, 2, .w58⟩, ⟨2, 3, .w58⟩, ⟨3, 4, .w58⟩,
    ⟨4, 5, .w58⟩, ⟨5, 6, .w58⟩, ⟨6, 7, .w58⟩, ⟨7, 8, .w58⟩,
    ⟨8, 0, .w57⟩, ⟨0, 1, .w58⟩ ]

/-- Execute one carry step on a 9-limb field element. -/
def evalFeCarryStep (a : Fe) (s : FeCarryStep) : Fe :=
  let base := s.width.base
  let v := feLimb a s.src
  let carry := v / base
  let lo := v % base
  let a1 := feSetLimb a s.src lo
  feSetLimb a1 s.dst (feLimb a1 s.dst + carry)

/-- Execute a list of carry steps sequentially. -/
def evalFeCarrySchedule : List FeCarryStep → Fe → Fe
  | [], a => a
  | s :: ss, a => evalFeCarrySchedule ss (evalFeCarryStep a s)

/-- Check that every intermediate limb during a carry schedule stays below `2^64`. -/
def feCarryScheduleNoU64Overflow : List FeCarryStep → Fe → Prop
  | [], a => FeLimbsLt a B64
  | s :: ss, a =>
      let a' := evalFeCarryStep a s
      FeLimbsLt a B64 ∧ feCarryScheduleNoU64Overflow ss a'

/-- Straight-line IR evaluator for `secp521r1_fe_normalize_weak`. -/
def evalFeNormWeakIR (a : Fe) : Fe :=
  evalFeCarrySchedule feNormWeakSchedule a

theorem evalFeNormWeakIR_eq_feNormalizeWeak (a : Fe) :
    evalFeNormWeakIR a = feNormalizeWeak a := by
  simp only [evalFeNormWeakIR, evalFeCarrySchedule, feNormWeakSchedule,
    evalFeCarryStep, FeLimbWidth.base, feLimb, feSetLimb, feNormalizeWeak, carryChain]

theorem feNormWeakIR_no_u64_overflow (a : Fe) (ha : FeLimbsLt a (2 ^ 63)) :
    feCarryScheduleNoU64Overflow feNormWeakSchedule a := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [feCarryScheduleNoU64Overflow, feNormWeakSchedule, evalFeCarryStep,
    FeLimbWidth.base, feLimb, feSetLimb, FeLimbsLt, B58, B57, B64]
  generalize hs1 : a.n1 + a.n0 / 2 ^ 58 = s1
  generalize hs2 : a.n2 + s1 / 2 ^ 58 = s2
  generalize hs3 : a.n3 + s2 / 2 ^ 58 = s3
  generalize hs4 : a.n4 + s3 / 2 ^ 58 = s4
  generalize hs5 : a.n5 + s4 / 2 ^ 58 = s5
  generalize hs6 : a.n6 + s5 / 2 ^ 58 = s6
  generalize hs7 : a.n7 + s6 / 2 ^ 58 = s7
  generalize hs8 : a.n8 + s7 / 2 ^ 58 = s8
  generalize ht0 : a.n0 % 2 ^ 58 + s8 / 2 ^ 57 = t0
  have b1 : s1 < 2 ^ 63 + 2 ^ 6 := by omega
  have b2 : s2 < 2 ^ 63 + 2 ^ 6 := by omega
  have b3 : s3 < 2 ^ 63 + 2 ^ 6 := by omega
  have b4 : s4 < 2 ^ 63 + 2 ^ 6 := by omega
  have b5 : s5 < 2 ^ 63 + 2 ^ 6 := by omega
  have b6 : s6 < 2 ^ 63 + 2 ^ 6 := by omega
  have b7 : s7 < 2 ^ 63 + 2 ^ 6 := by omega
  have b8 : s8 < 2 ^ 63 + 2 ^ 6 := by omega
  have bt0 : t0 < 2 ^ 58 + 2 ^ 7 := by omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

theorem feNormWeakIR_correct (a : Fe) (ha : FeLimbsLt a (2 ^ 62)) :
    (evalFeNormWeakIR a).toNat % P = a.toNat % P ∧
    (evalFeNormWeakIR a).WeakNorm ∧
    feCarryScheduleNoU64Overflow feNormWeakSchedule a := by
  have ha63 : FeLimbsLt a (2 ^ 63) := by
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  have ha64 : a.n0 < 2 ^ 64 ∧ a.n1 < 2 ^ 64 ∧ a.n2 < 2 ^ 64 ∧
              a.n3 < 2 ^ 64 ∧ a.n4 < 2 ^ 64 ∧ a.n5 < 2 ^ 64 ∧
              a.n6 < 2 ^ 64 ∧ a.n7 < 2 ^ 64 ∧ a.n8 < 2 ^ 64 := by
    rcases ha63 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  rw [evalFeNormWeakIR_eq_feNormalizeWeak]
  exact ⟨feNormalizeWeak_mod a,
         feNormalizeWeak_weakNorm a ha64.1 ha64.2.1 ha64.2.2.1 ha64.2.2.2.1
           ha64.2.2.2.2.1 ha64.2.2.2.2.2.1 ha64.2.2.2.2.2.2.1
           ha64.2.2.2.2.2.2.2.1 ha64.2.2.2.2.2.2.2.2,
         feNormWeakIR_no_u64_overflow a ha63⟩

theorem feWeakNorm_toLimbsLt60 {a : Fe} (h : a.WeakNorm) : FeLimbsLt a (2 ^ 60) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold FeLimbsLt B58 B57 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

theorem feWeakNorm_toLimbsLt62 {a : Fe} (h : a.WeakNorm) : FeLimbsLt a (2 ^ 62) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold FeLimbsLt B58 B57 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

/-- Tight output bound for `secp521r1_fe_mul` and `secp521r1_fe_sqr`:
    `n0, n1, n3..n7 < 2^58`, `n2 ≤ 2^58`, `n8 < 2^57`.
    Implies `FeLimbsLt r (2 ^ 59)` (and `< 2^60`), and ensures `2*MASK58 - n[i] ≥ 0`
    and `2*MASK57 - n[8] ≥ 0` so `fe_negate` and `fe_sub` never underflow. -/
def FeMulOut (r : Fe) : Prop :=
  r.n0 < B58 ∧ r.n1 < B58 ∧ r.n2 ≤ B58 ∧
  r.n3 < B58 ∧ r.n4 < B58 ∧ r.n5 < B58 ∧
  r.n6 < B58 ∧ r.n7 < B58 ∧ r.n8 < B57

theorem FeMulOut.toLimbsLt59 {r : Fe} (h : FeMulOut r) : FeLimbsLt r (2 ^ 59) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold FeLimbsLt B58 B57 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

theorem FeMulOut.toLimbsLt60 {r : Fe} (h : FeMulOut r) : FeLimbsLt r (2 ^ 60) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold FeLimbsLt B58 B57 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

/-- Limb bound guaranteeing `2*MASK58 - a.n[0..7]` and `2*MASK57 - a.n[8]` never underflow.
    Strictly contains canonical elements, `FeMulOut`, and outputs of `evalFeNormWeakIR`. -/
def FeNegBound (a : Fe) : Prop :=
  a.n0 ≤ 2 * MASK58 ∧ a.n1 ≤ 2 * MASK58 ∧ a.n2 ≤ 2 * MASK58 ∧
  a.n3 ≤ 2 * MASK58 ∧ a.n4 ≤ 2 * MASK58 ∧ a.n5 ≤ 2 * MASK58 ∧
  a.n6 ≤ 2 * MASK58 ∧ a.n7 ≤ 2 * MASK58 ∧ a.n8 ≤ 2 * MASK57

theorem Fe.Canonical.toNegBound {a : Fe} (h : a.Canonical) : FeNegBound a := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  unfold FeNegBound MASK58 MASK57 B58 B57 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

theorem FeMulOut.toNegBound {a : Fe} (h : FeMulOut a) : FeNegBound a := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold FeNegBound MASK58 MASK57 B58 B57 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

theorem feNormWeakIR_negBound (a : Fe) (ha : FeLimbsLt a (2 ^ 63)) :
    FeNegBound (evalFeNormWeakIR a) := by
  rw [evalFeNormWeakIR_eq_feNormalizeWeak]
  have hrb := carryChain_bounds a
  have hex := carryChain_exact a
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hle : a.toNat < 2 ^ 528 := by unfold Fe.toNat; omega
  have hc : (carryChain a).2 < 2 ^ 7 := by omega
  unfold feNormalizeWeak FeNegBound MASK58 MASK57 B58 B57 at *
  dsimp only at *
  omega

/-- Single full carry-and-wrap pass (9 steps): `0→1→…→8→0`. -/
def feNormPassSchedule : List FeCarryStep :=
  [ ⟨0, 1, .w58⟩, ⟨1, 2, .w58⟩, ⟨2, 3, .w58⟩, ⟨3, 4, .w58⟩,
    ⟨4, 5, .w58⟩, ⟨5, 6, .w58⟩, ⟨6, 7, .w58⟩, ⟨7, 8, .w58⟩,
    ⟨8, 0, .w57⟩ ]

/-- Exact 18-step straight-line carry schedule for `secp521r1_fe_normalize`:
    two consecutive `feNormPassSchedule` passes reduce any `< 2^63` limb element
    into `[0, P]` with `n0..n7 < 2^58, n8 < 2^57`. -/
def feNormFullSchedule : List FeCarryStep :=
  feNormPassSchedule ++ feNormPassSchedule

/-- Straight-line IR evaluator for `secp521r1_fe_normalize`, mirroring the constant-time
    all-ones mask check `(t0 & ... & t7) == MASK58 && t8 == MASK57`. -/
def evalFeNormIR (a : Fe) : Fe :=
  let q := evalFeCarrySchedule feNormFullSchedule a
  if (q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4 &&& q.n5 &&& q.n6 &&& q.n7) == MASK58 &&
     q.n8 == MASK57 then
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else
    q

private theorem evalFeCarrySchedule_append (s1 s2 : List FeCarryStep) (a : Fe) :
    evalFeCarrySchedule (s1 ++ s2) a = evalFeCarrySchedule s2 (evalFeCarrySchedule s1 a) := by
  induction s1 generalizing a with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, evalFeCarrySchedule, ih]

private theorem feCarryScheduleNoU64Overflow_append (s1 s2 : List FeCarryStep) (a : Fe) :
    feCarryScheduleNoU64Overflow s1 a →
    feCarryScheduleNoU64Overflow s2 (evalFeCarrySchedule s1 a) →
    feCarryScheduleNoU64Overflow (s1 ++ s2) a := by
  induction s1 generalizing a with
  | nil => intro _ h2; exact h2
  | cons s ss ih =>
      intro h1 h2
      simp only [List.cons_append, feCarryScheduleNoU64Overflow] at h1 ⊢
      exact ⟨h1.1, ih (evalFeCarryStep a s) h1.2 h2⟩

private theorem evalFeNormPass_eq (a : Fe) :
    evalFeCarrySchedule feNormPassSchedule a =
      let (r, c) := carryChain a
      ⟨r.n0 + c, r.n1, r.n2, r.n3, r.n4, r.n5, r.n6, r.n7, r.n8⟩ := by
  simp only [feNormPassSchedule, evalFeCarrySchedule, evalFeCarryStep,
    FeLimbWidth.base, feLimb, feSetLimb, carryChain]

private theorem feNormPass_no_u64_overflow (a : Fe) (ha : FeLimbsLt a (2 ^ 63)) :
    feCarryScheduleNoU64Overflow feNormPassSchedule a := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [feCarryScheduleNoU64Overflow, feNormPassSchedule, evalFeCarryStep,
    FeLimbWidth.base, feLimb, feSetLimb, FeLimbsLt, B58, B57, B64]
  generalize hs1 : a.n1 + a.n0 / 2 ^ 58 = s1
  generalize hs2 : a.n2 + s1 / 2 ^ 58 = s2
  generalize hs3 : a.n3 + s2 / 2 ^ 58 = s3
  generalize hs4 : a.n4 + s3 / 2 ^ 58 = s4
  generalize hs5 : a.n5 + s4 / 2 ^ 58 = s5
  generalize hs6 : a.n6 + s5 / 2 ^ 58 = s6
  generalize hs7 : a.n7 + s6 / 2 ^ 58 = s7
  generalize hs8 : a.n8 + s7 / 2 ^ 58 = s8
  have b1 : s1 < 2 ^ 63 + 2 ^ 6 := by omega
  have b2 : s2 < 2 ^ 63 + 2 ^ 6 := by omega
  have b3 : s3 < 2 ^ 63 + 2 ^ 6 := by omega
  have b4 : s4 < 2 ^ 63 + 2 ^ 6 := by omega
  have b5 : s5 < 2 ^ 63 + 2 ^ 6 := by omega
  have b6 : s6 < 2 ^ 63 + 2 ^ 6 := by omega
  have b7 : s7 < 2 ^ 63 + 2 ^ 6 := by omega
  have b8 : s8 < 2 ^ 63 + 2 ^ 6 := by omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩⟩

private theorem land_eq_mask58_iff {x y : Nat} (hx : x ≤ MASK58) (hy : y ≤ MASK58) :
    (x &&& y) = MASK58 ↔ x = MASK58 ∧ y = MASK58 := by
  constructor
  · intro h
    have hl : (x &&& y) ≤ x := Nat.and_le_left
    have hr : (x &&& y) ≤ y := Nat.and_le_right
    omega
  · rintro ⟨rfl, rfl⟩
    exact Nat.and_self MASK58

/-- Flagship theorem: `evalFeNormIR` on any input with limbs `< 2^63` produces a canonical
    field element equal to `a.toNat % P`, with zero `uint64_t` overflow throughout all 18 steps. -/
theorem feNormIR_correct (a : Fe) (ha : FeLimbsLt a (2 ^ 63)) :
    (evalFeNormIR a).Canonical ∧
    (evalFeNormIR a).toNat = a.toNat % P ∧
    feCarryScheduleNoU64Overflow feNormFullSchedule a := by
  -- Pass 1
  have hnov1 := feNormPass_no_u64_overflow a ha
  have hw_eq := evalFeNormPass_eq a
  have hr1_ex := carryChain_exact a
  have hr1_b := carryChain_bounds a
  have ha_val : a.toNat < 2 ^ 528 := by
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    unfold Fe.toNat; omega
  generalize hcc1 : carryChain a = cc1 at hw_eq hr1_ex hr1_b
  rcases cc1 with ⟨r1, c1⟩
  dsimp only at hw_eq hr1_ex hr1_b
  have hc1_lt : c1 < 2 ^ 7 := by omega
  let w : Fe := ⟨r1.n0 + c1, r1.n1, r1.n2, r1.n3, r1.n4, r1.n5, r1.n6, r1.n7, r1.n8⟩
  have hw_limbs : FeLimbsLt w (2 ^ 63) := by
    rcases hr1_b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    unfold FeLimbsLt w B58 B57 at *
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  have hw_toNat : w.toNat = r1.toNat + c1 := by
    unfold Fe.toNat w; dsimp only; omega
  have hr1_le_P : r1.toNat ≤ P := by
    rcases hr1_b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    unfold Fe.toNat B58 B57 P at *; omega
  have hw_le : w.toNat ≤ P + 127 := by omega
  have hw_mod : w.toNat % P = a.toNat % P := by
    rw [hw_toNat, ← hr1_ex, Nat.mul_comm c1 (2 ^ 521), mersenne_fold]
  -- Pass 2
  have hnov2 := feNormPass_no_u64_overflow w hw_limbs
  have hnov_full : feCarryScheduleNoU64Overflow feNormFullSchedule a := by
    apply feCarryScheduleNoU64Overflow_append feNormPassSchedule feNormPassSchedule a hnov1
    rw [hw_eq]
    exact hnov2
  have hq_sched : evalFeCarrySchedule feNormFullSchedule a = evalFeCarrySchedule feNormPassSchedule w := by
    unfold feNormFullSchedule
    rw [evalFeCarrySchedule_append, hw_eq]
  have hq_eq := evalFeNormPass_eq w
  have hr2_ex := carryChain_exact w
  have hr2_b := carryChain_bounds w
  generalize hcc2 : carryChain w = cc2 at hq_eq hr2_ex hr2_b
  rcases cc2 with ⟨r2, c2⟩
  dsimp only at hq_eq hr2_ex hr2_b
  let q : Fe := ⟨r2.n0 + c2, r2.n1, r2.n2, r2.n3, r2.n4, r2.n5, r2.n6, r2.n7, r2.n8⟩
  have hq_toNat : q.toNat = r2.toNat + c2 := by
    unfold Fe.toNat q; dsimp only; omega
  have hc2_le1 : c2 ≤ 1 := by unfold P at hw_le; omega
  have hq_bounds :
      q.n0 < B58 ∧ q.n1 < B58 ∧ q.n2 < B58 ∧ q.n3 < B58 ∧
      q.n4 < B58 ∧ q.n5 < B58 ∧ q.n6 < B58 ∧ q.n7 < B58 ∧ q.n8 < B57 ∧
      q.toNat ≤ P := by
    rcases hr2_b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    have hr2_le_P : r2.toNat ≤ P := by unfold Fe.toNat B58 B57 P at *; omega
    by_cases hc2 : c2 = 0
    · unfold q B58 B57 P at *; dsimp only; omega
    · have hc2_eq1 : c2 = 1 := by omega
      have hr2_small : r2.toNat ≤ 126 := by unfold P at hw_le; omega
      have hr2_n0_small : r2.n0 ≤ 126 := by unfold Fe.toNat at hr2_small; omega
      unfold q B58 B57 P at *; dsimp only; omega
  have hq_mod : q.toNat % P = a.toNat % P := by
    rw [← hw_mod, hq_toNat, ← hr2_ex, Nat.mul_comm c2 (2 ^ 521), mersenne_fold]
  -- All-ones bitwise-AND check
  rcases hq_bounds with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, hq_le_P⟩
  have hle0 : q.n0 ≤ MASK58 := by unfold MASK58; omega
  have hle1 : q.n1 ≤ MASK58 := by unfold MASK58; omega
  have hle2 : q.n2 ≤ MASK58 := by unfold MASK58; omega
  have hle3 : q.n3 ≤ MASK58 := by unfold MASK58; omega
  have hle4 : q.n4 ≤ MASK58 := by unfold MASK58; omega
  have hle5 : q.n5 ≤ MASK58 := by unfold MASK58; omega
  have hle6 : q.n6 ≤ MASK58 := by unfold MASK58; omega
  have hle7 : q.n7 ≤ MASK58 := by unfold MASK58; omega
  have hland_le : ∀ x y : Nat, x ≤ MASK58 → (x &&& y) ≤ MASK58 := by
    intro x y hx; exact Nat.le_trans Nat.and_le_left hx
  have ha01 : (q.n0 &&& q.n1) ≤ MASK58 := hland_le _ _ hle0
  have ha02 : (q.n0 &&& q.n1 &&& q.n2) ≤ MASK58 := hland_le _ _ ha01
  have ha03 : (q.n0 &&& q.n1 &&& q.n2 &&& q.n3) ≤ MASK58 := hland_le _ _ ha02
  have ha04 : (q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4) ≤ MASK58 := hland_le _ _ ha03
  have ha05 : (q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4 &&& q.n5) ≤ MASK58 := hland_le _ _ ha04
  have ha06 : (q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4 &&& q.n5 &&& q.n6) ≤ MASK58 := hland_le _ _ ha05
  have hland_iff :
      (q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4 &&& q.n5 &&& q.n6 &&& q.n7) = MASK58 ↔
      q.n0 = MASK58 ∧ q.n1 = MASK58 ∧ q.n2 = MASK58 ∧ q.n3 = MASK58 ∧
      q.n4 = MASK58 ∧ q.n5 = MASK58 ∧ q.n6 = MASK58 ∧ q.n7 = MASK58 := by
    rw [land_eq_mask58_iff ha06 hle7, land_eq_mask58_iff ha05 hle6,
        land_eq_mask58_iff ha04 hle5, land_eq_mask58_iff ha03 hle4,
        land_eq_mask58_iff ha02 hle3, land_eq_mask58_iff ha01 hle2,
        land_eq_mask58_iff hle0 hle1]
    simp only [and_assoc]
  have hall_iff :
      ((q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4 &&& q.n5 &&& q.n6 &&& q.n7) = MASK58 ∧
       q.n8 = MASK57) ↔ q.toNat = P := by
    rw [hland_iff]
    unfold Fe.toNat MASK58 MASK57 B58 B57 P at *
    omega
  unfold evalFeNormIR
  rw [hq_sched, hq_eq]
  dsimp only
  change (if (q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4 &&& q.n5 &&& q.n6 &&& q.n7) == MASK58 &&
             q.n8 == MASK57 then Fe.mk 0 0 0 0 0 0 0 0 0 else q).Canonical ∧
         (if (q.n0 &&& q.n1 &&& q.n2 &&& q.n3 &&& q.n4 &&& q.n5 &&& q.n6 &&& q.n7) == MASK58 &&
             q.n8 == MASK57 then Fe.mk 0 0 0 0 0 0 0 0 0 else q).toNat = a.toNat % P ∧
         feCarryScheduleNoU64Overflow feNormFullSchedule a
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hq_eq_P : q.toNat = P := hall_iff.mp hcond
    refine ⟨?_, ?_, hnov_full⟩
    · unfold Fe.Canonical Fe.toNat B58 B57 P; dsimp only; omega
    · rw [← hq_mod, hq_eq_P, Nat.mod_self]; rfl
  · rename_i hcond
    have hq_ne_P : q.toNat ≠ P := by
      intro heq
      have ⟨h1, h2⟩ := hall_iff.mpr heq
      apply hcond
      simp [h1, h2]
    have hq_lt_P : q.toNat < P := by omega
    refine ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, hq_lt_P⟩, ?_, hnov_full⟩
    rw [← hq_mod, Nat.mod_eq_of_lt hq_lt_P]

/-- Raw 9-limb subtraction from `2 * P` before weak normalization. -/
def feNegateRaw (a : Fe) : Fe :=
  ⟨2 * MASK58 - a.n0, 2 * MASK58 - a.n1, 2 * MASK58 - a.n2,
   2 * MASK58 - a.n3, 2 * MASK58 - a.n4, 2 * MASK58 - a.n5,
   2 * MASK58 - a.n6, 2 * MASK58 - a.n7, 2 * MASK57 - a.n8⟩

/-- Straight-line IR evaluator for `secp521r1_fe_negate`. -/
def evalFeNegateIR (a : Fe) : Fe :=
  evalFeCarrySchedule feNormWeakSchedule (feNegateRaw a)

/-- Flagship theorem: `evalFeNegateIR` on any input satisfying `FeNegBound` has zero
    unsigned underflow, zero `uint64_t` overflow throughout `feNormWeakSchedule`,
    negates `a` modulo `P`, and preserves both `WeakNorm` and `FeNegBound`. -/
theorem feNegateIR_correct (a : Fe) (ha : FeNegBound a) :
    (evalFeNegateIR a).toNat % P = (P - a.toNat % P) % P ∧
    ((evalFeNegateIR a).toNat + a.toNat) % P = 0 ∧
    (evalFeNegateIR a).WeakNorm ∧
    FeNegBound (evalFeNegateIR a) ∧
    feCarryScheduleNoU64Overflow feNormWeakSchedule (feNegateRaw a) := by
  have hraw_lt62 : FeLimbsLt (feNegateRaw a) (2 ^ 62) := by
    unfold feNegateRaw FeLimbsLt MASK58 MASK57 B58 B57
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  have hraw_lt63 : FeLimbsLt (feNegateRaw a) (2 ^ 63) := by
    rcases hraw_lt62 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  have hnw := feNormWeakIR_correct (feNegateRaw a) hraw_lt62
  have hnb := feNormWeakIR_negBound (feNegateRaw a) hraw_lt63
  have hsum_2P : (feNegateRaw a).toNat + a.toNat = 2 * P := by
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    unfold feNegateRaw Fe.toNat MASK58 MASK57 B58 B57 P at *
    dsimp only
    omega
  have hmod_eq : (evalFeNegateIR a).toNat % P = (feNegateRaw a).toNat % P := hnw.1
  have hcancel : ((evalFeNegateIR a).toNat + a.toNat) % P = 0 := by
    rw [Nat.add_mod, hmod_eq, ← Nat.add_mod, hsum_2P]
    have h2p : 2 * P = 0 + P * 2 := by omega
    rw [h2p, Nat.add_mul_mod_self_left]
    exact Nat.zero_mod P
  have hneg_mod : (evalFeNegateIR a).toNat % P = (P - a.toNat % P) % P := by
    have ha_lt : a.toNat % P < P := Nat.mod_lt _ P_pos
    have hr_lt : (evalFeNegateIR a).toNat % P < P := Nat.mod_lt _ P_pos
    rw [Nat.add_mod] at hcancel
    by_cases ha0 : a.toNat % P = 0
    · rw [ha0] at hcancel ⊢
      rw [Nat.add_zero, Nat.mod_mod] at hcancel
      rw [Nat.sub_zero, Nat.mod_self]
      exact hcancel
    · have hlt_2P : (evalFeNegateIR a).toNat % P + a.toNat % P < 2 * P := by omega
      have hge_P : (evalFeNegateIR a).toNat % P + a.toNat % P ≥ P := by
        by_cases hlt : (evalFeNegateIR a).toNat % P + a.toNat % P < P
        · have := Nat.mod_eq_of_lt hlt
          omega
        · omega
      have hsum_eq_P : (evalFeNegateIR a).toNat % P + a.toNat % P = P := by
        have hsub : ((evalFeNegateIR a).toNat % P + a.toNat % P - P) + P * 1 =
            (evalFeNegateIR a).toNat % P + a.toNat % P := by omega
        rw [← hsub, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega)] at hcancel
        omega
      have hr_eq : (evalFeNegateIR a).toNat % P = P - a.toNat % P := by omega
      rw [hr_eq]
      exact (Nat.mod_eq_of_lt (show P - a.toNat % P < P by omega)).symm
  exact ⟨hneg_mod, hcancel, hnw.2.1, hnb, hnw.2.2⟩

/-- Raw 9-limb subtraction `a + (2*P - b)` before weak normalization. -/
def feSubRaw (a b : Fe) : Fe :=
  ⟨a.n0 + (2 * MASK58 - b.n0), a.n1 + (2 * MASK58 - b.n1), a.n2 + (2 * MASK58 - b.n2),
   a.n3 + (2 * MASK58 - b.n3), a.n4 + (2 * MASK58 - b.n4), a.n5 + (2 * MASK58 - b.n5),
   a.n6 + (2 * MASK58 - b.n6), a.n7 + (2 * MASK58 - b.n7), a.n8 + (2 * MASK57 - b.n8)⟩

/-- Straight-line IR evaluator for `secp521r1_fe_sub`. -/
def evalFeSubIR (a b : Fe) : Fe :=
  evalFeCarrySchedule feNormWeakSchedule (feSubRaw a b)

/-- Flagship theorem: `evalFeSubIR` on `a` with limbs `< 2^61` and `b` satisfying `FeNegBound`
    has zero underflow, zero `uint64_t` overflow throughout, computes `a - b (mod P)`,
    and preserves both `WeakNorm` and `FeNegBound`. -/
theorem feSubIR_correct (a b : Fe) (ha : FeLimbsLt a (2 ^ 61)) (hb : FeNegBound b) :
    ((evalFeSubIR a b).toNat + b.toNat) % P = a.toNat % P ∧
    (evalFeSubIR a b).toNat % P = (a.toNat % P + (P - b.toNat % P)) % P ∧
    (evalFeSubIR a b).WeakNorm ∧
    FeNegBound (evalFeSubIR a b) ∧
    FeLimbsLt (feSubRaw a b) B64 ∧
    feCarryScheduleNoU64Overflow feNormWeakSchedule (feSubRaw a b) := by
  have hraw_lt62 : FeLimbsLt (feSubRaw a b) (2 ^ 62) := by
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    unfold feSubRaw FeLimbsLt MASK58 MASK57 B58 B57 at *
    dsimp only
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  have hraw_lt63 : FeLimbsLt (feSubRaw a b) (2 ^ 63) := by
    rcases hraw_lt62 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  have hraw_lt64 : FeLimbsLt (feSubRaw a b) B64 := by
    rcases hraw_lt62 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    unfold B64
    exact ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩
  have hnw := feNormWeakIR_correct (feSubRaw a b) hraw_lt62
  have hnb := feNormWeakIR_negBound (feSubRaw a b) hraw_lt63
  have hsum_2P : (feSubRaw a b).toNat + b.toNat = a.toNat + 2 * P := by
    rcases hb with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    unfold feSubRaw Fe.toNat MASK58 MASK57 B58 B57 P at *
    dsimp only
    omega
  have hmod_eq : (evalFeSubIR a b).toNat % P = (feSubRaw a b).toNat % P := hnw.1
  have hadd_b : ((evalFeSubIR a b).toNat + b.toNat) % P = a.toNat % P := by
    rw [Nat.add_mod, hmod_eq, ← Nat.add_mod, hsum_2P, Nat.mul_comm 2 P, Nat.add_mul_mod_self_left]
  have hsub_mod : (evalFeSubIR a b).toNat % P = (a.toNat % P + (P - b.toNat % P)) % P := by
    have hb_lt : b.toNat % P < P := Nat.mod_lt _ P_pos
    have hr_lt : (evalFeSubIR a b).toNat % P < P := Nat.mod_lt _ P_pos
    have h1 : ((evalFeSubIR a b).toNat % P + b.toNat % P) % P = a.toNat % P := by
      rw [← Nat.add_mod]; exact hadd_b
    calc (evalFeSubIR a b).toNat % P
        = ((evalFeSubIR a b).toNat % P + P * 1) % P := by
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt]
      _ = ((evalFeSubIR a b).toNat % P + b.toNat % P + (P - b.toNat % P)) % P := by
            congr 1; omega
      _ = (((evalFeSubIR a b).toNat % P + b.toNat % P) % P + (P - b.toNat % P) % P) % P := by
            rw [Nat.add_mod]
      _ = (a.toNat % P + (P - b.toNat % P) % P) % P := by rw [h1]
      _ = (a.toNat % P % P + (P - b.toNat % P) % P) % P := by rw [Nat.mod_mod]
      _ = (a.toNat % P + (P - b.toNat % P)) % P := by rw [← Nat.add_mod]
  exact ⟨hadd_b, hsub_mod, hnw.2.1, hnb, hraw_lt64, hnw.2.2⟩

/-- One weighted product term `(coeff * a[aIdx]) * b[bIdx]` in a field column. -/
structure FeTerm where
  coeff : Nat
  aIdx  : Nat
  bIdx  : Nat
  deriving Repr, DecidableEq

/-- 9-column schedule for 9x58-bit Mersenne field multiplication (`2^521 == 1 mod P`).
    Columns 0..8 each contain 9 terms (81 total products): `coeff = 1` when `i + j < 9`
    and `coeff = 2` when `i + j >= 9`. -/
def feMulColsIR : List (List FeTerm) :=
  [ [ ⟨1, 0, 0⟩, ⟨2, 1, 8⟩, ⟨2, 2, 7⟩, ⟨2, 3, 6⟩, ⟨2, 4, 5⟩,
      ⟨2, 5, 4⟩, ⟨2, 6, 3⟩, ⟨2, 7, 2⟩, ⟨2, 8, 1⟩ ],
    [ ⟨1, 0, 1⟩, ⟨1, 1, 0⟩, ⟨2, 2, 8⟩, ⟨2, 3, 7⟩, ⟨2, 4, 6⟩,
      ⟨2, 5, 5⟩, ⟨2, 6, 4⟩, ⟨2, 7, 3⟩, ⟨2, 8, 2⟩ ],
    [ ⟨1, 0, 2⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩, ⟨2, 3, 8⟩, ⟨2, 4, 7⟩,
      ⟨2, 5, 6⟩, ⟨2, 6, 5⟩, ⟨2, 7, 4⟩, ⟨2, 8, 3⟩ ],
    [ ⟨1, 0, 3⟩, ⟨1, 1, 2⟩, ⟨1, 2, 1⟩, ⟨1, 3, 0⟩, ⟨2, 4, 8⟩,
      ⟨2, 5, 7⟩, ⟨2, 6, 6⟩, ⟨2, 7, 5⟩, ⟨2, 8, 4⟩ ],
    [ ⟨1, 0, 4⟩, ⟨1, 1, 3⟩, ⟨1, 2, 2⟩, ⟨1, 3, 1⟩, ⟨1, 4, 0⟩,
      ⟨2, 5, 8⟩, ⟨2, 6, 7⟩, ⟨2, 7, 6⟩, ⟨2, 8, 5⟩ ],
    [ ⟨1, 0, 5⟩, ⟨1, 1, 4⟩, ⟨1, 2, 3⟩, ⟨1, 3, 2⟩, ⟨1, 4, 1⟩,
      ⟨1, 5, 0⟩, ⟨2, 6, 8⟩, ⟨2, 7, 7⟩, ⟨2, 8, 6⟩ ],
    [ ⟨1, 0, 6⟩, ⟨1, 1, 5⟩, ⟨1, 2, 4⟩, ⟨1, 3, 3⟩, ⟨1, 4, 2⟩,
      ⟨1, 5, 1⟩, ⟨1, 6, 0⟩, ⟨2, 7, 8⟩, ⟨2, 8, 7⟩ ],
    [ ⟨1, 0, 7⟩, ⟨1, 1, 6⟩, ⟨1, 2, 5⟩, ⟨1, 3, 4⟩, ⟨1, 4, 3⟩,
      ⟨1, 5, 2⟩, ⟨1, 6, 1⟩, ⟨1, 7, 0⟩, ⟨2, 8, 8⟩ ],
    [ ⟨1, 0, 8⟩, ⟨1, 1, 7⟩, ⟨1, 2, 6⟩, ⟨1, 3, 5⟩, ⟨1, 4, 4⟩,
      ⟨1, 5, 3⟩, ⟨1, 6, 2⟩, ⟨1, 7, 1⟩, ⟨1, 8, 0⟩ ] ]

/-- 9-column symmetric schedule for 9x58-bit Mersenne field squaring (45 unique products).
    Exploits `a[i]*a[j] = a[j]*a[i]` with `coeff in {1, 2, 4}`. -/
def feSqrColsIR : List (List FeTerm) :=
  [ [ ⟨1, 0, 0⟩, ⟨4, 1, 8⟩, ⟨4, 2, 7⟩, ⟨4, 3, 6⟩, ⟨4, 4, 5⟩ ],
    [ ⟨2, 0, 1⟩, ⟨4, 2, 8⟩, ⟨4, 3, 7⟩, ⟨4, 4, 6⟩, ⟨2, 5, 5⟩ ],
    [ ⟨2, 0, 2⟩, ⟨1, 1, 1⟩, ⟨4, 3, 8⟩, ⟨4, 4, 7⟩, ⟨4, 5, 6⟩ ],
    [ ⟨2, 0, 3⟩, ⟨2, 1, 2⟩, ⟨4, 4, 8⟩, ⟨4, 5, 7⟩, ⟨2, 6, 6⟩ ],
    [ ⟨2, 0, 4⟩, ⟨2, 1, 3⟩, ⟨1, 2, 2⟩, ⟨4, 5, 8⟩, ⟨4, 6, 7⟩ ],
    [ ⟨2, 0, 5⟩, ⟨2, 1, 4⟩, ⟨2, 2, 3⟩, ⟨4, 6, 8⟩, ⟨2, 7, 7⟩ ],
    [ ⟨2, 0, 6⟩, ⟨2, 1, 5⟩, ⟨2, 2, 4⟩, ⟨1, 3, 3⟩, ⟨4, 7, 8⟩ ],
    [ ⟨2, 0, 7⟩, ⟨2, 1, 6⟩, ⟨2, 2, 5⟩, ⟨2, 3, 4⟩, ⟨2, 8, 8⟩ ],
    [ ⟨2, 0, 8⟩, ⟨2, 1, 7⟩, ⟨2, 2, 6⟩, ⟨2, 3, 5⟩, ⟨1, 4, 4⟩ ] ]

/-- Evaluate a single field term `(coeff * a[aIdx]) * b[bIdx]`. -/
def evalFeTerm (a b : Fe) (t : FeTerm) : Nat :=
  (t.coeff * feLimb a t.aIdx) * feLimb b t.bIdx

/-- Evaluate a column's list of terms left-to-right. -/
def evalFeTermList (a b : Fe) : List FeTerm → Nat
  | [] => 0
  | t :: ts => evalFeTerm a b t + evalFeTermList a b ts

/-- Evaluate a column's list of terms via a balanced 2-way tree sum,
    matching the emitted C99 reduction tree for optimal ILP. -/
def evalFeTermTree (a b : Fe) : List FeTerm → Nat
  | [] => 0
  | [t] => evalFeTerm a b t
  | [t0, t1] => evalFeTerm a b t0 + evalFeTerm a b t1
  | [t0, t1, t2] => (evalFeTerm a b t0 + evalFeTerm a b t1) + evalFeTerm a b t2
  | t0 :: t1 :: t2 :: t3 :: rest =>
      let ts := t0 :: t1 :: t2 :: t3 :: rest
      let mid := ts.length / 2
      evalFeTermTree a b (ts.take mid) + evalFeTermTree a b (ts.drop mid)
termination_by ts => ts.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private theorem evalFeTermList_append (a b : Fe) (xs ys : List FeTerm) :
    evalFeTermList a b (xs ++ ys) = evalFeTermList a b xs + evalFeTermList a b ys := by
  induction xs with
  | nil => simp [evalFeTermList]
  | cons x xs ih => simp [evalFeTermList, ih, Nat.add_assoc]

theorem evalFeTermTree_eq_list (a b : Fe) : ∀ ts : List FeTerm,
    evalFeTermTree a b ts = evalFeTermList a b ts
  | [] => by simp [evalFeTermTree, evalFeTermList]
  | [_] => by simp [evalFeTermTree, evalFeTermList]
  | [_, _] => by simp [evalFeTermTree, evalFeTermList]
  | [_, _, _] => by simp [evalFeTermTree, evalFeTermList, Nat.add_assoc]
  | t0 :: t1 :: t2 :: t3 :: rest => by
      let ts := t0 :: t1 :: t2 :: t3 :: rest
      let mid := ts.length / 2
      have ih1 := evalFeTermTree_eq_list a b (ts.take mid)
      have ih2 := evalFeTermTree_eq_list a b (ts.drop mid)
      unfold evalFeTermTree
      dsimp only
      change evalFeTermTree a b (ts.take mid) + evalFeTermTree a b (ts.drop mid) = evalFeTermList a b ts
      rw [ih1, ih2, ← evalFeTermList_append, List.take_append_drop]
termination_by ts => ts.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Sum of term weights in a field column. -/
def feColWeight : List FeTerm → Nat
  | [] => 0
  | tm :: ts => tm.coeff + feColWeight ts

/-- Evaluate a 9-column field schedule into 9 independent parallel column sums `s0..s8`. -/
def evalFeColsRaw (cols : List (List FeTerm)) (a b : Fe) : Fe :=
  match cols with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8] =>
      ⟨ evalFeTermTree a b c0,
        evalFeTermTree a b c1,
        evalFeTermTree a b c2,
        evalFeTermTree a b c3,
        evalFeTermTree a b c4,
        evalFeTermTree a b c5,
        evalFeTermTree a b c6,
        evalFeTermTree a b c7,
        evalFeTermTree a b c8 ⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Straight-line carry propagation + Mersenne wrap for parallel-column `fe_mul` / `fe_sqr`.
    Propagates `s0..s8` sequentially, wraps `s8' / 2^57` into `o0`, propagates into `o1` and `o2`,
    producing `FeMulOut` (`o0, o1, o3..o7 < 2^58`, `o2 ≤ 2^58`, `o8 < 2^57`). -/
def evalFeColsCarryWrap (raw : Fe) : Fe :=
  let (o, w) := carryChain raw
  let c0 := w + o.n0
  let o0' := c0 % B58
  let c1 := c0 / B58 + o.n1
  let o1' := c1 % B58
  let o2' := o.n2 + c1 / B58
  ⟨o0', o1', o2', o.n3, o.n4, o.n5, o.n6, o.n7, o.n8⟩

/-- Overflow-freedom predicate for a parallel-column 9x58-bit field schedule on inputs `a, b`:
    1. Every pre-shifted operand `coeff * a[i]` and right operand `b[j]` fits in `uint64_t` (`< 2^64`).
    2. Every 64x64->128 product term fits in `uint128_t` (`< 2^128`).
    3. Every independent column sum `s0..s8` fits in `uint128_t` (`< 2^128`), so every
       sub-sum in the balanced 2-way reduction tree also fits in `uint128_t`.
    4. Every propagated column sum `s1'..s8'` and wrap accumulator `c0` fits in `uint128_t` (`< 2^128`).
    5. Wrapped carry `c0 / B58`, `c1`, and final `o2'` fit in `uint64_t` (`< 2^64`). -/
def feColsParNoOverflow (cols : List (List FeTerm)) (a b : Fe) : Prop :=
  (∀ col ∈ cols, ∀ tm ∈ col,
    tm.coeff * feLimb a tm.aIdx < B64 ∧
    feLimb b tm.bIdx < B64 ∧
    evalFeTerm a b tm < B128) ∧
  let raw := evalFeColsRaw cols a b
  let s0 := raw.n0
  let s1 := raw.n1
  let s2 := raw.n2
  let s3 := raw.n3
  let s4 := raw.n4
  let s5 := raw.n5
  let s6 := raw.n6
  let s7 := raw.n7
  let s8 := raw.n8
  let s1' := s1 + s0 / B58
  let s2' := s2 + s1' / B58
  let s3' := s3 + s2' / B58
  let s4' := s4 + s3' / B58
  let s5' := s5 + s4' / B58
  let s6' := s6 + s5' / B58
  let s7' := s7 + s6' / B58
  let s8' := s8 + s7' / B58
  let c0 := s8' / B57 + s0 % B58
  let c1 := c0 / B58 + s1' % B58
  let o2' := s2' % B58 + c1 / B58
  s0 < B128 ∧ s1 < B128 ∧ s2 < B128 ∧ s3 < B128 ∧ s4 < B128 ∧
  s5 < B128 ∧ s6 < B128 ∧ s7 < B128 ∧ s8 < B128 ∧
  s1' < B128 ∧ s2' < B128 ∧ s3' < B128 ∧ s4' < B128 ∧
  s5' < B128 ∧ s6' < B128 ∧ s7' < B128 ∧ s8' < B128 ∧
  c0 < B128 ∧ c0 / B58 < B64 ∧ c1 < B64 ∧ o2' < B64

/-- Full parallel-column IR evaluator for `secp521r1_fe_mul` (no input `fe_normalize_weak`). -/
def evalFeMulIR (a b : Fe) : Fe :=
  evalFeColsCarryWrap (evalFeColsRaw feMulColsIR a b)

/-- Full parallel-column IR evaluator for `secp521r1_fe_sqr` (no input `fe_normalize_weak`). -/
def evalFeSqrIR (a : Fe) : Fe :=
  evalFeColsCarryWrap (evalFeColsRaw feSqrColsIR a a)

theorem evalFeColsRaw_mul_eq (a b : Fe) :
    evalFeColsRaw feMulColsIR a b = Field.feMulCols a b := by
  simp only [evalFeColsRaw, feMulColsIR, evalFeTermTree_eq_list, evalFeTermList, evalFeTerm,
    feLimb, Field.feMulCols]
  congr 1 <;> grind

theorem evalFeColsRaw_sqr_eq (a : Fe) :
    evalFeColsRaw feSqrColsIR a a = Field.feMulCols a a := by
  have hsym := feSqr_cols_eq_feMul_cols a
  rcases hsym with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [evalFeColsRaw, feSqrColsIR, evalFeTermTree_eq_list, evalFeTermList, evalFeTerm,
    feLimb, Field.feMulCols]
  congr 1 <;> grind

private theorem dm_eq_ir (x b : Nat) : x % b + (x / b) * b = x := by
  have := Nat.div_add_mod x b
  rw [Nat.mul_comm] at this
  omega

theorem evalFeColsCarryWrap_mod (raw : Fe) :
    (evalFeColsCarryWrap raw).toNat % P = raw.toNat % P := by
  unfold evalFeColsCarryWrap
  have hex := carryChain_exact raw
  generalize carryChain raw = cc at hex ⊢
  rcases cc with ⟨o, w⟩
  dsimp only at hex ⊢
  have hwrap :
      (Fe.mk ((w + o.n0) % B58) (((w + o.n0) / B58 + o.n1) % B58)
        (o.n2 + ((w + o.n0) / B58 + o.n1) / B58)
        o.n3 o.n4 o.n5 o.n6 o.n7 o.n8).toNat = o.toNat + w := by
    unfold Fe.toNat B58
    dsimp only
    have hdm0 := dm_eq_ir (w + o.n0) (2 ^ 58)
    have hdm1 := dm_eq_ir ((w + o.n0) / 2 ^ 58 + o.n1) (2 ^ 58)
    omega
  rw [hwrap, ← hex, Nat.mul_comm w (2 ^ 521), mersenne_fold]

private theorem feLimb_lt_of_limbsLt {a : Fe} {B : Nat} (hB : 0 < B)
    (ha : FeLimbsLt a B) (i : Nat) : feLimb a i < B := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold feLimb
  split <;> omega

private theorem evalFeTerm_le_120 (a b : Fe)
    (ha : FeLimbsLt a (2 ^ 60)) (hb : FeLimbsLt b (2 ^ 60)) (tm : FeTerm) :
    evalFeTerm a b tm ≤ tm.coeff * 2 ^ 120 := by
  have hai : feLimb a tm.aIdx < 2 ^ 60 := feLimb_lt_of_limbsLt (by omega) ha tm.aIdx
  have hbj : feLimb b tm.bIdx < 2 ^ 60 := feLimb_lt_of_limbsLt (by omega) hb tm.bIdx
  have hprod : feLimb a tm.aIdx * feLimb b tm.bIdx ≤ 2 ^ 120 := by
    calc feLimb a tm.aIdx * feLimb b tm.bIdx
        ≤ 2 ^ 60 * 2 ^ 60 := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 ^ 120 := by omega
  unfold evalFeTerm
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left tm.coeff hprod

private theorem evalFeTermTree_le_120 (a b : Fe)
    (ha : FeLimbsLt a (2 ^ 60)) (hb : FeLimbsLt b (2 ^ 60)) (ts : List FeTerm) :
    evalFeTermTree a b ts ≤ feColWeight ts * 2 ^ 120 := by
  rw [evalFeTermTree_eq_list]
  induction ts with
  | nil => simp [evalFeTermList, feColWeight]
  | cons tm ts ih =>
      simp only [evalFeTermList, feColWeight, Nat.add_mul]
      have ht := evalFeTerm_le_120 a b ha hb tm
      omega

private theorem feMulColsIR_coeff_le_4 :
    ∀ col ∈ feMulColsIR, ∀ tm ∈ col, tm.coeff ≤ 4 := by
  decide

private theorem feSqrColsIR_coeff_le_4 :
    ∀ col ∈ feSqrColsIR, ∀ tm ∈ col, tm.coeff ≤ 4 := by
  decide

private theorem feMulColsIR_weight_le_17 :
    ∀ col ∈ feMulColsIR, feColWeight col ≤ 17 := by
  decide

private theorem feSqrColsIR_weight_le_17 :
    ∀ col ∈ feSqrColsIR, feColWeight col ≤ 17 := by
  decide

private theorem evalFeColsCarryWrap_bounds (raw : Fe)
    (h0 : raw.n0 < 2 ^ 125) (h1 : raw.n1 < 2 ^ 125) (h2 : raw.n2 < 2 ^ 125)
    (h3 : raw.n3 < 2 ^ 125) (h4 : raw.n4 < 2 ^ 125) (h5 : raw.n5 < 2 ^ 125)
    (h6 : raw.n6 < 2 ^ 125) (h7 : raw.n7 < 2 ^ 125) (h8 : raw.n8 < 2 ^ 125) :
    FeMulOut (evalFeColsCarryWrap raw) ∧
    let s0 := raw.n0
    let s1 := raw.n1
    let s2 := raw.n2
    let s3 := raw.n3
    let s4 := raw.n4
    let s5 := raw.n5
    let s6 := raw.n6
    let s7 := raw.n7
    let s8 := raw.n8
    let s1' := s1 + s0 / B58
    let s2' := s2 + s1' / B58
    let s3' := s3 + s2' / B58
    let s4' := s4 + s3' / B58
    let s5' := s5 + s4' / B58
    let s6' := s6 + s5' / B58
    let s7' := s7 + s6' / B58
    let s8' := s8 + s7' / B58
    let c0 := s8' / B57 + s0 % B58
    let c1 := c0 / B58 + s1' % B58
    let o2' := s2' % B58 + c1 / B58
    s0 < B128 ∧ s1 < B128 ∧ s2 < B128 ∧ s3 < B128 ∧ s4 < B128 ∧
    s5 < B128 ∧ s6 < B128 ∧ s7 < B128 ∧ s8 < B128 ∧
    s1' < B128 ∧ s2' < B128 ∧ s3' < B128 ∧ s4' < B128 ∧
    s5' < B128 ∧ s6' < B128 ∧ s7' < B128 ∧ s8' < B128 ∧
    c0 < B128 ∧ c0 / B58 < B64 ∧ c1 < B64 ∧ o2' < B64 := by
  unfold evalFeColsCarryWrap carryChain FeMulOut B58 B57 B64 B128
  dsimp only
  generalize hs1 : raw.n1 + raw.n0 / 2 ^ 58 = s1'
  generalize hs2 : raw.n2 + s1' / 2 ^ 58 = s2'
  generalize hs3 : raw.n3 + s2' / 2 ^ 58 = s3'
  generalize hs4 : raw.n4 + s3' / 2 ^ 58 = s4'
  generalize hs5 : raw.n5 + s4' / 2 ^ 58 = s5'
  generalize hs6 : raw.n6 + s5' / 2 ^ 58 = s6'
  generalize hs7 : raw.n7 + s6' / 2 ^ 58 = s7'
  generalize hs8 : raw.n8 + s7' / 2 ^ 58 = s8'
  generalize hc0 : s8' / 2 ^ 57 + raw.n0 % 2 ^ 58 = c0
  generalize hc1 : c0 / 2 ^ 58 + s1' % 2 ^ 58 = c1
  have b1 : s1' < 2 ^ 126 := by omega
  have b2 : s2' < 2 ^ 126 := by omega
  have b3 : s3' < 2 ^ 126 := by omega
  have b4 : s4' < 2 ^ 126 := by omega
  have b5 : s5' < 2 ^ 126 := by omega
  have b6 : s6' < 2 ^ 126 := by omega
  have b7 : s7' < 2 ^ 126 := by omega
  have b8 : s8' < 2 ^ 126 := by omega
  have bc0 : c0 < 2 ^ 70 := by omega
  have bc1 : c1 < 2 ^ 58 + 2 ^ 12 := by omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega,
           by omega, by omega, by omega, by omega⟩⟩

private theorem feColsPar_bounds_and_noOverflow
    (cols : List (List FeTerm)) (a b : Fe)
    (ha : FeLimbsLt a (2 ^ 60)) (hb : FeLimbsLt b (2 ^ 60))
    (hlen : cols.length = 9)
    (hcoeff : ∀ col ∈ cols, ∀ tm ∈ col, tm.coeff ≤ 4)
    (hweight : ∀ col ∈ cols, feColWeight col ≤ 17) :
    FeMulOut (evalFeColsCarryWrap (evalFeColsRaw cols a b)) ∧
    feColsParNoOverflow cols a b := by
  have hterms : ∀ col ∈ cols, ∀ tm ∈ col,
      tm.coeff * feLimb a tm.aIdx < B64 ∧
      feLimb b tm.bIdx < B64 ∧
      evalFeTerm a b tm < B128 := by
    intro col hcol tm htm
    have hc := hcoeff col hcol tm htm
    have hal := feLimb_lt_of_limbsLt (by omega) ha tm.aIdx
    have hbl := feLimb_lt_of_limbsLt (by omega) hb tm.bIdx
    have hmul_lt : tm.coeff * feLimb a tm.aIdx < 2 ^ 64 :=
      calc tm.coeff * feLimb a tm.aIdx
          ≤ 4 * feLimb a tm.aIdx := Nat.mul_le_mul_right _ hc
        _ < 2 ^ 64 := by omega
    have hprod_lt : evalFeTerm a b tm < 2 ^ 128 :=
      calc evalFeTerm a b tm
          ≤ tm.coeff * 2 ^ 120 := evalFeTerm_le_120 a b ha hb tm
        _ ≤ 4 * 2 ^ 120 := Nat.mul_le_mul_right _ hc
        _ < 2 ^ 128 := by omega
    unfold B64 B128
    exact ⟨hmul_lt, by omega, hprod_lt⟩
  have hcol_lt : ∀ col ∈ cols, evalFeTermTree a b col < 2 ^ 125 := by
    intro col hcol
    have hw := hweight col hcol
    calc evalFeTermTree a b col
        ≤ feColWeight col * 2 ^ 120 := evalFeTermTree_le_120 a b ha hb col
      _ ≤ 17 * 2 ^ 120 := Nat.mul_le_mul_right _ hw
      _ < 2 ^ 125 := by omega
  rcases cols with _ | ⟨c0, _ | ⟨c1, _ | ⟨c2, _ | ⟨c3, _ | ⟨c4, _ | ⟨c5, _ | ⟨c6, _ | ⟨c7, _ | ⟨c8, _ | _⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_nil, List.length_cons] at hlen <;> try omega
  have hraw := evalFeColsCarryWrap_bounds (evalFeColsRaw [c0, c1, c2, c3, c4, c5, c6, c7, c8] a b)
    (hcol_lt c0 (by simp)) (hcol_lt c1 (by simp)) (hcol_lt c2 (by simp))
    (hcol_lt c3 (by simp)) (hcol_lt c4 (by simp)) (hcol_lt c5 (by simp))
    (hcol_lt c6 (by simp)) (hcol_lt c7 (by simp)) (hcol_lt c8 (by simp))
  exact ⟨hraw.1, hterms, hraw.2⟩

/-- Flagship theorem: `evalFeMulIR` on any inputs with limbs `< 2^60` is exact mod `P`,
    produces tight `FeMulOut` bounds, and has zero 64-bit/128-bit overflow throughout. -/
theorem feMulIR_correct (a b : Fe) (ha : FeLimbsLt a (2 ^ 60)) (hb : FeLimbsLt b (2 ^ 60)) :
    (evalFeMulIR a b).toNat % P = (a.toNat * b.toNat) % P ∧
    FeMulOut (evalFeMulIR a b) ∧
    feColsParNoOverflow feMulColsIR a b := by
  have hmod : (evalFeMulIR a b).toNat % P = (a.toNat * b.toNat) % P := by
    unfold evalFeMulIR
    rw [evalFeColsCarryWrap_mod, evalFeColsRaw_mul_eq, feMulCols_mod]
  have hpar := feColsPar_bounds_and_noOverflow feMulColsIR a b ha hb
    (by decide) feMulColsIR_coeff_le_4 feMulColsIR_weight_le_17
  exact ⟨hmod, hpar.1, hpar.2⟩

/-- Flagship theorem: `evalFeSqrIR` on any input with limbs `< 2^60` is exact mod `P`,
    produces tight `FeMulOut` bounds, and has zero 64-bit/128-bit overflow throughout. -/
theorem feSqrIR_correct (a : Fe) (ha : FeLimbsLt a (2 ^ 60)) :
    (evalFeSqrIR a).toNat % P = (a.toNat * a.toNat) % P ∧
    FeMulOut (evalFeSqrIR a) ∧
    feColsParNoOverflow feSqrColsIR a a := by
  have hmod : (evalFeSqrIR a).toNat % P = (a.toNat * a.toNat) % P := by
    unfold evalFeSqrIR
    rw [evalFeColsCarryWrap_mod, evalFeColsRaw_sqr_eq, feMulCols_mod]
  have hpar := feColsPar_bounds_and_noOverflow feSqrColsIR a a ha ha
    (by decide) feSqrColsIR_coeff_le_4 feSqrColsIR_weight_le_17
  exact ⟨hmod, hpar.1, hpar.2⟩

/-! ============================================================================
    Part 2: Verified 9x64-bit Comba Scalar Arithmetic IR (mod N)
    ============================================================================ -/

/-- 9-limb radix-2^64 scalar representation matching `struct secp521r1_scalar`. -/
structure Scalar9 where
  d0 : Nat
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  d6 : Nat
  d7 : Nat
  d8 : Nat
  deriving Repr, DecidableEq

/-- Access the `i`-th 64-bit limb of a `Scalar9`. -/
def Scalar9.limb (a : Scalar9) : Nat → Nat
  | 0 => a.d0
  | 1 => a.d1
  | 2 => a.d2
  | 3 => a.d3
  | 4 => a.d4
  | 5 => a.d5
  | 6 => a.d6
  | 7 => a.d7
  | 8 => a.d8
  | _ => 0

/-- Construct a `Scalar9` from a limb function. -/
def Scalar9.ofFn (f : Nat → Nat) : Scalar9 :=
  ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8⟩

/-- Integer value of a 9x64-bit scalar. -/
def Scalar9.toNat (a : Scalar9) : Nat :=
  a.d0
  + a.d1 * 2 ^ 64
  + a.d2 * 2 ^ 128
  + a.d3 * 2 ^ 192
  + a.d4 * 2 ^ 256
  + a.d5 * 2 ^ 320
  + a.d6 * 2 ^ 384
  + a.d7 * 2 ^ 448
  + a.d8 * 2 ^ 512

/-- Every limb fits in `uint64_t`. -/
def Scalar9.LimbsU64 (a : Scalar9) : Prop :=
  a.d0 < B64 ∧ a.d1 < B64 ∧ a.d2 < B64 ∧
  a.d3 < B64 ∧ a.d4 < B64 ∧ a.d5 < B64 ∧
  a.d6 < B64 ∧ a.d7 < B64 ∧ a.d8 < B64

/-- Canonical scalar invariant: 64-bit limbs and integer value strictly `< N`. -/
def Scalar9.Canonical (a : Scalar9) : Prop :=
  a.LimbsU64 ∧ a.toNat < N

theorem Scalar9.LimbsU64.limb_lt {a : Scalar9} (ha : a.LimbsU64) (i : Nat) :
    a.limb i < B64 := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold Scalar9.limb B64 at *
  split <;> omega

theorem Scalar9.Canonical.top_lt_512 {a : Scalar9} (ha : a.Canonical) :
    a.d8 < 2 ^ 9 := by
  have hlt := Nat.lt_trans ha.2 N_lt_2_521
  unfold Scalar9.toNat at hlt
  omega

/-- Little-endian base-2^64 value of `f 0 .. f (n - 1)`. -/
def valN : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => valN n f + f n * 2 ^ (64 * n)

/-- Little-endian base-2^64 value of a limb list starting at column weight `2^(64 * k)`. -/
def valLimbsAt (k : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x * 2 ^ (64 * k) + valLimbsAt (k + 1) xs

theorem valN_9_eq_toNat (a : Scalar9) : valN 9 a.limb = a.toNat := by
  simp only [valN, Scalar9.limb, Scalar9.toNat]
  omega

theorem valLimbsAt_eq_valN_shift (k : Nat) (xs : List Nat) :
    valLimbsAt k xs = 2 ^ (64 * k) * valLimbsAt 0 xs := by
  induction xs generalizing k with
  | nil => simp [valLimbsAt]
  | cons x xs ih =>
      simp only [valLimbsAt]
      rw [ih (k + 1), ih 1]
      have hpow : 2 ^ (64 * (k + 1)) = 2 ^ (64 * k) * 2 ^ 64 := by
        rw [Nat.mul_add, Nat.pow_add]
      have h1 : 2 ^ (64 * 0) = 1 := by omega
      have h64 : 2 ^ (64 * 1) = 2 ^ 64 := by omega
      rw [hpow, h1, h64]
      grind

theorem valN_getD_eq_valLimbsAt (xs : List Nat) :
    valN xs.length (fun i => xs.getD i 0) = valLimbsAt 0 xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hshift : ∀ m : Nat,
          valN (m + 1) (fun i => (x :: xs).getD i 0) =
          x + 2 ^ 64 * valN m (fun i => xs.getD i 0) := by
        intro m
        induction m with
        | zero =>
            simp [valN]
        | succ m ihm =>
            rw [valN, ihm, valN]
            have hget : (x :: xs).getD (m + 1) 0 = xs.getD m 0 := rfl
            rw [hget]
            have hpow : 2 ^ (64 * (m + 1)) = 2 ^ 64 * 2 ^ (64 * m) := by
              rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
            rw [hpow]
            grind
      simp only [List.length_cons, hshift, ih, valLimbsAt]
      rw [valLimbsAt_eq_valN_shift 1 xs]
      have h0 : 2 ^ (64 * 0) = 1 := by omega
      have h1 : 2 ^ (64 * 1) = 2 ^ 64 := by omega
      rw [h0, h1, Nat.mul_one]

/-- Limb encoding of `C = 2^521 - N` matching `SECP521R1_N_C[0..4]`. -/
def cLimb : Nat → Nat
  | 0 => 0x449048e16ec79bf7
  | 1 => 0xc44a36477663b851
  | 2 => 0x8033feb708f65a2f
  | 3 => 0xae79787c40d06994
  | 4 => 0x0000000000000005
  | _ => 0

theorem valN_cLimb_eq_C : valN 5 cLimb = C := by
  have hc := limbs_C_exact
  simp only [valN, cLimb]
  omega

theorem cLimb_lt_B64 (i : Nat) : cLimb i < B64 := by
  unfold cLimb B64
  split <;> omega

/-- Limb encoding of `N` matching `SECP521R1_N[0..8]`. -/
def nLimb : Nat → Nat
  | 0 => 0xbb6fb71e91386409
  | 1 => 0x3bb5c9b8899c47ae
  | 2 => 0x7fcc0148f709a5d0
  | 3 => 0x51868783bf2f966b
  | 4 => 0xfffffffffffffffa
  | 5 => 0xffffffffffffffff
  | 6 => 0xffffffffffffffff
  | 7 => 0xffffffffffffffff
  | 8 => 0x00000000000001ff
  | _ => 0

theorem valN_nLimb_eq_N : valN 9 nLimb = N := by
  have hn := limbs_N_exact
  simp only [valN, nLimb]
  omega

theorem nLimb_lt_B64 (i : Nat) : nLimb i < B64 := by
  unfold nLimb B64
  split <;> omega

/-! ### Verified Comba 64-bit Column Engine -/

/-- Multiplicity of a 64x64 product in a Comba column (`one` or `two`). -/
inductive CombaMult where
  | one
  | two
  deriving Repr, DecidableEq

/-- A single 64x64->128 product term accumulated `mult` times (`one` or `two`). -/
structure CombaTerm where
  aIdx : Nat
  bIdx : Nat
  mult : CombaMult := .one
  deriving Repr, DecidableEq

/-- One column in a Comba 64-bit accumulation schedule. -/
structure CombaCol where
  hasAddend : Bool
  terms     : List CombaTerm
  deriving Repr, DecidableEq

/-- Add a 64-bit value `x` into a 3-limb accumulator `(c0, c1, c2)`. -/
def combaAddU64 (c0 c1 c2 x : Nat) : Nat × Nat × Nat :=
  let s0 := c0 + x
  let c0' := s0 % B64
  let s1 := c1 + s0 / B64
  let c1' := s1 % B64
  let c2' := c2 + s1 / B64
  (c0', c1', c2')

/-- Add a 128-bit product `prod` into a 3-limb accumulator `(c0, c1, c2)`. -/
def combaAddProd (c0 c1 c2 prod : Nat) : Nat × Nat × Nat :=
  let s0 := prod + c0
  let c0' := s0 % B64
  let s1 := c1 + s0 / B64
  let c1' := s1 % B64
  let c2' := c2 + s1 / B64
  (c0', c1', c2')

/-- Apply a `CombaTerm` (`one` or `two`) to `(c0, c1, c2)`. -/
def combaApplyTerm (a b : Nat → Nat) (st : Nat × Nat × Nat) (tm : CombaTerm) :
    Nat × Nat × Nat :=
  let prod := a tm.aIdx * b tm.bIdx
  match tm.mult with
  | .one => combaAddProd st.1 st.2.1 st.2.2 prod
  | .two =>
      let st1 := combaAddProd st.1 st.2.1 st.2.2 prod
      combaAddProd st1.1 st1.2.1 st1.2.2 prod

/-- Apply a list of `CombaTerm`s left-to-right to `(c0, c1, c2)`. -/
def combaApplyTerms (a b : Nat → Nat) : List CombaTerm → Nat × Nat × Nat → Nat × Nat × Nat
  | [], st => st
  | tm :: tms, st => combaApplyTerms a b tms (combaApplyTerm a b st tm)

/-- Evaluate one Comba column starting from carry state `(c0, c1, c2)`, returning
    `(outLimb, next_c0, next_c1, next_c2)`. -/
def evalCombaCol (a b add : Nat → Nat) (colIdx : Nat) (col : CombaCol)
    (st : Nat × Nat × Nat) : Nat × (Nat × Nat × Nat) :=
  let st0 := if col.hasAddend then combaAddU64 st.1 st.2.1 st.2.2 (add colIdx) else st
  let st1 := combaApplyTerms a b col.terms st0
  (st1.1, (st1.2.1, st1.2.2, 0))

/-- Evaluate a Comba column schedule starting at column index `k` and state `st`. -/
def evalCombaColsFrom (a b add : Nat → Nat) :
    Nat → List CombaCol → Nat × Nat × Nat → List Nat × Nat × Nat
  | _, [], st => ([], st.1, st.2.1)
  | k, col :: cols, st =>
      let (outk, st') := evalCombaCol a b add k col st
      let (rest, c0, c1) := evalCombaColsFrom a b add (k + 1) cols st'
      (outk :: rest, c0, c1)

/-- Evaluate a full Comba schedule starting from `(0, 0, 0)`. -/
def evalCombaCols (cols : List CombaCol) (a b add : Nat → Nat) : List Nat × Nat × Nat :=
  evalCombaColsFrom a b add 0 cols (0, 0, 0)

/-- Ideal mathematical sum of a term list. -/
def combaTermsIdeal (a b : Nat → Nat) : List CombaTerm → Nat
  | [] => 0
  | tm :: tms =>
      match tm.mult with
      | .one => a tm.aIdx * b tm.bIdx + combaTermsIdeal a b tms
      | .two => 2 * (a tm.aIdx * b tm.bIdx) + combaTermsIdeal a b tms

/-- Ideal mathematical sum of one Comba column. -/
def combaColIdeal (a b add : Nat → Nat) (k : Nat) (col : CombaCol) : Nat :=
  (if col.hasAddend then add k else 0) + combaTermsIdeal a b col.terms

/-- Ideal mathematical sum of a Comba schedule starting at column index `k`. -/
def combaColsIdealFrom (a b add : Nat → Nat) : Nat → List CombaCol → Nat
  | _, [] => 0
  | k, col :: cols =>
      combaColIdeal a b add k col * 2 ^ (64 * k) + combaColsIdealFrom a b add (k + 1) cols

/-- Total number of single additions performed in a term list (bounds carry `c2`). -/
def combaTermsWeight : List CombaTerm → Nat
  | [] => 0
  | tm :: tms =>
      match tm.mult with
      | .one => 1 + combaTermsWeight tms
      | .two => 2 + combaTermsWeight tms

/-- Total addition weight in one Comba column. -/
def combaColWeight (col : CombaCol) : Nat :=
  (if col.hasAddend then 1 else 0) + combaTermsWeight col.terms

/-- Exact step-by-step overflow-freedom predicate for `combaApplyTerms`:
    every `a*b`, `a*b + c0`, `c1 + hi`, and `c2` fits strictly in its target C type. -/
def combaTermsNoOverflow (a b : Nat → Nat) : List CombaTerm → Nat × Nat × Nat → Prop
  | [], st => st.1 < B64 ∧ st.2.1 < B64 ∧ st.2.2 < B64
  | tm :: tms, st =>
      let prod := a tm.aIdx * b tm.bIdx
      match tm.mult with
      | .one =>
          let st1 := combaAddProd st.1 st.2.1 st.2.2 prod
          prod < B128 ∧
          prod + st.1 < B128 ∧ st.2.1 + (prod + st.1) / B64 < B128 ∧ st1.2.2 < B64 ∧
          combaTermsNoOverflow a b tms st1
      | .two =>
          let st1 := combaAddProd st.1 st.2.1 st.2.2 prod
          let st2 := combaAddProd st1.1 st1.2.1 st1.2.2 prod
          prod < B128 ∧
          prod + st.1 < B128 ∧ st.2.1 + (prod + st.1) / B64 < B128 ∧ st1.2.2 < B64 ∧
          prod + st1.1 < B128 ∧ st1.2.1 + (prod + st1.1) / B64 < B128 ∧ st2.2.2 < B64 ∧
          combaTermsNoOverflow a b tms st2

/-- Exact step-by-step overflow-freedom predicate across all columns of a Comba schedule. -/
def combaColsNoOverflowFrom (a b add : Nat → Nat) :
    Nat → List CombaCol → Nat × Nat × Nat → Prop
  | _, [], st => st.1 < B64 ∧ st.2.1 < B64 ∧ st.2.2 = 0
  | k, col :: cols, st =>
      let st0 := if col.hasAddend then combaAddU64 st.1 st.2.1 st.2.2 (add k) else st
      let st1 := combaApplyTerms a b col.terms st0
      (col.hasAddend = true →
        st.1 + add k < B128 ∧ st.2.1 + (st.1 + add k) / B64 < B128 ∧ st0.2.2 < B64) ∧
      combaTermsNoOverflow a b col.terms st0 ∧
      combaColsNoOverflowFrom a b add (k + 1) cols (st1.2.1, st1.2.2, 0)

def combaColsNoOverflow (cols : List CombaCol) (a b add : Nat → Nat) : Prop :=
  combaColsNoOverflowFrom a b add 0 cols (0, 0, 0)

private theorem combaAddU64_spec (c0 c1 c2 x : Nat)
    (hc0 : c0 < B64) (hc1 : c1 < B64) (hx : x < B64) :
    let r := combaAddU64 c0 c1 c2 x
    r.1 < B64 ∧ r.2.1 < B64 ∧ r.2.2 ≤ c2 + 1 ∧
    c0 + x < B128 ∧ c1 + (c0 + x) / B64 < B128 ∧
    r.1 + r.2.1 * B64 + r.2.2 * B128 = c0 + c1 * B64 + c2 * B128 + x := by
  unfold combaAddU64 B64 B128 at *
  dsimp only
  omega

private theorem combaAddProd_spec (c0 c1 c2 a b : Nat)
    (hc0 : c0 < B64) (hc1 : c1 < B64) (ha : a < B64) (hb : b < B64) :
    let prod := a * b
    let r := combaAddProd c0 c1 c2 prod
    r.1 < B64 ∧ r.2.1 < B64 ∧ r.2.2 ≤ c2 + 1 ∧
    prod < B128 ∧ prod + c0 < B128 ∧ c1 + (prod + c0) / B64 < B128 ∧
    r.1 + r.2.1 * B64 + r.2.2 * B128 = c0 + c1 * B64 + c2 * B128 + prod := by
  have hprod_le : a * b ≤ (B64 - 1) * (B64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hprod_bound : a * b ≤ B128 - 2 * B64 + 1 := by
    unfold B64 B128 at *
    omega
  unfold combaAddProd
  dsimp only
  generalize a * b = prod at hprod_bound ⊢
  unfold B64 B128 at *
  omega

private theorem combaApplyTerms_spec (a b : Nat → Nat)
    (ha : ∀ i, a i < B64) (hb : ∀ j, b j < B64)
    (tms : List CombaTerm) (st : Nat × Nat × Nat)
    (hc0 : st.1 < B64) (hc1 : st.2.1 < B64)
    (hc2 : st.2.2 + combaTermsWeight tms < B64) :
    let r := combaApplyTerms a b tms st
    r.1 < B64 ∧ r.2.1 < B64 ∧ r.2.2 ≤ st.2.2 + combaTermsWeight tms ∧
    combaTermsNoOverflow a b tms st ∧
    r.1 + r.2.1 * B64 + r.2.2 * B128 =
      st.1 + st.2.1 * B64 + st.2.2 * B128 + combaTermsIdeal a b tms := by
  induction tms generalizing st with
  | nil =>
      simp only [combaApplyTerms, combaTermsWeight, combaTermsNoOverflow, combaTermsIdeal]
      exact ⟨hc0, hc1, by omega, ⟨hc0, hc1, by omega⟩, by omega⟩
  | cons tm tms ih =>
      rcases tm with ⟨ai, bi, mult⟩
      cases mult
      · simp only [combaApplyTerms, combaApplyTerm, combaTermsWeight, combaTermsNoOverflow,
          combaTermsIdeal] at hc2 ⊢
        have h1 := combaAddProd_spec st.1 st.2.1 st.2.2 (a ai) (b bi)
          hc0 hc1 (ha ai) (hb bi)
        dsimp only at h1
        generalize hst1 : combaAddProd st.1 st.2.1 st.2.2 (a ai * b bi) = st1 at h1 ⊢
        have hrec := ih st1 h1.1 h1.2.1 (by omega)
        dsimp only at hrec
        refine ⟨hrec.1, hrec.2.1, by omega, ?_, ?_⟩
        · exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, by omega, hrec.2.2.2.1⟩
        · have hv1 := h1.2.2.2.2.2.2
          have hv2 := hrec.2.2.2.2
          omega
      · simp only [combaApplyTerms, combaApplyTerm, combaTermsWeight, combaTermsNoOverflow,
          combaTermsIdeal] at hc2 ⊢
        have h1 := combaAddProd_spec st.1 st.2.1 st.2.2 (a ai) (b bi)
          hc0 hc1 (ha ai) (hb bi)
        dsimp only at h1
        generalize hst1 : combaAddProd st.1 st.2.1 st.2.2 (a ai * b bi) = st1 at h1 ⊢
        have h2 := combaAddProd_spec st1.1 st1.2.1 st1.2.2 (a ai) (b bi)
          h1.1 h1.2.1 (ha ai) (hb bi)
        dsimp only at h2
        generalize hst2 : combaAddProd st1.1 st1.2.1 st1.2.2 (a ai * b bi) = st2 at h2 ⊢
        have hrec := ih st2 h2.1 h2.2.1 (by omega)
        dsimp only at hrec
        refine ⟨hrec.1, hrec.2.1, by omega, ?_, ?_⟩
        · exact ⟨h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, by omega,
                 h2.2.2.2.2.1, h2.2.2.2.2.2.1, by omega, hrec.2.2.2.1⟩
        · have hv1 := h1.2.2.2.2.2.2
          have hv2 := h2.2.2.2.2.2.2
          have hv3 := hrec.2.2.2.2
          omega

/-- General Comba induction lemma: proves limb bounds, overflow freedom, and exact
    multi-precision value preservation for any Comba column schedule. -/
theorem evalCombaColsFrom_spec
    (a b add : Nat → Nat)
    (ha : ∀ i, a i < B64) (hb : ∀ j, b j < B64) (hadd : ∀ k, add k < B64)
    (cols : List CombaCol) (k : Nat) (c0 c1 : Nat)
    (hc0 : c0 < B64) (hc1 : c1 < B64)
    (hw : ∀ col ∈ cols, combaColWeight col < B64) :
    let res := evalCombaColsFrom a b add k cols (c0, c1, 0)
    res.1.length = cols.length ∧
    (∀ x ∈ res.1, x < B64) ∧
    res.2.1 < B64 ∧ res.2.2 < B64 ∧
    combaColsNoOverflowFrom a b add k cols (c0, c1, 0) ∧
    valLimbsAt k res.1 + (res.2.1 + res.2.2 * B64) * 2 ^ (64 * (k + cols.length)) =
      (c0 + c1 * B64) * 2 ^ (64 * k) + combaColsIdealFrom a b add k cols := by
  induction cols generalizing k c0 c1 with
  | nil =>
      simp only [evalCombaColsFrom, List.length_nil, combaColsNoOverflowFrom,
        valLimbsAt, combaColsIdealFrom, Nat.add_zero]
      exact ⟨trivial, (fun _ h => nomatch h), hc0, hc1, ⟨hc0, hc1, trivial⟩, by omega⟩
  | cons col cols ih =>
      have hw_head : combaColWeight col < B64 := hw col (List.mem_cons.mpr (.inl rfl))
      have hw_tail : ∀ c ∈ cols, combaColWeight c < B64 :=
        fun c hc => hw c (List.mem_cons.mpr (.inr hc))
      simp only [evalCombaColsFrom, evalCombaCol, List.length_cons,
        combaColsNoOverflowFrom, combaColsIdealFrom, combaColIdeal]
      generalize hst0_def : (if col.hasAddend then combaAddU64 c0 c1 0 (add k) else (c0, c1, 0)) = st0
      have hst0 : st0.1 < B64 ∧ st0.2.1 < B64 ∧
          st0.2.2 + combaTermsWeight col.terms < B64 ∧
          (col.hasAddend = true →
            c0 + add k < B128 ∧ c1 + (c0 + add k) / B64 < B128 ∧ st0.2.2 < B64) ∧
          st0.1 + st0.2.1 * B64 + st0.2.2 * B128 =
            c0 + c1 * B64 + (if col.hasAddend then add k else 0) := by
        cases hflag : col.hasAddend
        · rw [hflag] at hst0_def
          simp only [Bool.false_eq_true, ↓reduceIte] at hst0_def ⊢
          rw [← hst0_def]
          dsimp only
          unfold combaColWeight at hw_head
          simp only [hflag, Bool.false_eq_true, ↓reduceIte] at hw_head
          refine ⟨hc0, hc1, by omega, False.elim, by omega⟩
        · rw [hflag] at hst0_def
          simp only [↓reduceIte] at hst0_def ⊢
          rw [← hst0_def]
          unfold combaColWeight at hw_head
          simp only [hflag, ↓reduceIte] at hw_head
          have hu := combaAddU64_spec c0 c1 0 (add k) hc0 hc1 (hadd k)
          dsimp only at hu
          refine ⟨hu.1, hu.2.1, by omega,
                  fun _ => ⟨hu.2.2.2.1, hu.2.2.2.2.1, by omega⟩, by omega⟩
      have hst1 := combaApplyTerms_spec a b ha hb col.terms st0 hst0.1 hst0.2.1 hst0.2.2.1
      dsimp only at hst1
      generalize hst1_def : combaApplyTerms a b col.terms st0 = st1 at hst1 ⊢
      have hst1_c2_lt : st1.2.2 < B64 := by omega
      have hrec := ih (k + 1) st1.2.1 st1.2.2 hst1.2.1 hst1_c2_lt hw_tail
      dsimp only at hrec
      refine ⟨by rw [hrec.1], ?_, hrec.2.2.1, hrec.2.2.2.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hst1.1
        · exact hrec.2.1 x hx'
      · exact ⟨hst0.2.2.2.1, hst1.2.2.2.1, hrec.2.2.2.2.1⟩
      · simp only [valLimbsAt]
        have hlen : k + (cols.length + 1) = k + 1 + cols.length := by omega
        rw [hlen]
        have hrv := hrec.2.2.2.2.2
        have hcol_val : st1.1 + st1.2.1 * B64 + st1.2.2 * B128 =
            c0 + c1 * B64 + ((if col.hasAddend then add k else 0) + combaTermsIdeal a b col.terms) := by
          have hv0 := hst0.2.2.2.2
          have hv1 := hst1.2.2.2.2
          omega
        have hpow_step : 2 ^ (64 * (k + 1)) = B64 * 2 ^ (64 * k) := by
          unfold B64
          rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm]
        have hB128 : B128 = B64 * B64 := by unfold B64 B128; omega
        rw [hB128] at hcol_val
        have hmul := congrArg (· * 2 ^ (64 * k)) hcol_val
        rw [hpow_step] at hrv
        grind

/-- Top-level Comba schedule soundness theorem starting from `(0, 0, 0)`. -/
theorem evalCombaCols_spec
    (cols : List CombaCol) (a b add : Nat → Nat)
    (ha : ∀ i, a i < B64) (hb : ∀ j, b j < B64) (hadd : ∀ k, add k < B64)
    (hw : ∀ col ∈ cols, combaColWeight col < B64) :
    let res := evalCombaCols cols a b add
    res.1.length = cols.length ∧
    (∀ x ∈ res.1, x < B64) ∧
    res.2.1 < B64 ∧ res.2.2 < B64 ∧
    combaColsNoOverflow cols a b add ∧
    valLimbsAt 0 res.1 + (res.2.1 + res.2.2 * B64) * 2 ^ (64 * cols.length) =
      combaColsIdealFrom a b add 0 cols := by
  have h := evalCombaColsFrom_spec a b add ha hb hadd cols 0 0 0 (by unfold B64; omega)
    (by unfold B64; omega) hw
  simpa [evalCombaCols, combaColsNoOverflow] using h

/-! ### Concrete Scalar Multiplication, Squaring, and 3-Fold Reduction Schedules -/

/-- 17-column schoolbook schedule for 9x64-bit scalar multiplication (`81` products). -/
def scalarMulColsIR : List CombaCol :=
  [ ⟨false, [⟨0,0,.one⟩]⟩,
    ⟨false, [⟨0,1,.one⟩, ⟨1,0,.one⟩]⟩,
    ⟨false, [⟨0,2,.one⟩, ⟨1,1,.one⟩, ⟨2,0,.one⟩]⟩,
    ⟨false, [⟨0,3,.one⟩, ⟨1,2,.one⟩, ⟨2,1,.one⟩, ⟨3,0,.one⟩]⟩,
    ⟨false, [⟨0,4,.one⟩, ⟨1,3,.one⟩, ⟨2,2,.one⟩, ⟨3,1,.one⟩, ⟨4,0,.one⟩]⟩,
    ⟨false, [⟨0,5,.one⟩, ⟨1,4,.one⟩, ⟨2,3,.one⟩, ⟨3,2,.one⟩, ⟨4,1,.one⟩, ⟨5,0,.one⟩]⟩,
    ⟨false, [⟨0,6,.one⟩, ⟨1,5,.one⟩, ⟨2,4,.one⟩, ⟨3,3,.one⟩, ⟨4,2,.one⟩, ⟨5,1,.one⟩, ⟨6,0,.one⟩]⟩,
    ⟨false, [⟨0,7,.one⟩, ⟨1,6,.one⟩, ⟨2,5,.one⟩, ⟨3,4,.one⟩, ⟨4,3,.one⟩, ⟨5,2,.one⟩, ⟨6,1,.one⟩, ⟨7,0,.one⟩]⟩,
    ⟨false, [⟨0,8,.one⟩, ⟨1,7,.one⟩, ⟨2,6,.one⟩, ⟨3,5,.one⟩, ⟨4,4,.one⟩, ⟨5,3,.one⟩, ⟨6,2,.one⟩, ⟨7,1,.one⟩, ⟨8,0,.one⟩]⟩,
    ⟨false, [⟨1,8,.one⟩, ⟨2,7,.one⟩, ⟨3,6,.one⟩, ⟨4,5,.one⟩, ⟨5,4,.one⟩, ⟨6,3,.one⟩, ⟨7,2,.one⟩, ⟨8,1,.one⟩]⟩,
    ⟨false, [⟨2,8,.one⟩, ⟨3,7,.one⟩, ⟨4,6,.one⟩, ⟨5,5,.one⟩, ⟨6,4,.one⟩, ⟨7,3,.one⟩, ⟨8,2,.one⟩]⟩,
    ⟨false, [⟨3,8,.one⟩, ⟨4,7,.one⟩, ⟨5,6,.one⟩, ⟨6,5,.one⟩, ⟨7,4,.one⟩, ⟨8,3,.one⟩]⟩,
    ⟨false, [⟨4,8,.one⟩, ⟨5,7,.one⟩, ⟨6,6,.one⟩, ⟨7,5,.one⟩, ⟨8,4,.one⟩]⟩,
    ⟨false, [⟨5,8,.one⟩, ⟨6,7,.one⟩, ⟨7,6,.one⟩, ⟨8,5,.one⟩]⟩,
    ⟨false, [⟨6,8,.one⟩, ⟨7,7,.one⟩, ⟨8,6,.one⟩]⟩,
    ⟨false, [⟨7,8,.one⟩, ⟨8,7,.one⟩]⟩,
    ⟨false, [⟨8,8,.one⟩]⟩ ]

/-- 17-column symmetric schedule for 9x64-bit scalar squaring (`45` unique products). -/
def scalarSqrColsIR : List CombaCol :=
  [ ⟨false, [⟨0,0,.one⟩]⟩,
    ⟨false, [⟨0,1,.two⟩]⟩,
    ⟨false, [⟨0,2,.two⟩, ⟨1,1,.one⟩]⟩,
    ⟨false, [⟨0,3,.two⟩, ⟨1,2,.two⟩]⟩,
    ⟨false, [⟨0,4,.two⟩, ⟨1,3,.two⟩, ⟨2,2,.one⟩]⟩,
    ⟨false, [⟨0,5,.two⟩, ⟨1,4,.two⟩, ⟨2,3,.two⟩]⟩,
    ⟨false, [⟨0,6,.two⟩, ⟨1,5,.two⟩, ⟨2,4,.two⟩, ⟨3,3,.one⟩]⟩,
    ⟨false, [⟨0,7,.two⟩, ⟨1,6,.two⟩, ⟨2,5,.two⟩, ⟨3,4,.two⟩]⟩,
    ⟨false, [⟨0,8,.two⟩, ⟨1,7,.two⟩, ⟨2,6,.two⟩, ⟨3,5,.two⟩, ⟨4,4,.one⟩]⟩,
    ⟨false, [⟨1,8,.two⟩, ⟨2,7,.two⟩, ⟨3,6,.two⟩, ⟨4,5,.two⟩]⟩,
    ⟨false, [⟨2,8,.two⟩, ⟨3,7,.two⟩, ⟨4,6,.two⟩, ⟨5,5,.one⟩]⟩,
    ⟨false, [⟨3,8,.two⟩, ⟨4,7,.two⟩, ⟨5,6,.two⟩]⟩,
    ⟨false, [⟨4,8,.two⟩, ⟨5,7,.two⟩, ⟨6,6,.one⟩]⟩,
    ⟨false, [⟨5,8,.two⟩, ⟨6,7,.two⟩]⟩,
    ⟨false, [⟨6,8,.two⟩, ⟨7,7,.one⟩]⟩,
    ⟨false, [⟨7,8,.two⟩]⟩,
    ⟨false, [⟨8,8,.one⟩]⟩ ]

/-- Fold 1 schedule: 13 columns for `t = p_lo[0..8] + hi[0..8] * C[0..4]` (`45` products). -/
def scalarFold1ColsIR : List CombaCol :=
  [ ⟨true,  [⟨0,0,.one⟩]⟩,
    ⟨true,  [⟨0,1,.one⟩, ⟨1,0,.one⟩]⟩,
    ⟨true,  [⟨0,2,.one⟩, ⟨1,1,.one⟩, ⟨2,0,.one⟩]⟩,
    ⟨true,  [⟨0,3,.one⟩, ⟨1,2,.one⟩, ⟨2,1,.one⟩, ⟨3,0,.one⟩]⟩,
    ⟨true,  [⟨0,4,.one⟩, ⟨1,3,.one⟩, ⟨2,2,.one⟩, ⟨3,1,.one⟩, ⟨4,0,.one⟩]⟩,
    ⟨true,  [⟨1,4,.one⟩, ⟨2,3,.one⟩, ⟨3,2,.one⟩, ⟨4,1,.one⟩, ⟨5,0,.one⟩]⟩,
    ⟨true,  [⟨2,4,.one⟩, ⟨3,3,.one⟩, ⟨4,2,.one⟩, ⟨5,1,.one⟩, ⟨6,0,.one⟩]⟩,
    ⟨true,  [⟨3,4,.one⟩, ⟨4,3,.one⟩, ⟨5,2,.one⟩, ⟨6,1,.one⟩, ⟨7,0,.one⟩]⟩,
    ⟨true,  [⟨4,4,.one⟩, ⟨5,3,.one⟩, ⟨6,2,.one⟩, ⟨7,1,.one⟩, ⟨8,0,.one⟩]⟩,
    ⟨false, [⟨5,4,.one⟩, ⟨6,3,.one⟩, ⟨7,2,.one⟩, ⟨8,1,.one⟩]⟩,
    ⟨false, [⟨6,4,.one⟩, ⟨7,3,.one⟩, ⟨8,2,.one⟩]⟩,
    ⟨false, [⟨7,4,.one⟩, ⟨8,3,.one⟩]⟩,
    ⟨false, [⟨8,4,.one⟩]⟩ ]

/-- Fold 2 schedule: 9 columns for `u = t_lo[0..8] + hi2[0..4] * C[0..4]` (`25` products). -/
def scalarFold2ColsIR : List CombaCol :=
  [ ⟨true, [⟨0,0,.one⟩]⟩,
    ⟨true, [⟨0,1,.one⟩, ⟨1,0,.one⟩]⟩,
    ⟨true, [⟨0,2,.one⟩, ⟨1,1,.one⟩, ⟨2,0,.one⟩]⟩,
    ⟨true, [⟨0,3,.one⟩, ⟨1,2,.one⟩, ⟨2,1,.one⟩, ⟨3,0,.one⟩]⟩,
    ⟨true, [⟨0,4,.one⟩, ⟨1,3,.one⟩, ⟨2,2,.one⟩, ⟨3,1,.one⟩, ⟨4,0,.one⟩]⟩,
    ⟨true, [⟨1,4,.one⟩, ⟨2,3,.one⟩, ⟨3,2,.one⟩, ⟨4,1,.one⟩]⟩,
    ⟨true, [⟨2,4,.one⟩, ⟨3,3,.one⟩, ⟨4,2,.one⟩]⟩,
    ⟨true, [⟨3,4,.one⟩, ⟨4,3,.one⟩]⟩,
    ⟨true, [⟨4,4,.one⟩]⟩ ]

/-- Fold 3 schedule: 9 columns for `v = u_lo[0..8] + top * C[0..4]` (`5` products). -/
def scalarFold3ColsIR : List CombaCol :=
  [ ⟨true, [⟨0,0,.one⟩]⟩,
    ⟨true, [⟨0,1,.one⟩]⟩,
    ⟨true, [⟨0,2,.one⟩]⟩,
    ⟨true, [⟨0,3,.one⟩]⟩,
    ⟨true, [⟨0,4,.one⟩]⟩,
    ⟨true, []⟩,
    ⟨true, []⟩,
    ⟨true, []⟩,
    ⟨true, []⟩ ]

private theorem scalarMulColsIR_weights :
    ∀ col ∈ scalarMulColsIR, combaColWeight col < B64 := by
  decide

private theorem scalarSqrColsIR_weights :
    ∀ col ∈ scalarSqrColsIR, combaColWeight col < B64 := by
  decide

private theorem scalarFold1ColsIR_weights :
    ∀ col ∈ scalarFold1ColsIR, combaColWeight col < B64 := by
  decide

private theorem scalarFold2ColsIR_weights :
    ∀ col ∈ scalarFold2ColsIR, combaColWeight col < B64 := by
  decide

private theorem scalarFold3ColsIR_weights :
    ∀ col ∈ scalarFold3ColsIR, combaColWeight col < B64 := by
  decide

/-- Straight-line IR evaluator for 9x64 -> 17x64 scalar multiplication. -/
def evalScalarMulIR (a b : Scalar9) : List Nat :=
  (evalCombaCols scalarMulColsIR a.limb b.limb (fun _ => 0)).1

/-- Straight-line IR evaluator for symmetric 9x64 -> 17x64 scalar squaring. -/
def evalScalarSqrIR (a : Scalar9) : List Nat :=
  (evalCombaCols scalarSqrColsIR a.limb a.limb (fun _ => 0)).1

/-- Exact 9-limb constant-time conditional subtraction of `N`, mirroring
    `secp521r1_scalar_check_overflow_limbs` + `secp521r1_scalar_csub_n`. -/
def csubN9Step (di ni borrow : Nat) : Nat × Nat :=
  let b1 := if di < ni then 1 else 0
  let diff1 := di + b1 * B64 - ni
  let b2 := if diff1 < borrow then 1 else 0
  let diff2 := diff1 + b2 * B64 - borrow
  (diff2, b1 + b2)

def csubN9WithFlag (v : Scalar9) : Scalar9 × Nat :=
  let (s0, br0) := csubN9Step v.d0 (nLimb 0) 0
  let (s1, br1) := csubN9Step v.d1 (nLimb 1) br0
  let (s2, br2) := csubN9Step v.d2 (nLimb 2) br1
  let (s3, br3) := csubN9Step v.d3 (nLimb 3) br2
  let (s4, br4) := csubN9Step v.d4 (nLimb 4) br3
  let (s5, br5) := csubN9Step v.d5 (nLimb 5) br4
  let (s6, br6) := csubN9Step v.d6 (nLimb 6) br5
  let (s7, br7) := csubN9Step v.d7 (nLimb 7) br6
  let (s8, br8) := csubN9Step v.d8 (nLimb 8) br7
  let ov := 1 - br8
  (if br8 == 0 then ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ else v, ov)

def csubN9 (v : Scalar9) : Scalar9 :=
  (csubN9WithFlag v).1

private theorem csubN9Step_spec (di ni borrow : Nat)
    (hdi : di < B64) (hni : ni < B64) (hbr : borrow ≤ 1) :
    let (diff, br') := csubN9Step di ni borrow
    diff < B64 ∧ br' ≤ 1 ∧ diff + ni + borrow = di + br' * B64 := by
  unfold csubN9Step B64 at *
  dsimp only
  split <;> split <;> omega

theorem csubN9WithFlag_spec (v : Scalar9) (hv : v.LimbsU64) :
    (csubN9WithFlag v).1.LimbsU64 ∧
    (csubN9WithFlag v).1.toNat = csubN v.toNat ∧
    (csubN9WithFlag v).2 = (if v.toNat ≥ N then 1 else 0) := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold csubN9WithFlag csubN
  have e0 := csubN9Step_spec v.d0 (nLimb 0) 0 h0 (nLimb_lt_B64 0) (by omega)
  dsimp only at e0
  generalize csubN9Step v.d0 (nLimb 0) 0 = r0 at e0 ⊢
  rcases r0 with ⟨s0, br0⟩; dsimp only at e0 ⊢
  have e1 := csubN9Step_spec v.d1 (nLimb 1) br0 h1 (nLimb_lt_B64 1) e0.2.1
  dsimp only at e1
  generalize csubN9Step v.d1 (nLimb 1) br0 = r1 at e1 ⊢
  rcases r1 with ⟨s1, br1⟩; dsimp only at e1 ⊢
  have e2 := csubN9Step_spec v.d2 (nLimb 2) br1 h2 (nLimb_lt_B64 2) e1.2.1
  dsimp only at e2
  generalize csubN9Step v.d2 (nLimb 2) br1 = r2 at e2 ⊢
  rcases r2 with ⟨s2, br2⟩; dsimp only at e2 ⊢
  have e3 := csubN9Step_spec v.d3 (nLimb 3) br2 h3 (nLimb_lt_B64 3) e2.2.1
  dsimp only at e3
  generalize csubN9Step v.d3 (nLimb 3) br2 = r3 at e3 ⊢
  rcases r3 with ⟨s3, br3⟩; dsimp only at e3 ⊢
  have e4 := csubN9Step_spec v.d4 (nLimb 4) br3 h4 (nLimb_lt_B64 4) e3.2.1
  dsimp only at e4
  generalize csubN9Step v.d4 (nLimb 4) br3 = r4 at e4 ⊢
  rcases r4 with ⟨s4, br4⟩; dsimp only at e4 ⊢
  have e5 := csubN9Step_spec v.d5 (nLimb 5) br4 h5 (nLimb_lt_B64 5) e4.2.1
  dsimp only at e5
  generalize csubN9Step v.d5 (nLimb 5) br4 = r5 at e5 ⊢
  rcases r5 with ⟨s5, br5⟩; dsimp only at e5 ⊢
  have e6 := csubN9Step_spec v.d6 (nLimb 6) br5 h6 (nLimb_lt_B64 6) e5.2.1
  dsimp only at e6
  generalize csubN9Step v.d6 (nLimb 6) br5 = r6 at e6 ⊢
  rcases r6 with ⟨s6, br6⟩; dsimp only at e6 ⊢
  have e7 := csubN9Step_spec v.d7 (nLimb 7) br6 h7 (nLimb_lt_B64 7) e6.2.1
  dsimp only at e7
  generalize csubN9Step v.d7 (nLimb 7) br6 = r7 at e7 ⊢
  rcases r7 with ⟨s7, br7⟩; dsimp only at e7 ⊢
  have e8 := csubN9Step_spec v.d8 (nLimb 8) br7 h8 (nLimb_lt_B64 8) e7.2.1
  dsimp only at e8
  generalize csubN9Step v.d8 (nLimb 8) br7 = r8 at e8 ⊢
  rcases r8 with ⟨s8, br8⟩; dsimp only at e8 ⊢
  have hN := valN_nLimb_eq_N
  simp only [valN] at hN
  have hsum :
      (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat + N =
      v.toNat + br8 * 2 ^ 576 := by
    rw [← hN]
    unfold Scalar9.toNat
    dsimp only
    have q0 := e0.2.2; have q1 := e1.2.2; have q2 := e2.2.2
    have q3 := e3.2.2; have q4 := e4.2.2; have q5 := e5.2.2
    have q6 := e6.2.2; have q7 := e7.2.2; have q8 := e8.2.2
    unfold B64 at q0 q1 q2 q3 q4 q5 q6 q7 q8
    grind
  have hs_lt : (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat < 2 ^ 576 := by
    have b0 := e0.1; have b1 := e1.1; have b2 := e2.1
    have b3 := e3.1; have b4 := e4.1; have b5 := e5.1
    have b6 := e6.1; have b7 := e7.1; have b8 := e8.1
    unfold Scalar9.toNat B64 at *; dsimp only; omega
  have hv_lt : v.toNat < 2 ^ 576 := by
    unfold Scalar9.toNat B64 at *; omega
  have hbr8_le : br8 ≤ 1 := e8.2.1
  by_cases hbr0 : br8 = 0
  · have hsum0 : (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat + N = v.toNat := by
      rw [hbr0, Nat.zero_mul, Nat.add_zero] at hsum; exact hsum
    have hge : v.toNat ≥ N := by
      rw [← hsum0]; exact Nat.le_add_left N _
    have hsub_eq : (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat = v.toNat - N :=
      Nat.eq_sub_of_add_eq hsum0
    simp only [hbr0, beq_self_eq_true, ↓reduceIte, hge]
    exact ⟨⟨e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1, e8.1⟩, hsub_eq, trivial⟩
  · have hbr1 : br8 = 1 := by clear h0 h1 h2 h3 h4 h5 h6 h7 h8 e0 e1 e2 e3 e4 e5 e6 e7 e8 hN hsum hs_lt hv_lt; omega
    have hsum1 : (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat + N = v.toNat + 2 ^ 576 := by
      rw [hbr1, Nat.one_mul] at hsum; exact hsum
    have hlt : ¬ (v.toNat ≥ N) := by
      intro hge
      have h1 : (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat + N < 2 ^ 576 + v.toNat :=
        Nat.add_lt_add_of_lt_of_le hs_lt hge
      rw [Nat.add_comm (2 ^ 576) v.toNat, ← hsum1] at h1
      exact Nat.lt_irrefl _ h1
    have h10 : ((1 : Nat) == 0) = false := rfl
    simp only [hbr1, h10, Bool.false_eq_true, ↓reduceIte, hlt]
    exact ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩, trivial, trivial⟩

theorem csubN9_spec (v : Scalar9) (hv : v.LimbsU64) :
    (csubN9 v).LimbsU64 ∧ (csubN9 v).toNat = csubN v.toNat :=
  let h := csubN9WithFlag_spec v hv
  ⟨h.1, h.2.1⟩

/-- One 64-bit ripple-carry addition step mirroring
    `t1 = ai + bi; c1 = (t1 < ai); t2 = t1 + carry; c2 = (t2 < t1); carry = c1 + c2`. -/
def add9Step (ai bi carry : Nat) : Nat × Nat :=
  let s1 := (ai + bi) % B64
  let c1 := if s1 < ai then 1 else 0
  let s2 := (s1 + carry) % B64
  let c2 := if s2 < s1 then 1 else 0
  (s2, c1 + c2)

private theorem add9Step_spec (ai bi carry : Nat)
    (hai : ai < B64) (hbi : bi < B64) (hc : carry ≤ 1) :
    let (s, c') := add9Step ai bi carry
    s < B64 ∧ c' ≤ 1 ∧ s + c' * B64 = ai + bi + carry := by
  unfold add9Step B64 at *
  dsimp only
  split <;> split <;> omega

/-- 9-limb ripple-carry addition returning `(sum, carryOut)`. -/
def add9 (a b : Scalar9) : Scalar9 × Nat :=
  let (s0, c0) := add9Step a.d0 b.d0 0
  let (s1, c1) := add9Step a.d1 b.d1 c0
  let (s2, c2) := add9Step a.d2 b.d2 c1
  let (s3, c3) := add9Step a.d3 b.d3 c2
  let (s4, c4) := add9Step a.d4 b.d4 c3
  let (s5, c5) := add9Step a.d5 b.d5 c4
  let (s6, c6) := add9Step a.d6 b.d6 c5
  let (s7, c7) := add9Step a.d7 b.d7 c6
  let (s8, c8) := add9Step a.d8 b.d8 c7
  (⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩, c8)

theorem add9_spec (a b : Scalar9) (ha : a.LimbsU64) (hb : b.LimbsU64) :
    let (sum, carryOut) := add9 a b
    sum.LimbsU64 ∧ carryOut ≤ 1 ∧
    sum.toNat + carryOut * 2 ^ 576 = a.toNat + b.toNat := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  unfold add9
  have e0 := add9Step_spec a.d0 b.d0 0 ha0 hb0 (by omega)
  dsimp only at e0; generalize add9Step a.d0 b.d0 0 = r0 at e0 ⊢; rcases r0 with ⟨s0, c0⟩; dsimp only at e0 ⊢
  have e1 := add9Step_spec a.d1 b.d1 c0 ha1 hb1 e0.2.1
  dsimp only at e1; generalize add9Step a.d1 b.d1 c0 = r1 at e1 ⊢; rcases r1 with ⟨s1, c1⟩; dsimp only at e1 ⊢
  have e2 := add9Step_spec a.d2 b.d2 c1 ha2 hb2 e1.2.1
  dsimp only at e2; generalize add9Step a.d2 b.d2 c1 = r2 at e2 ⊢; rcases r2 with ⟨s2, c2⟩; dsimp only at e2 ⊢
  have e3 := add9Step_spec a.d3 b.d3 c2 ha3 hb3 e2.2.1
  dsimp only at e3; generalize add9Step a.d3 b.d3 c2 = r3 at e3 ⊢; rcases r3 with ⟨s3, c3⟩; dsimp only at e3 ⊢
  have e4 := add9Step_spec a.d4 b.d4 c3 ha4 hb4 e3.2.1
  dsimp only at e4; generalize add9Step a.d4 b.d4 c3 = r4 at e4 ⊢; rcases r4 with ⟨s4, c4⟩; dsimp only at e4 ⊢
  have e5 := add9Step_spec a.d5 b.d5 c4 ha5 hb5 e4.2.1
  dsimp only at e5; generalize add9Step a.d5 b.d5 c4 = r5 at e5 ⊢; rcases r5 with ⟨s5, c5⟩; dsimp only at e5 ⊢
  have e6 := add9Step_spec a.d6 b.d6 c5 ha6 hb6 e5.2.1
  dsimp only at e6; generalize add9Step a.d6 b.d6 c5 = r6 at e6 ⊢; rcases r6 with ⟨s6, c6⟩; dsimp only at e6 ⊢
  have e7 := add9Step_spec a.d7 b.d7 c6 ha7 hb7 e6.2.1
  dsimp only at e7; generalize add9Step a.d7 b.d7 c6 = r7 at e7 ⊢; rcases r7 with ⟨s7, c7⟩; dsimp only at e7 ⊢
  have e8 := add9Step_spec a.d8 b.d8 c7 ha8 hb8 e7.2.1
  dsimp only at e8; generalize add9Step a.d8 b.d8 c7 = r8 at e8 ⊢; rcases r8 with ⟨s8, c8⟩; dsimp only at e8 ⊢
  refine ⟨⟨e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1, e8.1⟩, e8.2.1, ?_⟩
  unfold Scalar9.toNat; dsimp only
  have q0 := e0.2.2; have q1 := e1.2.2; have q2 := e2.2.2
  have q3 := e3.2.2; have q4 := e4.2.2; have q5 := e5.2.2
  have q6 := e6.2.2; have q7 := e7.2.2; have q8 := e8.2.2
  unfold B64 at q0 q1 q2 q3 q4 q5 q6 q7 q8
  grind

/-- Straight-line IR evaluator for `secp521r1_scalar_add`, returning `(result, overflowFlag)`. -/
def evalScalarAddIR (a b : Scalar9) : Scalar9 × Nat :=
  csubN9WithFlag (add9 a b).1

/-- Flagship theorem: `evalScalarAddIR` on canonical scalars computes exact `(a + b) % N`
    with canonical output, zero 9-limb carry overflow (`a + b < 2^522 < 2^576`), and
    exact overflow flag `ov = if a + b ≥ N then 1 else 0`. -/
theorem scalarAddIR_correct (a b : Scalar9) (ha : a.Canonical) (hb : b.Canonical) :
    let (sum, carryOut) := add9 a b
    let (res, ov) := evalScalarAddIR a b
    carryOut = 0 ∧
    sum.LimbsU64 ∧
    sum.toNat = a.toNat + b.toNat ∧
    res.Canonical ∧
    res.toNat = (a.toNat + b.toNat) % N ∧
    ov = (if a.toNat + b.toNat ≥ N then 1 else 0) := by
  have hadd := add9_spec a b ha.1 hb.1
  dsimp only at hadd
  generalize hadd_def : add9 a b = radd at hadd
  rcases radd with ⟨sum, carryOut⟩
  dsimp only at hadd
  have hsum_lt : a.toNat + b.toNat < 2 ^ 576 := by
    have ha' := Nat.lt_trans ha.2 N_lt_2_521
    have hb' := Nat.lt_trans hb.2 N_lt_2_521
    omega
  have hc0 : carryOut = 0 := by
    have hmul : carryOut * 2 ^ 576 ≤ a.toNat + b.toNat := by omega
    by_cases h : carryOut = 0
    · exact h
    · have : 1 * 2 ^ 576 ≤ carryOut * 2 ^ 576 := Nat.mul_le_mul_right _ (by omega)
      omega
  have hsum_eq : sum.toNat = a.toNat + b.toNat := by
    have h := hadd.2.2
    rw [hc0, Nat.zero_mul, Nat.add_zero] at h
    exact h
  have hcsub := csubN9WithFlag_spec sum hadd.1
  have hsc := scalarAdd_correct a.toNat b.toNat ha.2 hb.2
  unfold evalScalarAddIR
  rw [hadd_def]
  dsimp only
  rw [hsum_eq] at hcsub
  exact ⟨hc0, hadd.1, hsum_eq, ⟨hcsub.1, by rw [hcsub.2.1]; exact hsc.1⟩,
         by rw [hcsub.2.1]; exact hsc.2, hcsub.2.2⟩

/-- 9-limb borrow-chain subtraction `N - a` returning `(diff, borrowOut)`. -/
def scalarSubN9 (a : Scalar9) : Scalar9 × Nat :=
  let (d0, br0) := csubN9Step (nLimb 0) a.d0 0
  let (d1, br1) := csubN9Step (nLimb 1) a.d1 br0
  let (d2, br2) := csubN9Step (nLimb 2) a.d2 br1
  let (d3, br3) := csubN9Step (nLimb 3) a.d3 br2
  let (d4, br4) := csubN9Step (nLimb 4) a.d4 br3
  let (d5, br5) := csubN9Step (nLimb 5) a.d5 br4
  let (d6, br6) := csubN9Step (nLimb 6) a.d6 br5
  let (d7, br7) := csubN9Step (nLimb 7) a.d7 br6
  let (d8, br8) := csubN9Step (nLimb 8) a.d8 br7
  (⟨d0, d1, d2, d3, d4, d5, d6, d7, d8⟩, br8)

/-- Straight-line IR evaluator for `secp521r1_scalar_negate`, mirroring
    `acc = a0 | ... | a8; nz_mask = ~ct_eq_mask(acc, 0); r = (N - a) & nz_mask`. -/
def evalScalarNegateIR (a : Scalar9) : Scalar9 :=
  let acc := a.d0 ||| a.d1 ||| a.d2 ||| a.d3 ||| a.d4 ||| a.d5 ||| a.d6 ||| a.d7 ||| a.d8
  if acc == 0 then
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else
    (scalarSubN9 a).1

private theorem lor_eq_zero_iff (x y : Nat) : (x ||| y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => n.testBit i) h
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      rw [Nat.zero_testBit]
      exact hi.1
    · apply Nat.eq_of_testBit_eq
      intro i
      have hi := congrArg (fun n => n.testBit i) h
      rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
      rw [Nat.zero_testBit]
      exact hi.2
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Flagship theorem: `evalScalarNegateIR` on any canonical scalar `a < N` has zero borrow
    underflow in `N - a`, produces a canonical output, and computes `(N - a) % N`. -/
theorem scalarNegateIR_correct (a : Scalar9) (ha : a.Canonical) :
    (scalarSubN9 a).2 = 0 ∧
    (evalScalarNegateIR a).Canonical ∧
    (evalScalarNegateIR a).toNat = (N - a.toNat) % N ∧
    (a.toNat + (evalScalarNegateIR a).toNat) % N = 0 := by
  rcases ha.1 with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hsub : (scalarSubN9 a).1.LimbsU64 ∧ (scalarSubN9 a).2 = 0 ∧
      (scalarSubN9 a).1.toNat + a.toNat = N := by
    unfold scalarSubN9
    have e0 := csubN9Step_spec (nLimb 0) a.d0 0 (nLimb_lt_B64 0) h0 (by omega)
    dsimp only at e0; generalize csubN9Step (nLimb 0) a.d0 0 = r0 at e0 ⊢; rcases r0 with ⟨d0, br0⟩; dsimp only at e0 ⊢
    have e1 := csubN9Step_spec (nLimb 1) a.d1 br0 (nLimb_lt_B64 1) h1 e0.2.1
    dsimp only at e1; generalize csubN9Step (nLimb 1) a.d1 br0 = r1 at e1 ⊢; rcases r1 with ⟨d1, br1⟩; dsimp only at e1 ⊢
    have e2 := csubN9Step_spec (nLimb 2) a.d2 br1 (nLimb_lt_B64 2) h2 e1.2.1
    dsimp only at e2; generalize csubN9Step (nLimb 2) a.d2 br1 = r2 at e2 ⊢; rcases r2 with ⟨d2, br2⟩; dsimp only at e2 ⊢
    have e3 := csubN9Step_spec (nLimb 3) a.d3 br2 (nLimb_lt_B64 3) h3 e2.2.1
    dsimp only at e3; generalize csubN9Step (nLimb 3) a.d3 br2 = r3 at e3 ⊢; rcases r3 with ⟨d3, br3⟩; dsimp only at e3 ⊢
    have e4 := csubN9Step_spec (nLimb 4) a.d4 br3 (nLimb_lt_B64 4) h4 e3.2.1
    dsimp only at e4; generalize csubN9Step (nLimb 4) a.d4 br3 = r4 at e4 ⊢; rcases r4 with ⟨d4, br4⟩; dsimp only at e4 ⊢
    have e5 := csubN9Step_spec (nLimb 5) a.d5 br4 (nLimb_lt_B64 5) h5 e4.2.1
    dsimp only at e5; generalize csubN9Step (nLimb 5) a.d5 br4 = r5 at e5 ⊢; rcases r5 with ⟨d5, br5⟩; dsimp only at e5 ⊢
    have e6 := csubN9Step_spec (nLimb 6) a.d6 br5 (nLimb_lt_B64 6) h6 e5.2.1
    dsimp only at e6; generalize csubN9Step (nLimb 6) a.d6 br5 = r6 at e6 ⊢; rcases r6 with ⟨d6, br6⟩; dsimp only at e6 ⊢
    have e7 := csubN9Step_spec (nLimb 7) a.d7 br6 (nLimb_lt_B64 7) h7 e6.2.1
    dsimp only at e7; generalize csubN9Step (nLimb 7) a.d7 br6 = r7 at e7 ⊢; rcases r7 with ⟨d7, br7⟩; dsimp only at e7 ⊢
    have e8 := csubN9Step_spec (nLimb 8) a.d8 br7 (nLimb_lt_B64 8) h8 e7.2.1
    dsimp only at e8; generalize csubN9Step (nLimb 8) a.d8 br7 = r8 at e8 ⊢; rcases r8 with ⟨d8, br8⟩; dsimp only at e8 ⊢
    have hN := valN_nLimb_eq_N
    simp only [valN] at hN
    have hsum :
        (Scalar9.mk d0 d1 d2 d3 d4 d5 d6 d7 d8).toNat + a.toNat =
        N + br8 * 2 ^ 576 := by
      rw [← hN]
      unfold Scalar9.toNat; dsimp only
      have q0 := e0.2.2; have q1 := e1.2.2; have q2 := e2.2.2
      have q3 := e3.2.2; have q4 := e4.2.2; have q5 := e5.2.2
      have q6 := e6.2.2; have q7 := e7.2.2; have q8 := e8.2.2
      unfold B64 at q0 q1 q2 q3 q4 q5 q6 q7 q8
      grind
    have hd_lt : (Scalar9.mk d0 d1 d2 d3 d4 d5 d6 d7 d8).toNat < 2 ^ 576 := by
      have b0 := e0.1; have b1 := e1.1; have b2 := e2.1
      have b3 := e3.1; have b4 := e4.1; have b5 := e5.1
      have b6 := e6.1; have b7 := e7.1; have b8 := e8.1
      unfold Scalar9.toNat B64 at *; dsimp only; omega
    have hbr8_zero : br8 = 0 := by
      have ha_lt_N := ha.2
      have hbr8_le := e8.2.1
      have hN_lt := N_lt_2_521
      clear h0 h1 h2 h3 h4 h5 h6 h7 h8 e0 e1 e2 e3 e4 e5 e6 e7 e8 hN
      by_cases hbr0 : br8 = 0
      · exact hbr0
      · have hbr1 : br8 = 1 := by omega
        rw [hbr1, Nat.one_mul] at hsum
        omega
    have hsum0 : (Scalar9.mk d0 d1 d2 d3 d4 d5 d6 d7 d8).toNat + a.toNat = N := by
      rw [hbr8_zero, Nat.zero_mul, Nat.add_zero] at hsum; exact hsum
    exact ⟨⟨e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1, e8.1⟩, hbr8_zero, hsum0⟩
  have hacc_iff :
      (a.d0 ||| a.d1 ||| a.d2 ||| a.d3 ||| a.d4 ||| a.d5 ||| a.d6 ||| a.d7 ||| a.d8) = 0 ↔
      a.toNat = 0 := by
    simp only [lor_eq_zero_iff]
    unfold Scalar9.toNat
    omega
  unfold evalScalarNegateIR
  dsimp only
  split
  · rename_i hcond
    have ha0 : a.toNat = 0 := hacc_iff.mp (beq_iff_eq.mp hcond)
    refine ⟨hsub.2.1, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · unfold Scalar9.LimbsU64 B64; dsimp only; omega
      · unfold Scalar9.toNat; dsimp only; exact N_pos
    · rw [ha0, Nat.sub_zero, Nat.mod_self]; rfl
    · rw [ha0]; simp [Scalar9.toNat]
  · rename_i hcond
    have ha_ne0 : a.toNat ≠ 0 := by
      intro heq
      apply hcond
      exact beq_iff_eq.mpr (hacc_iff.mpr heq)
    have hres_eq : (scalarSubN9 a).1.toNat = N - a.toNat := by omega
    have hres_lt : (scalarSubN9 a).1.toNat < N := by omega
    refine ⟨hsub.2.1, ⟨hsub.1, hres_lt⟩, ?_, ?_⟩
    · rw [hres_eq, Nat.mod_eq_of_lt (by omega)]
    · have hsum_N : a.toNat + (scalarSubN9 a).1.toNat = N := by omega
      rw [hsum_N, Nat.mod_self]

/-- Split a 17-limb value `p` at bit 521 into `p_lo[0..8]` and `hi[0..8]`. -/
def split17Lo (p : Nat → Nat) : Nat → Nat
  | 0 => p 0 | 1 => p 1 | 2 => p 2 | 3 => p 3
  | 4 => p 4 | 5 => p 5 | 6 => p 6 | 7 => p 7
  | 8 => p 8 % 2 ^ 9
  | _ => 0

def split17Hi (p : Nat → Nat) : Nat → Nat
  | 0 => p 8 / 2 ^ 9 + (p 9 % 2 ^ 9) * 2 ^ 55
  | 1 => p 9 / 2 ^ 9 + (p 10 % 2 ^ 9) * 2 ^ 55
  | 2 => p 10 / 2 ^ 9 + (p 11 % 2 ^ 9) * 2 ^ 55
  | 3 => p 11 / 2 ^ 9 + (p 12 % 2 ^ 9) * 2 ^ 55
  | 4 => p 12 / 2 ^ 9 + (p 13 % 2 ^ 9) * 2 ^ 55
  | 5 => p 13 / 2 ^ 9 + (p 14 % 2 ^ 9) * 2 ^ 55
  | 6 => p 14 / 2 ^ 9 + (p 15 % 2 ^ 9) * 2 ^ 55
  | 7 => p 15 / 2 ^ 9 + (p 16 % 2 ^ 9) * 2 ^ 55
  | 8 => p 16 / 2 ^ 9
  | _ => 0

/-- Split a 13-limb value `t` at bit 521 into `t_lo[0..8]` and `hi2[0..4]`. -/
def split13Lo (t : Nat → Nat) : Nat → Nat
  | 0 => t 0 | 1 => t 1 | 2 => t 2 | 3 => t 3
  | 4 => t 4 | 5 => t 5 | 6 => t 6 | 7 => t 7
  | 8 => t 8 % 2 ^ 9
  | _ => 0

def split13Hi (t : Nat → Nat) : Nat → Nat
  | 0 => t 8 / 2 ^ 9 + (t 9 % 2 ^ 9) * 2 ^ 55
  | 1 => t 9 / 2 ^ 9 + (t 10 % 2 ^ 9) * 2 ^ 55
  | 2 => t 10 / 2 ^ 9 + (t 11 % 2 ^ 9) * 2 ^ 55
  | 3 => t 11 / 2 ^ 9 + (t 12 % 2 ^ 9) * 2 ^ 55
  | 4 => t 12 / 2 ^ 9
  | _ => 0

/-- Split a 9-limb value `u` at bit 521 into `u_lo[0..8]` and `top`. -/
def split9Lo (u : Nat → Nat) : Nat → Nat
  | 0 => u 0 | 1 => u 1 | 2 => u 2 | 3 => u 3
  | 4 => u 4 | 5 => u 5 | 6 => u 6 | 7 => u 7
  | 8 => u 8 % 2 ^ 9
  | _ => 0

def split9Top (u : Nat → Nat) : Nat := u 8 / 2 ^ 9

/-- Straight-line 3-fold pseudo-Mersenne + double-`csubN9` reduction evaluator
    matching `secp521r1_scalar_reduce_1042` instruction-for-instruction. -/
def evalScalarReduce1042IR (p : Nat → Nat) : Scalar9 :=
  let pLo := split17Lo p
  let hi := split17Hi p
  let tList := (evalCombaCols scalarFold1ColsIR hi cLimb pLo).1
  let tFn := fun i => tList.getD i 0
  let tLo := split13Lo tFn
  let hi2 := split13Hi tFn
  let uList := (evalCombaCols scalarFold2ColsIR hi2 cLimb tLo).1
  let uFn := fun i => uList.getD i 0
  let uLo := split9Lo uFn
  let top := split9Top uFn
  let vList := (evalCombaCols scalarFold3ColsIR (fun _ => top) cLimb uLo).1
  let v := Scalar9.ofFn (fun i => vList.getD i 0)
  csubN9 (csubN9 v)

/-- Overflow-freedom predicate across all three Comba folds of `secp521r1_scalar_reduce_1042`. -/
def scalarReduce1042NoOverflow (p : Nat → Nat) : Prop :=
  let pLo := split17Lo p
  let hi := split17Hi p
  let tList := (evalCombaCols scalarFold1ColsIR hi cLimb pLo).1
  let tFn := fun i => tList.getD i 0
  let tLo := split13Lo tFn
  let hi2 := split13Hi tFn
  let uList := (evalCombaCols scalarFold2ColsIR hi2 cLimb tLo).1
  let uFn := fun i => uList.getD i 0
  let uLo := split9Lo uFn
  let top := split9Top uFn
  combaColsNoOverflow scalarFold1ColsIR hi cLimb pLo ∧
  combaColsNoOverflow scalarFold2ColsIR hi2 cLimb tLo ∧
  combaColsNoOverflow scalarFold3ColsIR (fun _ => top) cLimb uLo

/-- Full IR evaluator for `secp521r1_scalar_mul`. -/
def evalScalarMulReduceIR (a b : Scalar9) : Scalar9 :=
  evalScalarReduce1042IR (fun i => (evalScalarMulIR a b).getD i 0)

/-- Full IR evaluator for `secp521r1_scalar_sqr`. -/
def evalScalarSqrReduceIR (a : Scalar9) : Scalar9 :=
  evalScalarReduce1042IR (fun i => (evalScalarSqrIR a).getD i 0)

/-! ### Ideal Polynomial Identities for the Five Comba Schedules -/

private theorem scalarMulColsIR_ideal (a b : Nat → Nat) :
    combaColsIdealFrom a b (fun _ => 0) 0 scalarMulColsIR = valN 9 a * valN 9 b := by
  simp only [scalarMulColsIR, combaColsIdealFrom, combaColIdeal, combaTermsIdeal, valN,
    Bool.false_eq_true, ↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  grind

private theorem scalarSqrColsIR_ideal (a : Nat → Nat) :
    combaColsIdealFrom a a (fun _ => 0) 0 scalarSqrColsIR = valN 9 a * valN 9 a := by
  simp only [scalarSqrColsIR, combaColsIdealFrom, combaColIdeal, combaTermsIdeal, valN,
    Bool.false_eq_true, ↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  grind

private theorem scalarFold1ColsIR_ideal (hi c add : Nat → Nat) :
    combaColsIdealFrom hi c add 0 scalarFold1ColsIR = valN 9 add + valN 9 hi * valN 5 c := by
  simp only [scalarFold1ColsIR, combaColsIdealFrom, combaColIdeal, combaTermsIdeal, valN,
    Bool.false_eq_true, ↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  grind

private theorem scalarFold2ColsIR_ideal (hi2 c add : Nat → Nat) :
    combaColsIdealFrom hi2 c add 0 scalarFold2ColsIR = valN 9 add + valN 5 hi2 * valN 5 c := by
  simp only [scalarFold2ColsIR, combaColsIdealFrom, combaColIdeal, combaTermsIdeal, valN,
    ↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  grind

private theorem scalarFold3ColsIR_ideal (top : Nat) (c add : Nat → Nat) :
    combaColsIdealFrom (fun _ => top) c add 0 scalarFold3ColsIR = valN 9 add + top * valN 5 c := by
  simp only [scalarFold3ColsIR, combaColsIdealFrom, combaColIdeal, combaTermsIdeal, valN,
    ↓reduceIte, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
  grind

/-! ### Bit-521 Split Exactness Lemmas -/

private theorem split17_exact (p : Nat → Nat) (hp : ∀ i < 17, p i < B64) :
    (∀ i, split17Lo p i < B64) ∧
    (∀ i, split17Hi p i < B64) ∧
    valN 9 (split17Lo p) = valN 17 p % 2 ^ 521 ∧
    valN 9 (split17Hi p) = valN 17 p / 2 ^ 521 := by
  have h0 := hp 0 (by omega); have h1 := hp 1 (by omega); have h2 := hp 2 (by omega)
  have h3 := hp 3 (by omega); have h4 := hp 4 (by omega); have h5 := hp 5 (by omega)
  have h6 := hp 6 (by omega); have h7 := hp 7 (by omega); have h8 := hp 8 (by omega)
  have h9 := hp 9 (by omega); have h10 := hp 10 (by omega); have h11 := hp 11 (by omega)
  have h12 := hp 12 (by omega); have h13 := hp 13 (by omega); have h14 := hp 14 (by omega)
  have h15 := hp 15 (by omega); have h16 := hp 16 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; unfold split17Lo B64 at *; split <;> omega
  · intro i; unfold split17Hi B64 at *; split <;> omega
  · simp only [valN, split17Lo]; unfold B64 at *; omega
  · simp only [valN, split17Hi]; unfold B64 at *; omega

private theorem split13_exact (t : Nat → Nat) (ht : ∀ i < 13, t i < B64) :
    (∀ i, split13Lo t i < B64) ∧
    (∀ i, split13Hi t i < B64) ∧
    valN 9 (split13Lo t) = valN 13 t % 2 ^ 521 ∧
    valN 5 (split13Hi t) = valN 13 t / 2 ^ 521 := by
  have h0 := ht 0 (by omega); have h1 := ht 1 (by omega); have h2 := ht 2 (by omega)
  have h3 := ht 3 (by omega); have h4 := ht 4 (by omega); have h5 := ht 5 (by omega)
  have h6 := ht 6 (by omega); have h7 := ht 7 (by omega); have h8 := ht 8 (by omega)
  have h9 := ht 9 (by omega); have h10 := ht 10 (by omega); have h11 := ht 11 (by omega)
  have h12 := ht 12 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; unfold split13Lo B64 at *; split <;> omega
  · intro i; unfold split13Hi B64 at *; split <;> omega
  · simp only [valN, split13Lo]; unfold B64 at *; omega
  · simp only [valN, split13Hi]; unfold B64 at *; omega

private theorem split9_exact (u : Nat → Nat) (hu : ∀ i < 9, u i < B64) :
    (∀ i, split9Lo u i < B64) ∧
    split9Top u < B64 ∧
    valN 9 (split9Lo u) = valN 9 u % 2 ^ 521 ∧
    split9Top u = valN 9 u / 2 ^ 521 := by
  have h0 := hu 0 (by omega); have h1 := hu 1 (by omega); have h2 := hu 2 (by omega)
  have h3 := hu 3 (by omega); have h4 := hu 4 (by omega); have h5 := hu 5 (by omega)
  have h6 := hu 6 (by omega); have h7 := hu 7 (by omega); have h8 := hu 8 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; unfold split9Lo B64 at *; split <;> omega
  · unfold split9Top B64 at *; omega
  · simp only [valN, split9Lo]; unfold B64 at *; omega
  · simp only [valN, split9Top]; unfold B64 at *; omega

private theorem list_getD_lt_of_mem {xs : List Nat} {B : Nat} (hB : 0 < B)
    (hmem : ∀ x ∈ xs, x < B) (i : Nat) : xs.getD i 0 < B := by
  unfold List.getD
  cases h : xs[i]? with
  | none => exact hB
  | some v => exact hmem v (List.mem_of_getElem? h)

private theorem carry_eq_zero_of_lt {lo c K rhs : Nat} (heq : lo + c * K = rhs) (hlt : rhs < K) :
    c = 0 := by
  by_cases hc : c = 0
  · exact hc
  · have hge : 1 * K ≤ c * K := Nat.mul_le_mul_right K (by omega)
    omega

/-! ### Flagship Scalar Arithmetic Theorems -/

/-- Theorem: 17-limb Comba schoolbook multiplication computes exact `a.toNat * b.toNat`,
    with 17 limbs `< 2^64`, zero carry out, and every 128-bit accumulator `< 2^128`. -/
theorem scalarMulIR_exact (a b : Scalar9) (ha : a.Canonical) (hb : b.Canonical) :
    let p := evalScalarMulIR a b
    p.length = 17 ∧
    (∀ i < 17, p.getD i 0 < B64) ∧
    valN 17 (fun i => p.getD i 0) = a.toNat * b.toNat ∧
    valN 17 (fun i => p.getD i 0) < 2 ^ 1042 ∧
    combaColsNoOverflow scalarMulColsIR a.limb b.limb (fun _ => 0) := by
  have hspec := evalCombaCols_spec scalarMulColsIR a.limb b.limb (fun _ => 0)
    ha.1.limb_lt hb.1.limb_lt (fun _ => by unfold B64; omega) scalarMulColsIR_weights
  have hideal := scalarMulColsIR_ideal a.limb b.limb
  have hlen_cols : scalarMulColsIR.length = 17 := by decide
  have hlen : (evalScalarMulIR a b).length = 17 := by
    unfold evalScalarMulIR; rw [hspec.1, hlen_cols]
  have hprod_lt : a.toNat * b.toNat < 2 ^ 1042 := by
    have ha' : a.toNat < 2 ^ 521 := Nat.lt_trans ha.2 N_lt_2_521
    have hb' : b.toNat < 2 ^ 521 := Nat.lt_trans hb.2 N_lt_2_521
    calc a.toNat * b.toNat < 2 ^ 521 * 2 ^ 521 := Nat.mul_lt_mul_of_lt_of_lt ha' hb'
      _ = 2 ^ 1042 := by omega
  have hval_eq : valN 17 (fun i => (evalScalarMulIR a b).getD i 0) = a.toNat * b.toNat := by
    have h1 := hspec.2.2.2.2.2
    rw [hideal, valN_9_eq_toNat, valN_9_eq_toNat, hlen_cols] at h1
    have h2 := valN_getD_eq_valLimbsAt (evalScalarMulIR a b)
    unfold evalScalarMulIR at h2 ⊢
    rw [hspec.1, hlen_cols] at h2
    rw [h2]
    have hcarry0 := carry_eq_zero_of_lt h1 (Nat.lt_trans hprod_lt (by omega))
    rw [hcarry0, Nat.zero_mul, Nat.add_zero] at h1
    exact h1
  refine ⟨hlen, fun i _ => list_getD_lt_of_mem (by unfold B64; omega) hspec.2.1 i,
          hval_eq, by rw [hval_eq]; exact hprod_lt, hspec.2.2.2.2.1⟩

/-- Theorem: 17-limb symmetric Comba squaring (45 unique products) computes exact
    `a.toNat * a.toNat`, with 17 limbs `< 2^64`, zero carry out, and every 128-bit
    accumulator `< 2^128`. -/
theorem scalarSqrIR_exact (a : Scalar9) (ha : a.Canonical) :
    let p := evalScalarSqrIR a
    p.length = 17 ∧
    (∀ i < 17, p.getD i 0 < B64) ∧
    valN 17 (fun i => p.getD i 0) = a.toNat * a.toNat ∧
    valN 17 (fun i => p.getD i 0) < 2 ^ 1042 ∧
    combaColsNoOverflow scalarSqrColsIR a.limb a.limb (fun _ => 0) := by
  have hspec := evalCombaCols_spec scalarSqrColsIR a.limb a.limb (fun _ => 0)
    ha.1.limb_lt ha.1.limb_lt (fun _ => by unfold B64; omega) scalarSqrColsIR_weights
  have hideal := scalarSqrColsIR_ideal a.limb
  have hlen_cols : scalarSqrColsIR.length = 17 := by decide
  have hlen : (evalScalarSqrIR a).length = 17 := by
    unfold evalScalarSqrIR; rw [hspec.1, hlen_cols]
  have hprod_lt : a.toNat * a.toNat < 2 ^ 1042 := by
    have ha' : a.toNat < 2 ^ 521 := Nat.lt_trans ha.2 N_lt_2_521
    calc a.toNat * a.toNat < 2 ^ 521 * 2 ^ 521 := Nat.mul_lt_mul_of_lt_of_lt ha' ha'
      _ = 2 ^ 1042 := by omega
  have hval_eq : valN 17 (fun i => (evalScalarSqrIR a).getD i 0) = a.toNat * a.toNat := by
    have h1 := hspec.2.2.2.2.2
    rw [hideal, valN_9_eq_toNat, hlen_cols] at h1
    have h2 := valN_getD_eq_valLimbsAt (evalScalarSqrIR a)
    unfold evalScalarSqrIR at h2 ⊢
    rw [hspec.1, hlen_cols] at h2
    rw [h2]
    have hcarry0 := carry_eq_zero_of_lt h1 (Nat.lt_trans hprod_lt (by omega))
    rw [hcarry0, Nat.zero_mul, Nat.add_zero] at h1
    exact h1
  refine ⟨hlen, fun i _ => list_getD_lt_of_mem (by unfold B64; omega) hspec.2.1 i,
          hval_eq, by rw [hval_eq]; exact hprod_lt, hspec.2.2.2.2.1⟩

/-- Theorem: 3-fold pseudo-Mersenne Comba limb reduction + double `csubN9` equals
    `valN 17 p % N` with canonical output `< N` and zero overflow for ALL `valN 17 p < 2^1042`. -/
theorem scalarReduce1042IR_exact (p : Nat → Nat)
    (hpLimbs : ∀ i < 17, p i < B64) (hpLt : valN 17 p < 2 ^ 1042) :
    (evalScalarReduce1042IR p).Canonical ∧
    (evalScalarReduce1042IR p).toNat = valN 17 p % N ∧
    scalarReduce1042NoOverflow p := by
  -- Fold 1: t = p % 2^521 + (p / 2^521) * C
  have hs1 := split17_exact p hpLimbs
  have hf1 := evalCombaCols_spec scalarFold1ColsIR (split17Hi p) cLimb (split17Lo p)
    hs1.2.1 cLimb_lt_B64 hs1.1 scalarFold1ColsIR_weights
  have hlen1 : scalarFold1ColsIR.length = 13 := by decide
  let tList := (evalCombaCols scalarFold1ColsIR (split17Hi p) cLimb (split17Lo p)).1
  let tFn := fun i => tList.getD i 0
  have ht_limbs : ∀ i < 13, tFn i < B64 :=
    fun i _ => list_getD_lt_of_mem (by unfold B64; omega) hf1.2.1 i
  have ht_ideal : valN 9 (split17Lo p) + valN 9 (split17Hi p) * C < 2 ^ (64 * 13) := by
    rw [hs1.2.2.1, hs1.2.2.2]
    unfold C N; omega
  have ht_val : valN 13 tFn = valN 17 p % 2 ^ 521 + (valN 17 p / 2 ^ 521) * C := by
    have h1 := hf1.2.2.2.2.2
    rw [scalarFold1ColsIR_ideal, valN_cLimb_eq_C, hlen1] at h1
    have h2 := valN_getD_eq_valLimbsAt tList
    rw [hf1.1, hlen1] at h2
    have hcarry0 := carry_eq_zero_of_lt h1 ht_ideal
    rw [hcarry0, Nat.zero_mul, Nat.add_zero] at h1
    rw [h2, h1, hs1.2.2.1, hs1.2.2.2]
  -- Fold 2: u = t % 2^521 + (t / 2^521) * C
  have hs2 := split13_exact tFn ht_limbs
  have hf2 := evalCombaCols_spec scalarFold2ColsIR (split13Hi tFn) cLimb (split13Lo tFn)
    hs2.2.1 cLimb_lt_B64 hs2.1 scalarFold2ColsIR_weights
  have hlen2 : scalarFold2ColsIR.length = 9 := by decide
  let uList := (evalCombaCols scalarFold2ColsIR (split13Hi tFn) cLimb (split13Lo tFn)).1
  let uFn := fun i => uList.getD i 0
  have hu_limbs : ∀ i < 9, uFn i < B64 :=
    fun i _ => list_getD_lt_of_mem (by unfold B64; omega) hf2.2.1 i
  have hu_ideal : valN 9 (split13Lo tFn) + valN 5 (split13Hi tFn) * C < 2 ^ (64 * 9) := by
    rw [hs2.2.2.1, hs2.2.2.2, ht_val]
    unfold C N; omega
  have hu_val : valN 9 uFn = valN 13 tFn % 2 ^ 521 + (valN 13 tFn / 2 ^ 521) * C := by
    have h1 := hf2.2.2.2.2.2
    rw [scalarFold2ColsIR_ideal, valN_cLimb_eq_C, hlen2] at h1
    have h2 := valN_getD_eq_valLimbsAt uList
    rw [hf2.1, hlen2] at h2
    have hcarry0 := carry_eq_zero_of_lt h1 hu_ideal
    rw [hcarry0, Nat.zero_mul, Nat.add_zero] at h1
    rw [h2, h1, hs2.2.2.1, hs2.2.2.2]
  -- Fold 3: v = u % 2^521 + (u / 2^521) * C
  have hs3 := split9_exact uFn hu_limbs
  have hf3 := evalCombaCols_spec scalarFold3ColsIR (fun _ => split9Top uFn) cLimb (split9Lo uFn)
    (fun _ => hs3.2.1) cLimb_lt_B64 hs3.1 scalarFold3ColsIR_weights
  have hlen3 : scalarFold3ColsIR.length = 9 := by decide
  let vList := (evalCombaCols scalarFold3ColsIR (fun _ => split9Top uFn) cLimb (split9Lo uFn)).1
  let vFn := fun i => vList.getD i 0
  have hv_limbs_fn : ∀ i < 9, vFn i < B64 :=
    fun i _ => list_getD_lt_of_mem (by unfold B64; omega) hf3.2.1 i
  have hv_ideal : valN 9 (split9Lo uFn) + split9Top uFn * C < 2 ^ (64 * 9) := by
    rw [hs3.2.2.1, hs3.2.2.2, hu_val, ht_val]
    unfold C N; omega
  have hv_val : valN 9 vFn = valN 9 uFn % 2 ^ 521 + (valN 9 uFn / 2 ^ 521) * C := by
    have h1 := hf3.2.2.2.2.2
    rw [scalarFold3ColsIR_ideal, valN_cLimb_eq_C, hlen3] at h1
    have h2 := valN_getD_eq_valLimbsAt vList
    rw [hf3.1, hlen3] at h2
    have hcarry0 := carry_eq_zero_of_lt h1 hv_ideal
    rw [hcarry0, Nat.zero_mul, Nat.add_zero] at h1
    rw [h2, h1, hs3.2.2.1, hs3.2.2.2]
  -- Double csubN9 matches Scalar.reduce1042 exactly
  let v := Scalar9.ofFn vFn
  have hv_u64 : v.LimbsU64 :=
    ⟨hv_limbs_fn 0 (by omega), hv_limbs_fn 1 (by omega), hv_limbs_fn 2 (by omega),
     hv_limbs_fn 3 (by omega), hv_limbs_fn 4 (by omega), hv_limbs_fn 5 (by omega),
     hv_limbs_fn 6 (by omega), hv_limbs_fn 7 (by omega), hv_limbs_fn 8 (by omega)⟩
  have hv_toNat : v.toNat = valN 9 vFn := by
    simp only [v, Scalar9.ofFn, Scalar9.toNat, valN]
    omega
  have hc1 := csubN9_spec v hv_u64
  have hc2 := csubN9_spec (csubN9 v) hc1.1
  have hred := reduce1042_correct (valN 17 p) hpLt
  have hfinal_eq : (evalScalarReduce1042IR p).toNat = reduce1042 (valN 17 p) := by
    unfold evalScalarReduce1042IR reduce1042
    dsimp only [tList, tFn, uList, uFn, vList, vFn, v] at hc1 hc2 hv_toNat hv_val hu_val ht_val ⊢
    rw [hc2.2, hc1.2, hv_toNat, hv_val, hu_val, ht_val]
  have hfinal_u64 : (evalScalarReduce1042IR p).LimbsU64 := hc2.1
  refine ⟨⟨hfinal_u64, by rw [hfinal_eq]; exact hred.1⟩,
          by rw [hfinal_eq]; exact hred.2,
          ⟨hf1.2.2.2.2.1, hf2.2.2.2.2.1, hf3.2.2.2.2.1⟩⟩

/-- Flagship theorem: `evalScalarMulReduceIR` computes exact `(a.toNat * b.toNat) % N`,
    produces a canonical scalar `< N`, and has zero 128-bit overflow throughout. -/
theorem scalarMulReduceIR_correct (a b : Scalar9) (ha : a.Canonical) (hb : b.Canonical) :
    (evalScalarMulReduceIR a b).Canonical ∧
    (evalScalarMulReduceIR a b).toNat = (a.toNat * b.toNat) % N ∧
    combaColsNoOverflow scalarMulColsIR a.limb b.limb (fun _ => 0) ∧
    scalarReduce1042NoOverflow (fun i => (evalScalarMulIR a b).getD i 0) := by
  have hm := scalarMulIR_exact a b ha hb
  have hr := scalarReduce1042IR_exact (fun i => (evalScalarMulIR a b).getD i 0) hm.2.1 hm.2.2.2.1
  unfold evalScalarMulReduceIR
  rw [hm.2.2.1] at hr
  exact ⟨hr.1, hr.2.1, hm.2.2.2.2, hr.2.2⟩

/-- Flagship theorem: `evalScalarSqrReduceIR` computes exact `(a.toNat * a.toNat) % N`,
    produces a canonical scalar `< N`, and has zero 128-bit overflow throughout. -/
theorem scalarSqrReduceIR_correct (a : Scalar9) (ha : a.Canonical) :
    (evalScalarSqrReduceIR a).Canonical ∧
    (evalScalarSqrReduceIR a).toNat = (a.toNat * a.toNat) % N ∧
    combaColsNoOverflow scalarSqrColsIR a.limb a.limb (fun _ => 0) ∧
    scalarReduce1042NoOverflow (fun i => (evalScalarSqrIR a).getD i 0) := by
  have hs := scalarSqrIR_exact a ha
  have hr := scalarReduce1042IR_exact (fun i => (evalScalarSqrIR a).getD i 0) hs.2.1 hs.2.2.2.1
  unfold evalScalarSqrReduceIR
  rw [hs.2.2.1] at hr
  exact ⟨hr.1, hr.2.1, hs.2.2.2.2, hr.2.2⟩

/-! ============================================================================
    Part 3: Mechanical C99 Code Generator (Strict ISO C99, Constant-Time)
    ============================================================================ -/

private def maskMacro (bits : Nat) : String :=
  if bits == 57 then "SECP521R1_FE_MASK57" else "SECP521R1_FE_MASK58"

private def emitFeCarryStepC (s : FeCarryStep) : String :=
  s!"    t{s.dst} += (t{s.src} >> {s.width.bits}); t{s.src} &= {maskMacro s.width.bits};\n"

/-- Emit `secp521r1_fe_normalize_weak` directly from `feNormWeakSchedule`. -/
def emitFeNormWeakC : String :=
  let body := String.join (feNormWeakSchedule.map emitFeCarryStepC)
  "static void secp521r1_fe_normalize_weak(secp521r1_fe *r) {\n" ++
  "    uint64_t t0 = r->n[0], t1 = r->n[1], t2 = r->n[2];\n" ++
  "    uint64_t t3 = r->n[3], t4 = r->n[4], t5 = r->n[5];\n" ++
  "    uint64_t t6 = r->n[6], t7 = r->n[7], t8 = r->n[8];\n\n" ++
  body ++ "\n" ++
  "    r->n[0] = t0; r->n[1] = t1; r->n[2] = t2;\n" ++
  "    r->n[3] = t3; r->n[4] = t4; r->n[5] = t5;\n" ++
  "    r->n[6] = t6; r->n[7] = t7; r->n[8] = t8;\n" ++
  "}\n"

/-- Emit `secp521r1_fe_normalize` directly from `feNormFullSchedule` + constant-time `eq_p` mask. -/
def emitFeNormC : String :=
  let body := String.join (feNormFullSchedule.map emitFeCarryStepC)
  "static void secp521r1_fe_normalize(secp521r1_fe *r) {\n" ++
  "    uint64_t t0 = r->n[0], t1 = r->n[1], t2 = r->n[2];\n" ++
  "    uint64_t t3 = r->n[3], t4 = r->n[4], t5 = r->n[5];\n" ++
  "    uint64_t t6 = r->n[6], t7 = r->n[7], t8 = r->n[8];\n" ++
  "    uint64_t eq_p, mask;\n\n" ++
  body ++ "\n" ++
  "    eq_p = secp521r1_ct_eq_mask_u64(t0 & t1 & t2 & t3 & t4 & t5 & t6 & t7, SECP521R1_FE_MASK58)\n" ++
  "         & secp521r1_ct_eq_mask_u64(t8, SECP521R1_FE_MASK57);\n" ++
  "    mask = ~eq_p;\n\n" ++
  "    r->n[0] = t0 & mask; r->n[1] = t1 & mask; r->n[2] = t2 & mask;\n" ++
  "    r->n[3] = t3 & mask; r->n[4] = t4 & mask; r->n[5] = t5 & mask;\n" ++
  "    r->n[6] = t6 & mask; r->n[7] = t7 & mask; r->n[8] = t8 & mask;\n" ++
  "}\n"

/-- Emit `secp521r1_fe_negate` directly from `feNegateRaw` + `feNormWeakSchedule`. -/
def emitFeNegateC : String :=
  let body := String.join (feNormWeakSchedule.map emitFeCarryStepC)
  "static void secp521r1_fe_negate(secp521r1_fe *r, const secp521r1_fe *a) {\n" ++
  "    uint64_t t0 = (2ULL * SECP521R1_FE_MASK58) - a->n[0];\n" ++
  "    uint64_t t1 = (2ULL * SECP521R1_FE_MASK58) - a->n[1];\n" ++
  "    uint64_t t2 = (2ULL * SECP521R1_FE_MASK58) - a->n[2];\n" ++
  "    uint64_t t3 = (2ULL * SECP521R1_FE_MASK58) - a->n[3];\n" ++
  "    uint64_t t4 = (2ULL * SECP521R1_FE_MASK58) - a->n[4];\n" ++
  "    uint64_t t5 = (2ULL * SECP521R1_FE_MASK58) - a->n[5];\n" ++
  "    uint64_t t6 = (2ULL * SECP521R1_FE_MASK58) - a->n[6];\n" ++
  "    uint64_t t7 = (2ULL * SECP521R1_FE_MASK58) - a->n[7];\n" ++
  "    uint64_t t8 = (2ULL * SECP521R1_FE_MASK57) - a->n[8];\n\n" ++
  body ++ "\n" ++
  "    r->n[0] = t0; r->n[1] = t1; r->n[2] = t2;\n" ++
  "    r->n[3] = t3; r->n[4] = t4; r->n[5] = t5;\n" ++
  "    r->n[6] = t6; r->n[7] = t7; r->n[8] = t8;\n" ++
  "}\n"

/-- Emit `secp521r1_fe_sub` directly from `feSubRaw` + `feNormWeakSchedule`. -/
def emitFeSubC : String :=
  let body := String.join (feNormWeakSchedule.map emitFeCarryStepC)
  "static void secp521r1_fe_sub(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b) {\n" ++
  "    uint64_t t0 = a->n[0] + ((2ULL * SECP521R1_FE_MASK58) - b->n[0]);\n" ++
  "    uint64_t t1 = a->n[1] + ((2ULL * SECP521R1_FE_MASK58) - b->n[1]);\n" ++
  "    uint64_t t2 = a->n[2] + ((2ULL * SECP521R1_FE_MASK58) - b->n[2]);\n" ++
  "    uint64_t t3 = a->n[3] + ((2ULL * SECP521R1_FE_MASK58) - b->n[3]);\n" ++
  "    uint64_t t4 = a->n[4] + ((2ULL * SECP521R1_FE_MASK58) - b->n[4]);\n" ++
  "    uint64_t t5 = a->n[5] + ((2ULL * SECP521R1_FE_MASK58) - b->n[5]);\n" ++
  "    uint64_t t6 = a->n[6] + ((2ULL * SECP521R1_FE_MASK58) - b->n[6]);\n" ++
  "    uint64_t t7 = a->n[7] + ((2ULL * SECP521R1_FE_MASK58) - b->n[7]);\n" ++
  "    uint64_t t8 = a->n[8] + ((2ULL * SECP521R1_FE_MASK57) - b->n[8]);\n\n" ++
  body ++ "\n" ++
  "    r->n[0] = t0; r->n[1] = t1; r->n[2] = t2;\n" ++
  "    r->n[3] = t3; r->n[4] = t4; r->n[5] = t5;\n" ++
  "    r->n[6] = t6; r->n[7] = t7; r->n[8] = t8;\n" ++
  "}\n"

private def feTermUsesShift (cols : List (List FeTerm)) (idx coeff : Nat) : Bool :=
  cols.any fun col => col.any fun tm => tm.aIdx == idx && tm.coeff == coeff

private def feShiftVarName (idx coeff : Nat) : String :=
  if coeff == 1 then s!"a{idx}"
  else s!"a{idx}_{coeff}"

private def emitFeShiftDecls (cols : List (List FeTerm)) (coeff : Nat) : String :=
  let idxs := (List.range 9).filter fun i => feTermUsesShift cols i coeff
  if idxs.isEmpty then ""
  else
    let names := idxs.map fun i => feShiftVarName i coeff
    s!"    uint64_t {String.intercalate ", " names};\n"

private def emitFeShiftInits (cols : List (List FeTerm)) (coeff shift : Nat) : String :=
  let idxs := (List.range 9).filter fun i => feTermUsesShift cols i coeff
  if idxs.isEmpty then ""
  else
    let assigns := idxs.map fun i => s!"{feShiftVarName i coeff} = a{i} << {shift};"
    s!"    {String.intercalate " " assigns}\n"

private def emitBalancedSumC : List String → String
  | [] => "secp521r1_u128_from_u64(0)"
  | [x] => x
  | [x, y] => s!"secp521r1_u128_add({x}, {y})"
  | [x, y, z] => s!"secp521r1_u128_add(secp521r1_u128_add({x}, {y}), {z})"
  | x0 :: x1 :: x2 :: x3 :: rest =>
      let xs := x0 :: x1 :: x2 :: x3 :: rest
      let mid := xs.length / 2
      s!"secp521r1_u128_add({emitBalancedSumC (xs.take mid)}, {emitBalancedSumC (xs.drop mid)})"
termination_by xs => xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private def emitFeTermProdC (bPrefix : String) (tm : FeTerm) : String :=
  s!"secp521r1_u128_mul({feShiftVarName tm.aIdx tm.coeff}, {bPrefix}{tm.bIdx})"

private def emitFeParColC (bPrefix : String) (colIdx : Nat) (terms : List FeTerm) : String :=
  let prods := terms.map (emitFeTermProdC bPrefix)
  s!"    s{colIdx} = {emitBalancedSumC prods};\n"

private def emitFeParColsC (cols : List (List FeTerm)) (bPrefix : String) : String :=
  let rec go (k : Nat) : List (List FeTerm) → String
    | [] => ""
    | c :: cs => emitFeParColC bPrefix k c ++ go (k + 1) cs
  go 0 cols

private def emitFeCarryWrapTailC : String :=
  "    o0 = secp521r1_u128_lo(s0) & SECP521R1_FE_MASK58;\n" ++
  "    s1 = secp521r1_u128_add(s1, secp521r1_u128_rshift(s0, 58));\n" ++
  "    o1 = secp521r1_u128_lo(s1) & SECP521R1_FE_MASK58;\n" ++
  "    s2 = secp521r1_u128_add(s2, secp521r1_u128_rshift(s1, 58));\n" ++
  "    o2 = secp521r1_u128_lo(s2) & SECP521R1_FE_MASK58;\n" ++
  "    s3 = secp521r1_u128_add(s3, secp521r1_u128_rshift(s2, 58));\n" ++
  "    o3 = secp521r1_u128_lo(s3) & SECP521R1_FE_MASK58;\n" ++
  "    s4 = secp521r1_u128_add(s4, secp521r1_u128_rshift(s3, 58));\n" ++
  "    o4 = secp521r1_u128_lo(s4) & SECP521R1_FE_MASK58;\n" ++
  "    s5 = secp521r1_u128_add(s5, secp521r1_u128_rshift(s4, 58));\n" ++
  "    o5 = secp521r1_u128_lo(s5) & SECP521R1_FE_MASK58;\n" ++
  "    s6 = secp521r1_u128_add(s6, secp521r1_u128_rshift(s5, 58));\n" ++
  "    o6 = secp521r1_u128_lo(s6) & SECP521R1_FE_MASK58;\n" ++
  "    s7 = secp521r1_u128_add(s7, secp521r1_u128_rshift(s6, 58));\n" ++
  "    o7 = secp521r1_u128_lo(s7) & SECP521R1_FE_MASK58;\n" ++
  "    s8 = secp521r1_u128_add(s8, secp521r1_u128_rshift(s7, 58));\n" ++
  "    o8 = secp521r1_u128_lo(s8) & SECP521R1_FE_MASK57;\n\n" ++
  "    c0 = secp521r1_u128_add_u64(secp521r1_u128_rshift(s8, 57), o0);\n" ++
  "    o0 = secp521r1_u128_lo(c0) & SECP521R1_FE_MASK58;\n" ++
  "    c1 = secp521r1_u128_lo(secp521r1_u128_rshift(c0, 58)) + o1;\n" ++
  "    o1 = c1 & SECP521R1_FE_MASK58;\n" ++
  "    o2 += (c1 >> 58);\n\n" ++
  "    r->n[0] = o0; r->n[1] = o1; r->n[2] = o2;\n" ++
  "    r->n[3] = o3; r->n[4] = o4; r->n[5] = o5;\n" ++
  "    r->n[6] = o6; r->n[7] = o7; r->n[8] = o8;\n"

/-- Emit `secp521r1_fe_mul` directly from `feMulColsIR` with 9 parallel accumulators. -/
def emitFeMulC : String :=
  "static void secp521r1_fe_mul(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b) {\n" ++
  "    uint64_t a0 = a->n[0], a1 = a->n[1], a2 = a->n[2];\n" ++
  "    uint64_t a3 = a->n[3], a4 = a->n[4], a5 = a->n[5];\n" ++
  "    uint64_t a6 = a->n[6], a7 = a->n[7], a8 = a->n[8];\n" ++
  "    uint64_t b0 = b->n[0], b1 = b->n[1], b2 = b->n[2];\n" ++
  "    uint64_t b3 = b->n[3], b4 = b->n[4], b5 = b->n[5];\n" ++
  "    uint64_t b6 = b->n[6], b7 = b->n[7], b8 = b->n[8];\n" ++
  emitFeShiftDecls feMulColsIR 2 ++
  emitFeShiftDecls feMulColsIR 4 ++
  "    secp521r1_uint128 s0, s1, s2, s3, s4, s5, s6, s7, s8, c0;\n" ++
  "    uint64_t o0, o1, o2, o3, o4, o5, o6, o7, o8, c1;\n\n" ++
  emitFeShiftInits feMulColsIR 2 1 ++
  emitFeShiftInits feMulColsIR 4 2 ++ "\n" ++
  emitFeParColsC feMulColsIR "b" ++ "\n" ++
  emitFeCarryWrapTailC ++
  "}\n"

/-- Emit `secp521r1_fe_sqr` directly from `feSqrColsIR` with 9 parallel accumulators. -/
def emitFeSqrC : String :=
  "static void secp521r1_fe_sqr(secp521r1_fe *r, const secp521r1_fe *a) {\n" ++
  "    uint64_t a0 = a->n[0], a1 = a->n[1], a2 = a->n[2];\n" ++
  "    uint64_t a3 = a->n[3], a4 = a->n[4], a5 = a->n[5];\n" ++
  "    uint64_t a6 = a->n[6], a7 = a->n[7], a8 = a->n[8];\n" ++
  emitFeShiftDecls feSqrColsIR 2 ++
  emitFeShiftDecls feSqrColsIR 4 ++
  "    secp521r1_uint128 s0, s1, s2, s3, s4, s5, s6, s7, s8, c0;\n" ++
  "    uint64_t o0, o1, o2, o3, o4, o5, o6, o7, o8, c1;\n\n" ++
  emitFeShiftInits feSqrColsIR 2 1 ++
  emitFeShiftInits feSqrColsIR 4 2 ++ "\n" ++
  emitFeParColsC feSqrColsIR "a" ++ "\n" ++
  emitFeCarryWrapTailC ++
  "}\n"

/-- Emit all verified field arithmetic C99 functions. -/
def emitFieldArithC : String :=
  emitFeNormWeakC ++ "\n" ++ emitFeNormC ++ "\n" ++ emitFeNegateC ++ "\n" ++
  emitFeSubC ++ "\n" ++ emitFeMulC ++ "\n" ++ emitFeSqrC

/-! ### Comba 64-bit C99 Pretty-Printer -/

private def emitCombaAddU64C (expr : String) : String :=
  s!"    acc = secp521r1_u128_add_u64(secp521r1_u128_from_u64(c0), {expr});\n" ++
  "    c0 = secp521r1_u128_lo(acc);\n" ++
  "    acc = secp521r1_u128_add_u64(secp521r1_u128_from_u64(c1), secp521r1_u128_hi(acc));\n" ++
  "    c1 = secp521r1_u128_lo(acc);\n" ++
  "    c2 += secp521r1_u128_hi(acc);\n"

private def emitCombaAddProdVarC (prodExpr : String) : String :=
  s!"    acc = secp521r1_u128_add_u64({prodExpr}, c0);\n" ++
  "    c0 = secp521r1_u128_lo(acc);\n" ++
  "    acc = secp521r1_u128_add_u64(secp521r1_u128_from_u64(c1), secp521r1_u128_hi(acc));\n" ++
  "    c1 = secp521r1_u128_lo(acc);\n" ++
  "    c2 += secp521r1_u128_hi(acc);\n"

private def emitCombaTermC (aExpr bExpr : Nat → String) (tm : CombaTerm) : String :=
  let mulExpr := s!"secp521r1_u128_mul({aExpr tm.aIdx}, {bExpr tm.bIdx})"
  match tm.mult with
  | .two =>
      s!"    pt = {mulExpr};\n" ++
      emitCombaAddProdVarC "pt" ++
      emitCombaAddProdVarC "pt"
  | .one =>
      emitCombaAddProdVarC mulExpr

private def emitCombaScheduleC (cols : List CombaCol)
    (aExpr bExpr addExpr outExpr : Nat → String) : String :=
  let total := cols.length
  let rec go (k : Nat) : List CombaCol → String
    | [] => ""
    | col :: rest =>
        let addPart := if col.hasAddend then emitCombaAddU64C (addExpr k) else ""
        let termsPart := String.join (col.terms.map (emitCombaTermC aExpr bExpr))
        let outPart := s!"    {outExpr k} = c0;\n"
        let shiftPart :=
          if k + 1 < total then "    c0 = c1; c1 = c2; c2 = 0;\n" else ""
        addPart ++ termsPart ++ outPart ++ shiftPart ++ go (k + 1) rest
  "    c0 = 0; c1 = 0; c2 = 0;\n" ++ go 0 cols

/-- Emit `secp521r1_scalar_reduce_1042` directly from `scalarFold{1,2,3}ColsIR`. -/
def emitScalarReduce1042C : String :=
  let pLoInits := String.join ((List.range 8).map fun i => s!"    p_lo[{i}] = p[{i}];\n") ++
                  "    p_lo[8] = p[8] & 0x1ffULL;\n"
  let hiInits := String.join ((List.range 8).map fun i =>
                    s!"    hi[{i}] = (p[{8 + i}] >> 9) | (p[{9 + i}] << 55);\n") ++
                 "    hi[8] = p[16] >> 9;\n"
  let fold1 := emitCombaScheduleC scalarFold1ColsIR
    (fun i => s!"hi[{i}]") (fun j => s!"SECP521R1_N_C[{j}]")
    (fun k => s!"p_lo[{k}]") (fun k => s!"t[{k}]")
  let tLoInits := String.join ((List.range 8).map fun i => s!"    t_lo[{i}] = t[{i}];\n") ++
                  "    t_lo[8] = t[8] & 0x1ffULL;\n"
  let hi2Inits := String.join ((List.range 4).map fun i =>
                    s!"    hi2[{i}] = (t[{8 + i}] >> 9) | (t[{9 + i}] << 55);\n") ++
                  "    hi2[4] = t[12] >> 9;\n"
  let fold2 := emitCombaScheduleC scalarFold2ColsIR
    (fun i => s!"hi2[{i}]") (fun j => s!"SECP521R1_N_C[{j}]")
    (fun k => s!"t_lo[{k}]") (fun k => s!"u[{k}]")
  let uLoInits := String.join ((List.range 8).map fun i => s!"    u_lo[{i}] = u[{i}];\n") ++
                  "    u_lo[8] = u[8] & 0x1ffULL;\n" ++
                  "    top = u[8] >> 9;\n"
  let fold3 := emitCombaScheduleC scalarFold3ColsIR
    (fun _ => "top") (fun j => s!"SECP521R1_N_C[{j}]")
    (fun k => s!"u_lo[{k}]") (fun k => s!"v[{k}]")
  let outStores := String.join ((List.range 9).map fun i => s!"    r->d[{i}] = v[{i}];\n")
  "static void secp521r1_scalar_reduce_1042(secp521r1_scalar *r, const uint64_t p[17]) {\n" ++
  "    uint64_t p_lo[9], hi[9], t[13];\n" ++
  "    uint64_t t_lo[9], hi2[5], u[9];\n" ++
  "    uint64_t u_lo[9], v[9];\n" ++
  "    uint64_t top, c0, c1, c2;\n" ++
  "    secp521r1_uint128 acc;\n\n" ++
  "    /* Fold 1: t = p_lo + hi * C */\n" ++
  pLoInits ++ hiInits ++ fold1 ++ "\n" ++
  "    /* Fold 2: u = t_lo + hi2 * C */\n" ++
  tLoInits ++ hi2Inits ++ fold2 ++ "\n" ++
  "    /* Fold 3: v = u_lo + top * C */\n" ++
  uLoInits ++ fold3 ++ "\n" ++
  "    /* Constant-time double conditional subtraction of N */\n" ++
  "    secp521r1_scalar_csub_n(v, secp521r1_scalar_check_overflow_limbs(v));\n" ++
  "    secp521r1_scalar_csub_n(v, secp521r1_scalar_check_overflow_limbs(v));\n\n" ++
  outStores ++
  "}\n"

/-- Emit `secp521r1_scalar_mul` directly from `scalarMulColsIR`. -/
def emitScalarMulC : String :=
  let body := emitCombaScheduleC scalarMulColsIR
    (fun i => s!"a{i}") (fun j => s!"b{j}")
    (fun _ => "0ULL") (fun k => s!"p[{k}]")
  "static void secp521r1_scalar_mul(secp521r1_scalar *r, const secp521r1_scalar *a, const secp521r1_scalar *b) {\n" ++
  "    uint64_t a0 = a->d[0], a1 = a->d[1], a2 = a->d[2];\n" ++
  "    uint64_t a3 = a->d[3], a4 = a->d[4], a5 = a->d[5];\n" ++
  "    uint64_t a6 = a->d[6], a7 = a->d[7], a8 = a->d[8];\n" ++
  "    uint64_t b0 = b->d[0], b1 = b->d[1], b2 = b->d[2];\n" ++
  "    uint64_t b3 = b->d[3], b4 = b->d[4], b5 = b->d[5];\n" ++
  "    uint64_t b6 = b->d[6], b7 = b->d[7], b8 = b->d[8];\n" ++
  "    uint64_t p[17];\n" ++
  "    uint64_t c0, c1, c2;\n" ++
  "    secp521r1_uint128 acc;\n\n" ++
  body ++ "\n" ++
  "    secp521r1_scalar_reduce_1042(r, p);\n" ++
  "}\n"

/-- Emit `secp521r1_scalar_sqr` directly from `scalarSqrColsIR` (45 unique products). -/
def emitScalarSqrC : String :=
  let body := emitCombaScheduleC scalarSqrColsIR
    (fun i => s!"a{i}") (fun j => s!"a{j}")
    (fun _ => "0ULL") (fun k => s!"p[{k}]")
  "static void secp521r1_scalar_sqr(secp521r1_scalar *r, const secp521r1_scalar *a) {\n" ++
  "    uint64_t a0 = a->d[0], a1 = a->d[1], a2 = a->d[2];\n" ++
  "    uint64_t a3 = a->d[3], a4 = a->d[4], a5 = a->d[5];\n" ++
  "    uint64_t a6 = a->d[6], a7 = a->d[7], a8 = a->d[8];\n" ++
  "    uint64_t p[17];\n" ++
  "    uint64_t c0, c1, c2;\n" ++
  "    secp521r1_uint128 acc, pt;\n\n" ++
  body ++ "\n" ++
  "    secp521r1_scalar_reduce_1042(r, p);\n" ++
  "}\n"

/-- Emit `secp521r1_scalar_add` directly from `add9` + single-pass `csubN9WithFlag`. -/
def emitScalarAddC : String :=
  let addSteps := String.join ((List.range 8).map fun i =>
    s!"    carry = secp521r1_add_carry_u64(a{i}, b{i}, carry, &s{i});\n") ++
    "    s8 = a8 + b8 + carry;\n"
  let subSteps := String.join ((List.range 9).map fun i =>
    s!"    borrow = secp521r1_sub_borrow_u64(s{i}, SECP521R1_N[{i}], borrow, &d{i});\n")
  let outStores := String.join ((List.range 9).map fun i =>
    s!"    r->d[{i}] = (s{i} & nmask) | (d{i} & mask);\n")
  "static int secp521r1_scalar_add(secp521r1_scalar *r, const secp521r1_scalar *a, const secp521r1_scalar *b) {\n" ++
  "    uint64_t a0 = a->d[0], a1 = a->d[1], a2 = a->d[2];\n" ++
  "    uint64_t a3 = a->d[3], a4 = a->d[4], a5 = a->d[5];\n" ++
  "    uint64_t a6 = a->d[6], a7 = a->d[7], a8 = a->d[8];\n" ++
  "    uint64_t b0 = b->d[0], b1 = b->d[1], b2 = b->d[2];\n" ++
  "    uint64_t b3 = b->d[3], b4 = b->d[4], b5 = b->d[5];\n" ++
  "    uint64_t b6 = b->d[6], b7 = b->d[7], b8 = b->d[8];\n" ++
  "    uint64_t s0, s1, s2, s3, s4, s5, s6, s7, s8;\n" ++
  "    uint64_t d0, d1, d2, d3, d4, d5, d6, d7, d8;\n" ++
  "    uint64_t carry, borrow, mask, nmask;\n" ++
  "    int ov;\n\n" ++
  "    carry = 0;\n" ++
  addSteps ++ "\n" ++
  "    borrow = 0;\n" ++
  subSteps ++ "\n" ++
  "    ov = (int)(1ULL - borrow);\n" ++
  "    mask = secp521r1_ct_mask_u64(ov);\n" ++
  "    nmask = ~mask;\n\n" ++
  outStores ++
  "    return ov;\n" ++
  "}\n"

/-- Emit `secp521r1_scalar_negate` directly from `scalarSubN9` + constant-time zero mask. -/
def emitScalarNegateC : String :=
  let subSteps := String.join ((List.range 8).map fun i =>
    s!"    borrow = secp521r1_sub_borrow_u64(SECP521R1_N[{i}], a{i}, borrow, &d{i});\n") ++
    "    d8 = (SECP521R1_N[8] - a8) - borrow;\n"
  "static void secp521r1_scalar_negate(secp521r1_scalar *r, const secp521r1_scalar *a) {\n" ++
  "    uint64_t a0 = a->d[0], a1 = a->d[1], a2 = a->d[2];\n" ++
  "    uint64_t a3 = a->d[3], a4 = a->d[4], a5 = a->d[5];\n" ++
  "    uint64_t a6 = a->d[6], a7 = a->d[7], a8 = a->d[8];\n" ++
  "    uint64_t acc = a0 | a1 | a2 | a3 | a4 | a5 | a6 | a7 | a8;\n" ++
  "    uint64_t nz_mask = ~secp521r1_ct_eq_mask_u64(acc, 0ULL);\n" ++
  "    uint64_t d0, d1, d2, d3, d4, d5, d6, d7, d8;\n" ++
  "    uint64_t borrow;\n\n" ++
  "    borrow = 0;\n" ++
  subSteps ++ "\n" ++
  "    r->d[0] = d0 & nz_mask; r->d[1] = d1 & nz_mask; r->d[2] = d2 & nz_mask;\n" ++
  "    r->d[3] = d3 & nz_mask; r->d[4] = d4 & nz_mask; r->d[5] = d5 & nz_mask;\n" ++
  "    r->d[6] = d6 & nz_mask; r->d[7] = d7 & nz_mask; r->d[8] = d8 & nz_mask;\n" ++
  "}\n"

/-- Emit all verified scalar arithmetic C99 functions. -/
def emitScalarArithC : String :=
  emitScalarAddC ++ "\n" ++ emitScalarNegateC ++ "\n" ++
  emitScalarReduce1042C ++ "\n" ++ emitScalarMulC ++ "\n" ++ emitScalarSqrC

/-- Emit a single guarded header `src/arith_generated.h` providing both
    `SECP521R1_ARITH_IMPL_FIELD` and `SECP521R1_ARITH_IMPL_SCALAR` sections. -/
def emitArithHeader : String :=
  "/* AUTO-GENERATED from `Secp521r1.ArithIR`. DO NOT EDIT BY HAND.\n" ++
  " * Every routine below is mechanically synthesized from the exact IR schedules\n" ++
  " * proved universally correct and overflow-free in proofs/Secp521r1Proofs/ArithIR.lean.\n" ++
  " */\n\n" ++
  "#ifdef SECP521R1_ARITH_IMPL_FIELD\n" ++
  "#ifndef SECP521R1_ARITH_GENERATED_FIELD_H\n" ++
  "#define SECP521R1_ARITH_GENERATED_FIELD_H\n\n" ++
  emitFieldArithC ++ "\n" ++
  "#endif /* SECP521R1_ARITH_GENERATED_FIELD_H */\n" ++
  "#endif /* SECP521R1_ARITH_IMPL_FIELD */\n\n" ++
  "#ifdef SECP521R1_ARITH_IMPL_SCALAR\n" ++
  "#ifndef SECP521R1_ARITH_GENERATED_SCALAR_H\n" ++
  "#define SECP521R1_ARITH_GENERATED_SCALAR_H\n\n" ++
  emitScalarArithC ++ "\n" ++
  "#endif /* SECP521R1_ARITH_GENERATED_SCALAR_H */\n" ++
  "#endif /* SECP521R1_ARITH_IMPL_SCALAR */\n"

end Secp521r1.ArithIR
