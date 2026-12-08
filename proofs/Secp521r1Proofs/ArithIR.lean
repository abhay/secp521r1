/-
  Fiat-Crypto-style verified straight-line arithmetic IR and C99 code generator
  for NIST P-521 9x58-bit field arithmetic and 9x64-bit scalar arithmetic.

  The exact same Lean 4 IR schedules (`feNormWeakSchedule`, `feMulColsIR`,
  `feSqrColsIR`, `scalarMulColsIR`, `scalarSqrColsIR`, `scalarFold1ColsIR`,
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

theorem feWeakNorm_toLimbsLt62 {a : Fe} (h : a.WeakNorm) : FeLimbsLt a (2 ^ 62) := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold FeLimbsLt B58 B57 at *
  exact ⟨by omega, by omega, by omega, by omega, by omega,
         by omega, by omega, by omega, by omega⟩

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

/-- Evaluate a column's list of terms left-to-right (matching C accumulation order). -/
def evalFeTermList (a b : Fe) : List FeTerm → Nat
  | [] => 0
  | t :: ts => evalFeTerm a b t + evalFeTermList a b ts

/-- Evaluate a 9-column field schedule into raw column sums. -/
def evalFeColsRaw (cols : List (List FeTerm)) (a b : Fe) : Fe :=
  match cols with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8] =>
      ⟨ evalFeTermList a b c0,
        evalFeTermList a b c1,
        evalFeTermList a b c2,
        evalFeTermList a b c3,
        evalFeTermList a b c4,
        evalFeTermList a b c5,
        evalFeTermList a b c6,
        evalFeTermList a b c7,
        evalFeTermList a b c8 ⟩
  | _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Straight-line column carry + wrap pass for `fe_mul` / `fe_sqr`.
    Stops with `out1 = o1 + c1 < 2^58 + 2^10 < 2^59`, which already satisfies `WeakNorm`
    without a redundant trailing `fe_normalize_weak`. -/
def evalFeColsCarryWrap (raw : Fe) : Fe :=
  let (o, c) := carryChain raw
  let c0 := c + o.n0
  let o0 := c0 % B58
  let c1 := c0 / B58
  ⟨o0, o.n1 + c1, o.n2, o.n3, o.n4, o.n5, o.n6, o.n7, o.n8⟩

/-- Overflow-freedom predicate for a 9-column field schedule on inputs `a, b`:
    1. Every pre-shifted operand `coeff * a[i]` fits in `uint64_t` (`< 2^64`).
    2. Every 128-bit column accumulator `t0..t8` and wrap accumulator `c0` fits in `uint128_t` (`< 2^128`).
    3. Wrapped carry `c1` and final `out1 = o1 + c1` fit in `uint64_t` (`< 2^64`). -/
def feColsNoOverflow (cols : List (List FeTerm)) (a b : Fe) : Prop :=
  (∀ col ∈ cols, ∀ tm ∈ col, tm.coeff * feLimb a tm.aIdx < B64 ∧ feLimb b tm.bIdx < B64) ∧
  let raw := evalFeColsRaw cols a b
  let t0 := raw.n0
  let t1 := t0 / B58 + raw.n1
  let t2 := t1 / B58 + raw.n2
  let t3 := t2 / B58 + raw.n3
  let t4 := t3 / B58 + raw.n4
  let t5 := t4 / B58 + raw.n5
  let t6 := t5 / B58 + raw.n6
  let t7 := t6 / B58 + raw.n7
  let t8 := t7 / B58 + raw.n8
  let c0 := t8 / B57 + t0 % B58
  let c1 := c0 / B58
  t0 < B128 ∧ t1 < B128 ∧ t2 < B128 ∧ t3 < B128 ∧
  t4 < B128 ∧ t5 < B128 ∧ t6 < B128 ∧ t7 < B128 ∧
  t8 < B128 ∧ c0 < B128 ∧ c1 < B64 ∧ (t1 % B58) + c1 < B64

/-- Core IR evaluator for field multiplication (assuming weakly bounded inputs). -/
def evalFeMulCoreIR (a b : Fe) : Fe :=
  evalFeColsCarryWrap (evalFeColsRaw feMulColsIR a b)

/-- Core IR evaluator for field squaring (assuming weakly bounded input). -/
def evalFeSqrCoreIR (a : Fe) : Fe :=
  evalFeColsCarryWrap (evalFeColsRaw feSqrColsIR a a)

/-- Full IR evaluator for `secp521r1_fe_mul` (normalizes inputs weakly first, matching C). -/
def evalFeMulIR (a b : Fe) : Fe :=
  evalFeMulCoreIR (evalFeNormWeakIR a) (evalFeNormWeakIR b)

/-- Full IR evaluator for `secp521r1_fe_sqr` (normalizes input weakly first, matching C). -/
def evalFeSqrIR (a : Fe) : Fe :=
  evalFeSqrCoreIR (evalFeNormWeakIR a)

theorem evalFeColsRaw_mul_eq (a b : Fe) :
    evalFeColsRaw feMulColsIR a b = Field.feMulCols a b := by
  simp only [evalFeColsRaw, feMulColsIR, evalFeTermList, evalFeTerm, feLimb, Field.feMulCols]
  congr 1 <;> grind

theorem evalFeColsRaw_sqr_eq (a : Fe) :
    evalFeColsRaw feSqrColsIR a a = Field.feMulCols a a := by
  have hsym := feSqr_cols_eq_feMul_cols a
  rcases hsym with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  simp only [evalFeColsRaw, feSqrColsIR, evalFeTermList, evalFeTerm, feLimb, Field.feMulCols]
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
  rcases cc with ⟨o, c⟩
  dsimp only at hex ⊢
  have hwrap :
      (Fe.mk ((c + o.n0) % B58) (o.n1 + (c + o.n0) / B58)
        o.n2 o.n3 o.n4 o.n5 o.n6 o.n7 o.n8).toNat = o.toNat + c := by
    unfold Fe.toNat B58
    dsimp only
    have hdm := dm_eq_ir (c + o.n0) (2 ^ 58)
    omega
  rw [hwrap, ← hex, Nat.mul_comm c (2 ^ 521), mersenne_fold]

private theorem feMulCols_accum_bounds (a b : Fe) (ha : a.Bounded59) (hb : b.Bounded59) :
    let cols := Field.feMulCols a b
    let t0 := cols.n0
    let t1 := t0 / B58 + cols.n1
    let t2 := t1 / B58 + cols.n2
    let t3 := t2 / B58 + cols.n3
    let t4 := t3 / B58 + cols.n4
    let t5 := t4 / B58 + cols.n5
    let t6 := t5 / B58 + cols.n6
    let t7 := t6 / B58 + cols.n7
    let t8 := t7 / B58 + cols.n8
    let c0 := t8 / B57 + t0 % B58
    t0 < B128 ∧ t1 < B128 ∧ t2 < B128 ∧ t3 < B128 ∧
    t4 < B128 ∧ t5 < B128 ∧ t6 < B128 ∧ t7 < B128 ∧
    t8 < B128 ∧ c0 < B128 ∧ c0 / B58 < 2 ^ 11 := by
  have hno := feMul_no_u128_overflow a b ha hb
  have htight :
      let cols := Field.feMulCols a b
      let t0 := cols.n0
      let t1 := t0 / B58 + cols.n1
      let t2 := t1 / B58 + cols.n2
      let t3 := t2 / B58 + cols.n3
      let t4 := t3 / B58 + cols.n4
      let t5 := t4 / B58 + cols.n5
      let t6 := t5 / B58 + cols.n6
      let t7 := t6 / B58 + cols.n7
      let t8 := t7 / B58 + cols.n8
      let c0 := t8 / B57 + t0 % B58
      c0 / B58 < 2 ^ 11 := by
    rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
    rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
    have pm : ∀ x y : Nat, x < 2 ^ 59 → y < 2 ^ 59 → x * y < 2 ^ 118 := by
      intro x y hx hy
      calc x * y < 2 ^ 59 * 2 ^ 59 := Nat.mul_lt_mul_of_lt_of_lt hx hy
        _ = 2 ^ 118 := by omega
    have hb8' : b.n8 < 2 ^ 59 := by omega
    have ha8' : a.n8 < 2 ^ 59 := by omega
    have h00 := pm _ _ ha0 hb0; have h01 := pm _ _ ha0 hb1; have h02 := pm _ _ ha0 hb2
    have h03 := pm _ _ ha0 hb3; have h04 := pm _ _ ha0 hb4; have h05 := pm _ _ ha0 hb5
    have h06 := pm _ _ ha0 hb6; have h07 := pm _ _ ha0 hb7; have h08 := pm _ _ ha0 hb8'
    have h10 := pm _ _ ha1 hb0; have h11 := pm _ _ ha1 hb1; have h12 := pm _ _ ha1 hb2
    have h13 := pm _ _ ha1 hb3; have h14 := pm _ _ ha1 hb4; have h15 := pm _ _ ha1 hb5
    have h16 := pm _ _ ha1 hb6; have h17 := pm _ _ ha1 hb7; have h18 := pm _ _ ha1 hb8'
    have h20 := pm _ _ ha2 hb0; have h21 := pm _ _ ha2 hb1; have h22 := pm _ _ ha2 hb2
    have h23 := pm _ _ ha2 hb3; have h24 := pm _ _ ha2 hb4; have h25 := pm _ _ ha2 hb5
    have h26 := pm _ _ ha2 hb6; have h27 := pm _ _ ha2 hb7; have h28 := pm _ _ ha2 hb8'
    have h30 := pm _ _ ha3 hb0; have h31 := pm _ _ ha3 hb1; have h32 := pm _ _ ha3 hb2
    have h33 := pm _ _ ha3 hb3; have h34 := pm _ _ ha3 hb4; have h35 := pm _ _ ha3 hb5
    have h36 := pm _ _ ha3 hb6; have h37 := pm _ _ ha3 hb7; have h38 := pm _ _ ha3 hb8'
    have h40 := pm _ _ ha4 hb0; have h41 := pm _ _ ha4 hb1; have h42 := pm _ _ ha4 hb2
    have h43 := pm _ _ ha4 hb3; have h44 := pm _ _ ha4 hb4; have h45 := pm _ _ ha4 hb5
    have h46 := pm _ _ ha4 hb6; have h47 := pm _ _ ha4 hb7; have h48 := pm _ _ ha4 hb8'
    have h50 := pm _ _ ha5 hb0; have h51 := pm _ _ ha5 hb1; have h52 := pm _ _ ha5 hb2
    have h53 := pm _ _ ha5 hb3; have h54 := pm _ _ ha5 hb4; have h55 := pm _ _ ha5 hb5
    have h56 := pm _ _ ha5 hb6; have h57 := pm _ _ ha5 hb7; have h58 := pm _ _ ha5 hb8'
    have h60 := pm _ _ ha6 hb0; have h61 := pm _ _ ha6 hb1; have h62 := pm _ _ ha6 hb2
    have h63 := pm _ _ ha6 hb3; have h64 := pm _ _ ha6 hb4; have h65 := pm _ _ ha6 hb5
    have h66 := pm _ _ ha6 hb6; have h67 := pm _ _ ha6 hb7; have h68 := pm _ _ ha6 hb8'
    have h70 := pm _ _ ha7 hb0; have h71 := pm _ _ ha7 hb1; have h72 := pm _ _ ha7 hb2
    have h73 := pm _ _ ha7 hb3; have h74 := pm _ _ ha7 hb4; have h75 := pm _ _ ha7 hb5
    have h76 := pm _ _ ha7 hb6; have h77 := pm _ _ ha7 hb7; have h78 := pm _ _ ha7 hb8'
    have h80 := pm _ _ ha8' hb0; have h81 := pm _ _ ha8' hb1; have h82 := pm _ _ ha8' hb2
    have h83 := pm _ _ ha8' hb3; have h84 := pm _ _ ha8' hb4; have h85 := pm _ _ ha8' hb5
    have h86 := pm _ _ ha8' hb6; have h87 := pm _ _ ha8' hb7; have h88 := pm _ _ ha8' hb8'
    dsimp only [Field.feMulCols, B58, B57]
    generalize hc0 : a.n0*b.n0 + 2*(a.n1*b.n8 + a.n2*b.n7 + a.n3*b.n6 + a.n4*b.n5 + a.n5*b.n4 + a.n6*b.n3 + a.n7*b.n2 + a.n8*b.n1) = col0
    generalize hc1 : a.n0*b.n1 + a.n1*b.n0 + 2*(a.n2*b.n8 + a.n3*b.n7 + a.n4*b.n6 + a.n5*b.n5 + a.n6*b.n4 + a.n7*b.n3 + a.n8*b.n2) = col1
    generalize hc2 : a.n0*b.n2 + a.n1*b.n1 + a.n2*b.n0 + 2*(a.n3*b.n8 + a.n4*b.n7 + a.n5*b.n6 + a.n6*b.n5 + a.n7*b.n4 + a.n8*b.n3) = col2
    generalize hc3 : a.n0*b.n3 + a.n1*b.n2 + a.n2*b.n1 + a.n3*b.n0 + 2*(a.n4*b.n8 + a.n5*b.n7 + a.n6*b.n6 + a.n7*b.n5 + a.n8*b.n4) = col3
    generalize hc4 : a.n0*b.n4 + a.n1*b.n3 + a.n2*b.n2 + a.n3*b.n1 + a.n4*b.n0 + 2*(a.n5*b.n8 + a.n6*b.n7 + a.n7*b.n6 + a.n8*b.n5) = col4
    generalize hc5 : a.n0*b.n5 + a.n1*b.n4 + a.n2*b.n3 + a.n3*b.n2 + a.n4*b.n1 + a.n5*b.n0 + 2*(a.n6*b.n8 + a.n7*b.n7 + a.n8*b.n6) = col5
    generalize hc6 : a.n0*b.n6 + a.n1*b.n5 + a.n2*b.n4 + a.n3*b.n3 + a.n4*b.n2 + a.n5*b.n1 + a.n6*b.n0 + 2*(a.n7*b.n8 + a.n8*b.n7) = col6
    generalize hc7 : a.n0*b.n7 + a.n1*b.n6 + a.n2*b.n5 + a.n3*b.n4 + a.n4*b.n3 + a.n5*b.n2 + a.n6*b.n1 + a.n7*b.n0 + 2*(a.n8*b.n8) = col7
    generalize hc8 : a.n0*b.n8 + a.n1*b.n7 + a.n2*b.n6 + a.n3*b.n5 + a.n4*b.n4 + a.n5*b.n3 + a.n6*b.n2 + a.n7*b.n1 + a.n8*b.n0 = col8
    have b0 : col0 < 2 ^ 123 := by omega
    have b1 : col1 < 2 ^ 123 := by omega
    have b2 : col2 < 2 ^ 123 := by omega
    have b3 : col3 < 2 ^ 123 := by omega
    have b4 : col4 < 2 ^ 123 := by omega
    have b5 : col5 < 2 ^ 123 := by omega
    have b6 : col6 < 2 ^ 123 := by omega
    have b7 : col7 < 2 ^ 123 := by omega
    have b8 : col8 < 2 ^ 123 := by omega
    have step : ∀ s col : Nat, s < 2 ^ 124 → col < 2 ^ 123 → s / 2 ^ 58 + col < 2 ^ 124 := by
      intro s col hs hcol; omega
    have s0 : col0 < 2 ^ 124 := by omega
    have s1 := step _ _ s0 b1
    have s2 := step _ _ s1 b2
    have s3 := step _ _ s2 b3
    have s4 := step _ _ s3 b4
    have s5 := step _ _ s4 b5
    have s6 := step _ _ s5 b6
    have s7 := step _ _ s6 b7
    have s8 := step _ _ s7 b8
    omega
  unfold B128
  exact ⟨hno.1, hno.2.1, hno.2.2.1, hno.2.2.2.1, hno.2.2.2.2.1,
         hno.2.2.2.2.2.1, hno.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.1,
         hno.2.2.2.2.2.2.2.2.1, hno.2.2.2.2.2.2.2.2.2.1, htight⟩

private theorem feLimb_lt_59_of_bounded59 {a : Fe} (ha : a.Bounded59) (i : Nat) :
    feLimb a i < 2 ^ 59 := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold feLimb
  split <;> omega

private theorem feMulColsIR_coeff_le_4 :
    ∀ col ∈ feMulColsIR, ∀ tm ∈ col, tm.coeff ≤ 4 := by
  decide

private theorem feSqrColsIR_coeff_le_4 :
    ∀ col ∈ feSqrColsIR, ∀ tm ∈ col, tm.coeff ≤ 4 := by
  decide

private theorem carryChain_c_eq (raw : Fe) :
    (carryChain raw).2 =
      ((((((((raw.n0 / B58 + raw.n1) / B58 + raw.n2) / B58 + raw.n3) / B58 + raw.n4) / B58
        + raw.n5) / B58 + raw.n6) / B58 + raw.n7) / B58 + raw.n8) / B57 := by
  unfold carryChain
  dsimp only
  have h1 : raw.n1 + raw.n0 / B58 = raw.n0 / B58 + raw.n1 := Nat.add_comm _ _
  rw [h1]
  generalize raw.n0 / B58 + raw.n1 = s1
  have h2 : raw.n2 + s1 / B58 = s1 / B58 + raw.n2 := Nat.add_comm _ _
  rw [h2]
  generalize s1 / B58 + raw.n2 = s2
  have h3 : raw.n3 + s2 / B58 = s2 / B58 + raw.n3 := Nat.add_comm _ _
  rw [h3]
  generalize s2 / B58 + raw.n3 = s3
  have h4 : raw.n4 + s3 / B58 = s3 / B58 + raw.n4 := Nat.add_comm _ _
  rw [h4]
  generalize s3 / B58 + raw.n4 = s4
  have h5 : raw.n5 + s4 / B58 = s4 / B58 + raw.n5 := Nat.add_comm _ _
  rw [h5]
  generalize s4 / B58 + raw.n5 = s5
  have h6 : raw.n6 + s5 / B58 = s5 / B58 + raw.n6 := Nat.add_comm _ _
  rw [h6]
  generalize s5 / B58 + raw.n6 = s6
  have h7 : raw.n7 + s6 / B58 = s6 / B58 + raw.n7 := Nat.add_comm _ _
  rw [h7]
  generalize s6 / B58 + raw.n7 = s7
  have h8 : raw.n8 + s7 / B58 = s7 / B58 + raw.n8 := Nat.add_comm _ _
  rw [h8]

/-- Core theorem: `evalFeMulCoreIR` is exact mod `P`, produces `WeakNorm`, and has zero
    64-bit/128-bit overflow for all `Bounded59` inputs. -/
theorem feMulCoreIR_correct (a b : Fe) (ha : a.Bounded59) (hb : b.Bounded59) :
    (evalFeMulCoreIR a b).toNat % P = (a.toNat * b.toNat) % P ∧
    (evalFeMulCoreIR a b).WeakNorm ∧
    feColsNoOverflow feMulColsIR a b := by
  have hraw := evalFeColsRaw_mul_eq a b
  have hacc := feMulCols_accum_bounds a b ha hb
  have hmod : (evalFeMulCoreIR a b).toNat % P = (a.toNat * b.toNat) % P := by
    unfold evalFeMulCoreIR
    rw [evalFeColsCarryWrap_mod, hraw, feMulCols_mod]
  have hwn : (evalFeMulCoreIR a b).WeakNorm := by
    unfold evalFeMulCoreIR evalFeColsCarryWrap
    rw [hraw]
    have hcb := carryChain_bounds (Field.feMulCols a b)
    have hcc := carryChain_c_eq (Field.feMulCols a b)
    have hc_lt : ((carryChain (Field.feMulCols a b)).2 + (carryChain (Field.feMulCols a b)).1.n0) / B58 < 2 ^ 11 := by
      have hn0 : (carryChain (Field.feMulCols a b)).1.n0 = (Field.feMulCols a b).n0 % B58 := rfl
      rw [hcc, hn0]
      exact hacc.2.2.2.2.2.2.2.2.2.2
    unfold Fe.WeakNorm B58 B57 at *
    dsimp only at *
    omega
  have hno : feColsNoOverflow feMulColsIR a b := by
    unfold feColsNoOverflow
    refine ⟨?_, ?_⟩
    · intro col hcol tm htm
      have hc := feMulColsIR_coeff_le_4 col hcol tm htm
      have hal := feLimb_lt_59_of_bounded59 ha tm.aIdx
      have hbl := feLimb_lt_59_of_bounded59 hb tm.bIdx
      have hmul_lt : tm.coeff * feLimb a tm.aIdx < 2 ^ 64 :=
        calc tm.coeff * feLimb a tm.aIdx
            ≤ 4 * feLimb a tm.aIdx := Nat.mul_le_mul_right _ hc
          _ < 2 ^ 64 := by omega
      unfold B64
      exact ⟨hmul_lt, by omega⟩
    · rw [hraw]
      dsimp only at hacc ⊢
      unfold B58 B64 B128 at *
      refine ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.1,
              hacc.2.2.2.2.2.1, hacc.2.2.2.2.2.2.1, hacc.2.2.2.2.2.2.2.1,
              hacc.2.2.2.2.2.2.2.2.1, hacc.2.2.2.2.2.2.2.2.2.1, by omega, by omega⟩
  exact ⟨hmod, hwn, hno⟩

/-- Core theorem: `evalFeSqrCoreIR` is exact mod `P`, produces `WeakNorm`, and has zero
    64-bit/128-bit overflow for all `Bounded59` inputs. -/
theorem feSqrCoreIR_correct (a : Fe) (ha : a.Bounded59) :
    (evalFeSqrCoreIR a).toNat % P = (a.toNat * a.toNat) % P ∧
    (evalFeSqrCoreIR a).WeakNorm ∧
    feColsNoOverflow feSqrColsIR a a := by
  have hraw := evalFeColsRaw_sqr_eq a
  have hmul := feMulCoreIR_correct a a ha ha
  have heq : evalFeSqrCoreIR a = evalFeMulCoreIR a a := by
    unfold evalFeSqrCoreIR evalFeMulCoreIR
    rw [hraw, evalFeColsRaw_mul_eq]
  have hacc := feMulCols_accum_bounds a a ha ha
  have hno : feColsNoOverflow feSqrColsIR a a := by
    unfold feColsNoOverflow
    refine ⟨?_, ?_⟩
    · intro col hcol tm htm
      have hc := feSqrColsIR_coeff_le_4 col hcol tm htm
      have hal := feLimb_lt_59_of_bounded59 ha tm.aIdx
      have hbl := feLimb_lt_59_of_bounded59 ha tm.bIdx
      have hmul_lt : tm.coeff * feLimb a tm.aIdx < 2 ^ 64 :=
        calc tm.coeff * feLimb a tm.aIdx
            ≤ 4 * feLimb a tm.aIdx := Nat.mul_le_mul_right _ hc
          _ < 2 ^ 64 := by omega
      unfold B64
      exact ⟨hmul_lt, by omega⟩
    · rw [hraw]
      dsimp only at hacc ⊢
      unfold B58 B64 B128 at *
      refine ⟨hacc.1, hacc.2.1, hacc.2.2.1, hacc.2.2.2.1, hacc.2.2.2.2.1,
              hacc.2.2.2.2.2.1, hacc.2.2.2.2.2.2.1, hacc.2.2.2.2.2.2.2.1,
              hacc.2.2.2.2.2.2.2.2.1, hacc.2.2.2.2.2.2.2.2.2.1, by omega, by omega⟩
  rw [heq]
  exact ⟨hmul.1, hmul.2.1, hno⟩

/-- Full theorem for `secp521r1_fe_mul` on any inputs with limbs `< 2^62`:
    exact mod `P`, `WeakNorm` output, and zero overflow in both input normalization and multiply. -/
theorem feMulIR_correct_u62 (a b : Fe) (ha : FeLimbsLt a (2 ^ 62)) (hb : FeLimbsLt b (2 ^ 62)) :
    (evalFeMulIR a b).toNat % P = (a.toNat * b.toNat) % P ∧
    (evalFeMulIR a b).WeakNorm ∧
    feCarryScheduleNoU64Overflow feNormWeakSchedule a ∧
    feCarryScheduleNoU64Overflow feNormWeakSchedule b ∧
    feColsNoOverflow feMulColsIR (evalFeNormWeakIR a) (evalFeNormWeakIR b) := by
  have hna := feNormWeakIR_correct a ha
  have hnb := feNormWeakIR_correct b hb
  have hcore := feMulCoreIR_correct (evalFeNormWeakIR a) (evalFeNormWeakIR b)
    hna.2.1.toBounded59 hnb.2.1.toBounded59
  have hmod : (evalFeMulIR a b).toNat % P = (a.toNat * b.toNat) % P := by
    unfold evalFeMulIR
    rw [hcore.1, Nat.mul_mod, hna.1, hnb.1, ← Nat.mul_mod]
  exact ⟨hmod, hcore.2.1, hna.2.2, hnb.2.2, hcore.2.2⟩

/-- Flagship theorem: `evalFeMulIR` on `WeakNorm` inputs is exact mod `P`, `WeakNorm`,
    and overflow-free. -/
theorem feMulIR_correct (a b : Fe) (ha : a.WeakNorm) (hb : b.WeakNorm) :
    (evalFeMulIR a b).toNat % P = (a.toNat * b.toNat) % P ∧
    (evalFeMulIR a b).WeakNorm ∧
    feColsNoOverflow feMulColsIR (evalFeNormWeakIR a) (evalFeNormWeakIR b) := by
  have h := feMulIR_correct_u62 a b (feWeakNorm_toLimbsLt62 ha) (feWeakNorm_toLimbsLt62 hb)
  exact ⟨h.1, h.2.1, h.2.2.2.2⟩

/-- Full theorem for `secp521r1_fe_sqr` on any input with limbs `< 2^62`:
    exact mod `P`, `WeakNorm` output, and zero overflow in both input normalization and squaring. -/
theorem feSqrIR_correct_u62 (a : Fe) (ha : FeLimbsLt a (2 ^ 62)) :
    (evalFeSqrIR a).toNat % P = (a.toNat * a.toNat) % P ∧
    (evalFeSqrIR a).WeakNorm ∧
    feCarryScheduleNoU64Overflow feNormWeakSchedule a ∧
    feColsNoOverflow feSqrColsIR (evalFeNormWeakIR a) (evalFeNormWeakIR a) := by
  have hna := feNormWeakIR_correct a ha
  have hcore := feSqrCoreIR_correct (evalFeNormWeakIR a) hna.2.1.toBounded59
  have hmod : (evalFeSqrIR a).toNat % P = (a.toNat * a.toNat) % P := by
    unfold evalFeSqrIR
    rw [hcore.1, Nat.mul_mod, hna.1, ← Nat.mul_mod]
  exact ⟨hmod, hcore.2.1, hna.2.2, hcore.2.2⟩

/-- Flagship theorem: `evalFeSqrIR` on `WeakNorm` inputs is exact mod `P`, `WeakNorm`,
    and overflow-free. -/
theorem feSqrIR_correct (a : Fe) (ha : a.WeakNorm) :
    (evalFeSqrIR a).toNat % P = (a.toNat * a.toNat) % P ∧
    (evalFeSqrIR a).WeakNorm ∧
    feColsNoOverflow feSqrColsIR (evalFeNormWeakIR a) (evalFeNormWeakIR a) := by
  have h := feSqrIR_correct_u62 a (feWeakNorm_toLimbsLt62 ha)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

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

def csubN9 (v : Scalar9) : Scalar9 :=
  let (s0, br0) := csubN9Step v.d0 (nLimb 0) 0
  let (s1, br1) := csubN9Step v.d1 (nLimb 1) br0
  let (s2, br2) := csubN9Step v.d2 (nLimb 2) br1
  let (s3, br3) := csubN9Step v.d3 (nLimb 3) br2
  let (s4, br4) := csubN9Step v.d4 (nLimb 4) br3
  let (s5, br5) := csubN9Step v.d5 (nLimb 5) br4
  let (s6, br6) := csubN9Step v.d6 (nLimb 6) br5
  let (s7, br7) := csubN9Step v.d7 (nLimb 7) br6
  let (s8, br8) := csubN9Step v.d8 (nLimb 8) br7
  if br8 == 0 then ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8⟩ else v

private theorem csubN9Step_spec (di ni borrow : Nat)
    (hdi : di < B64) (hni : ni < B64) (hbr : borrow ≤ 1) :
    let (diff, br') := csubN9Step di ni borrow
    diff < B64 ∧ br' ≤ 1 ∧ diff + ni + borrow = di + br' * B64 := by
  unfold csubN9Step B64 at *
  dsimp only
  split <;> split <;> omega

theorem csubN9_spec (v : Scalar9) (hv : v.LimbsU64) :
    (csubN9 v).LimbsU64 ∧ (csubN9 v).toNat = csubN v.toNat := by
  rcases hv with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold csubN9 csubN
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
    exact ⟨⟨e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1, e7.1, e8.1⟩, hsub_eq⟩
  · have hbr1 : br8 = 1 := by clear h0 h1 h2 h3 h4 h5 h6 h7 h8 e0 e1 e2 e3 e4 e5 e6 e7 e8 hN hsum hs_lt hv_lt; omega
    have hsum1 : (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat + N = v.toNat + 2 ^ 576 := by
      rw [hbr1, Nat.one_mul] at hsum; exact hsum
    have hlt : ¬ (v.toNat ≥ N) := by
      intro hge
      have h1 : (Scalar9.mk s0 s1 s2 s3 s4 s5 s6 s7 s8).toNat + N < 2 ^ 576 + v.toNat :=
        Nat.add_lt_add_of_lt_of_le hs_lt hge
      rw [Nat.add_comm (2 ^ 576) v.toNat, ← hsum1] at h1
      exact Nat.lt_irrefl _ h1
    have hneq : (br8 == 0) = false := beq_false_of_ne hbr0
    simp only [hneq, Bool.false_eq_true, ↓reduceIte, hlt]
    exact ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩, trivial⟩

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

private def emitFeColTermsC (bPrefix : String) (colIdx : Nat) (terms : List FeTerm) : String :=
  let rec go (first : Bool) : List FeTerm → String
    | [] => ""
    | tm :: rest =>
        let lhs := feShiftVarName tm.aIdx tm.coeff
        let rhs := s!"{bPrefix}{tm.bIdx}"
        let line :=
          if first && colIdx == 0 then
            s!"    t = secp521r1_u128_mul({lhs}, {rhs});\n"
          else
            s!"    t = secp521r1_u128_add(t, secp521r1_u128_mul({lhs}, {rhs}));\n"
        line ++ go false rest
  let bits := if colIdx == 8 then 57 else 58
  s!"    /* Column {colIdx} */\n" ++
  go true terms ++
  s!"    out[{colIdx}] = secp521r1_u128_lo(t) & {maskMacro bits};\n" ++
  s!"    t = secp521r1_u128_rshift(t, {bits});\n\n"

private def emitFeColsC (cols : List (List FeTerm)) (bPrefix : String) : String :=
  let rec go (k : Nat) : List (List FeTerm) → String
    | [] => ""
    | c :: cs => emitFeColTermsC bPrefix k c ++ go (k + 1) cs
  go 0 cols

/-- Emit `secp521r1_fe_mul` directly from `feMulColsIR`. -/
def emitFeMulC : String :=
  "static void secp521r1_fe_mul(secp521r1_fe *r, const secp521r1_fe *a, const secp521r1_fe *b) {\n" ++
  "    secp521r1_fe ta = *a;\n" ++
  "    secp521r1_fe tb = *b;\n" ++
  "    uint64_t a0, a1, a2, a3, a4, a5, a6, a7, a8;\n" ++
  "    uint64_t b0, b1, b2, b3, b4, b5, b6, b7, b8;\n" ++
  emitFeShiftDecls feMulColsIR 2 ++
  emitFeShiftDecls feMulColsIR 4 ++
  "    secp521r1_uint128 t, c0;\n" ++
  "    uint64_t out[9];\n" ++
  "    uint64_t c1;\n\n" ++
  "    secp521r1_fe_normalize_weak(&ta);\n" ++
  "    secp521r1_fe_normalize_weak(&tb);\n\n" ++
  "    a0 = ta.n[0]; a1 = ta.n[1]; a2 = ta.n[2]; a3 = ta.n[3]; a4 = ta.n[4];\n" ++
  "    a5 = ta.n[5]; a6 = ta.n[6]; a7 = ta.n[7]; a8 = ta.n[8];\n" ++
  "    b0 = tb.n[0]; b1 = tb.n[1]; b2 = tb.n[2]; b3 = tb.n[3]; b4 = tb.n[4];\n" ++
  "    b5 = tb.n[5]; b6 = tb.n[6]; b7 = tb.n[7]; b8 = tb.n[8];\n\n" ++
  emitFeShiftInits feMulColsIR 2 1 ++
  emitFeShiftInits feMulColsIR 4 2 ++ "\n" ++
  emitFeColsC feMulColsIR "b" ++
  "    c0 = secp521r1_u128_add_u64(t, out[0]);\n" ++
  "    out[0] = secp521r1_u128_lo(c0) & SECP521R1_FE_MASK58;\n" ++
  "    c1 = secp521r1_u128_lo(secp521r1_u128_rshift(c0, 58));\n" ++
  "    out[1] += c1;\n\n" ++
  "    r->n[0] = out[0]; r->n[1] = out[1]; r->n[2] = out[2];\n" ++
  "    r->n[3] = out[3]; r->n[4] = out[4]; r->n[5] = out[5];\n" ++
  "    r->n[6] = out[6]; r->n[7] = out[7]; r->n[8] = out[8];\n" ++
  "}\n"

/-- Emit `secp521r1_fe_sqr` directly from `feSqrColsIR`. -/
def emitFeSqrC : String :=
  "static void secp521r1_fe_sqr(secp521r1_fe *r, const secp521r1_fe *a) {\n" ++
  "    secp521r1_fe ta = *a;\n" ++
  "    uint64_t a0, a1, a2, a3, a4, a5, a6, a7, a8;\n" ++
  emitFeShiftDecls feSqrColsIR 2 ++
  emitFeShiftDecls feSqrColsIR 4 ++
  "    secp521r1_uint128 t, c0;\n" ++
  "    uint64_t out[9];\n" ++
  "    uint64_t c1;\n\n" ++
  "    secp521r1_fe_normalize_weak(&ta);\n\n" ++
  "    a0 = ta.n[0]; a1 = ta.n[1]; a2 = ta.n[2]; a3 = ta.n[3]; a4 = ta.n[4];\n" ++
  "    a5 = ta.n[5]; a6 = ta.n[6]; a7 = ta.n[7]; a8 = ta.n[8];\n\n" ++
  emitFeShiftInits feSqrColsIR 2 1 ++
  emitFeShiftInits feSqrColsIR 4 2 ++ "\n" ++
  emitFeColsC feSqrColsIR "a" ++
  "    c0 = secp521r1_u128_add_u64(t, out[0]);\n" ++
  "    out[0] = secp521r1_u128_lo(c0) & SECP521R1_FE_MASK58;\n" ++
  "    c1 = secp521r1_u128_lo(secp521r1_u128_rshift(c0, 58));\n" ++
  "    out[1] += c1;\n\n" ++
  "    r->n[0] = out[0]; r->n[1] = out[1]; r->n[2] = out[2];\n" ++
  "    r->n[3] = out[3]; r->n[4] = out[4]; r->n[5] = out[5];\n" ++
  "    r->n[6] = out[6]; r->n[7] = out[7]; r->n[8] = out[8];\n" ++
  "}\n"

/-- Emit all verified field arithmetic C99 functions. -/
def emitFieldArithC : String :=
  emitFeNormWeakC ++ "\n" ++ emitFeMulC ++ "\n" ++ emitFeSqrC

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

/-- Emit all verified scalar arithmetic C99 functions. -/
def emitScalarArithC : String :=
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
