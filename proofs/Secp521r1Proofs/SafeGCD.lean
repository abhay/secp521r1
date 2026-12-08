/-
  Formal verification of Bernstein-Yang 2019 `safegcd` (`modinv64` in 9x62-bit
  signed limbs) for NIST P-521 field inversion (mod P = 2^521 - 1) and scalar
  inversion (mod N).

  Every theorem in this file is kernel-checked with zero `sorry`, zero `admit`,
  zero custom axioms, and zero `native_decide`.
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Prime

set_option exponentiation.threshold 1024

namespace Secp521r1.SafeGCD

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Prime

/-! ### Part 1: 9x62-bit Modulus Constants and Batch Count -/

def B62 : Nat := 2 ^ 62
def M62 : Nat := 2 ^ 62 - 1

/-- Multiplicative inverse of `P = 2^521 - 1` modulo `2^62`. -/
def P_INV62 : Nat := 2 ^ 62 - 1

/-- Multiplicative inverse of the P-521 group order `N` modulo `2^62`. -/
def N_INV62 : Nat := 0x22d0a33286566a39

/-- Number of 62-divstep batches for 521-bit constant-time inversion:
    25 * 62 = 1550 >= 1505 = floor((49 * 521 + 57) / 17). -/
def MODINV64_BATCHES : Nat := 25

theorem p_inv62_exact : (P * P_INV62) % 2 ^ 62 = 1 := by
  unfold P P_INV62; omega

theorem n_inv62_exact : (N * N_INV62) % 2 ^ 62 = 1 := by
  unfold N N_INV62; omega

theorem modinv64_batches_sufficient :
    MODINV64_BATCHES * 62 ≥ (49 * 521 + 57) / 17 := by
  unfold MODINV64_BATCHES; omega

/-- Verify the exact 9x62-bit limb encoding of `P = 2^521 - 1` in `src/modinv64_impl.h`. -/
theorem limbs62_P_exact :
    0x3fffffffffffffff
    + 0x3fffffffffffffff * 2 ^ 62
    + 0x3fffffffffffffff * 2 ^ 124
    + 0x3fffffffffffffff * 2 ^ 186
    + 0x3fffffffffffffff * 2 ^ 248
    + 0x3fffffffffffffff * 2 ^ 310
    + 0x3fffffffffffffff * 2 ^ 372
    + 0x3fffffffffffffff * 2 ^ 434
    + 0x0000000001ffffff * 2 ^ 496 = P := by
  unfold P; omega

/-- Verify the exact 9x62-bit limb encoding of `N` in `src/modinv64_impl.h`. -/
theorem limbs62_N_exact :
    0x3b6fb71e91386409
    + 0x2ed726e226711eba * 2 ^ 62
    + 0x3cc0148f709a5d03 * 2 ^ 124
    + 0x21a1e0efcbe59adf * 2 ^ 186
    + 0x3ffffffffffffa51 * 2 ^ 248
    + 0x3fffffffffffffff * 2 ^ 310
    + 0x3fffffffffffffff * 2 ^ 372
    + 0x3fffffffffffffff * 2 ^ 434
    + 0x0000000001ffffff * 2 ^ 496 = N := by
  unfold N; omega

/-! ### Part 2: Single-Step `divstep` and Batched Transition Matrix (`divstepsN`) -/

/-- Single Bernstein-Yang / `libsecp256k1` `zeta = -delta` divstep on `(zeta, f, g)`. -/
def divstep (zeta f g : Int) : Int × Int × Int :=
  if zeta < 0 ∧ g % 2 ≠ 0 then
    (-zeta - 2, g, (g - f) / 2)
  else if g % 2 ≠ 0 then
    (zeta - 1, f, (g + f) / 2)
  else
    (zeta - 1, f, g / 2)

/-- Combined `(zeta, f, g)` and 2x2 integer transition matrix `(u, v; q, r)`. -/
structure DivstepState where
  zeta : Int
  f : Int
  g : Int
  u : Int
  v : Int
  q : Int
  r : Int
  deriving Repr, DecidableEq

/-- Single divstep advancing both `(zeta, f, g)` and the scaled 2x2 matrix `(u, v; q, r)`. -/
def divstepMat (s : DivstepState) : DivstepState :=
  if s.zeta < 0 ∧ s.g % 2 ≠ 0 then
    { zeta := -s.zeta - 2
      f := s.g
      g := (s.g - s.f) / 2
      u := 2 * s.q
      v := 2 * s.r
      q := s.q - s.u
      r := s.r - s.v }
  else if s.g % 2 ≠ 0 then
    { zeta := s.zeta - 1
      f := s.f
      g := (s.g + s.f) / 2
      u := 2 * s.u
      v := 2 * s.v
      q := s.q + s.u
      r := s.r + s.v }
  else
    { zeta := s.zeta - 1
      f := s.f
      g := s.g / 2
      u := 2 * s.u
      v := 2 * s.v
      q := s.q
      r := s.r }

/-- Iterate `divstepMat` `k` times. -/
def divstepMatIter : Nat → DivstepState → DivstepState
  | 0, s => s
  | k + 1, s => divstepMatIter k (divstepMat s)

/-- Run `k` divsteps starting from `(zeta, f0, g0)` with identity matrix `I`. -/
def divstepsN (k : Nat) (zeta f0 g0 : Int) : DivstepState :=
  divstepMatIter k { zeta := zeta, f := f0, g := g0, u := 1, v := 0, q := 0, r := 1 }

/-- `divstepMat` agrees with `divstep` on `(zeta, f, g)`. -/
theorem divstepMat_proj (s : DivstepState) :
    ((divstepMat s).zeta, (divstepMat s).f, (divstepMat s).g) = divstep s.zeta s.f s.g := by
  unfold divstepMat divstep
  split
  · rfl
  · split <;> rfl

/-- Helper: `natAbs` bounds for linear combinations. -/
private theorem natAbs_add_le (a b : Int) : (a + b).natAbs ≤ a.natAbs + b.natAbs := by
  omega

private theorem natAbs_sub_le (a b : Int) : (a - b).natAbs ≤ a.natAbs + b.natAbs := by
  omega

private theorem natAbs_two_mul (a : Int) : (2 * a).natAbs = 2 * a.natAbs := by
  omega

/-- Single-step algebraic invariant for `divstepMat` (parameterized by opaque `p = 2^n`). -/
private theorem divstepMat_step_inv (f0 g0 : Int) (n : Nat) (s : DivstepState)
    (hf : (2 : Int) ^ n * s.f = s.u * f0 + s.v * g0)
    (hg : (2 : Int) ^ n * s.g = s.q * f0 + s.r * g0)
    (hodd : s.f % 2 ≠ 0)
    (huv : s.u.natAbs + s.v.natAbs ≤ 2 ^ n)
    (hqr : s.q.natAbs + s.r.natAbs ≤ 2 ^ n)
    (hdet : s.u * s.r - s.v * s.q = (2 : Int) ^ n ∨ s.u * s.r - s.v * s.q = -((2 : Int) ^ n)) :
    let t := divstepMat s
    (2 : Int) ^ (n + 1) * t.f = t.u * f0 + t.v * g0 ∧
    (2 : Int) ^ (n + 1) * t.g = t.q * f0 + t.r * g0 ∧
    t.f % 2 ≠ 0 ∧
    t.u.natAbs + t.v.natAbs ≤ 2 ^ (n + 1) ∧
    t.q.natAbs + t.r.natAbs ≤ 2 ^ (n + 1) ∧
    (t.u * t.r - t.v * t.q = (2 : Int) ^ (n + 1) ∨
     t.u * t.r - t.v * t.q = -((2 : Int) ^ (n + 1))) := by
  have hpow_int : (2 : Int) ^ (n + 1) = 2 * (2 : Int) ^ n := by
    rw [Int.pow_succ, Int.mul_comm]
  have hpow_nat : (2 : Nat) ^ (n + 1) = 2 * 2 ^ n := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow_int, hpow_nat]
  generalize (2 : Int) ^ n = p at hf hg hdet ⊢
  generalize (2 : Nat) ^ n = pn at huv hqr ⊢
  dsimp only [divstepMat]
  split
  · rename_i hA
    have hgf_half : 2 * ((s.g - s.f) / 2) = s.g - s.f := by omega
    refine ⟨?_, ?_, hA.2, ?_, ?_, ?_⟩
    · dsimp only
      calc (2 * p) * s.g = 2 * (p * s.g) := by grind
        _ = 2 * (s.q * f0 + s.r * g0) := by rw [hg]
        _ = 2 * s.q * f0 + 2 * s.r * g0 := by grind
    · dsimp only
      calc (2 * p) * ((s.g - s.f) / 2) = p * (2 * ((s.g - s.f) / 2)) := by grind
        _ = p * (s.g - s.f) := by rw [hgf_half]
        _ = p * s.g - p * s.f := by grind
        _ = (s.q * f0 + s.r * g0) - (s.u * f0 + s.v * g0) := by rw [hg, hf]
        _ = (s.q - s.u) * f0 + (s.r - s.v) * g0 := by grind
    · dsimp only
      rw [natAbs_two_mul, natAbs_two_mul]; omega
    · dsimp only
      have h1 := natAbs_sub_le s.q s.u
      have h2 := natAbs_sub_le s.r s.v
      omega
    · dsimp only
      have hdet_eq : (2 * s.q) * (s.r - s.v) - (2 * s.r) * (s.q - s.u) =
          2 * (s.u * s.r - s.v * s.q) := by grind
      rw [hdet_eq]
      rcases hdet with hpos | hneg
      · left; rw [hpos]
      · right; rw [hneg]; omega
  · split
    · rename_i _ hB
      have hgf_half : 2 * ((s.g + s.f) / 2) = s.g + s.f := by omega
      refine ⟨?_, ?_, hodd, ?_, ?_, ?_⟩
      · dsimp only
        calc (2 * p) * s.f = 2 * (p * s.f) := by grind
          _ = 2 * (s.u * f0 + s.v * g0) := by rw [hf]
          _ = 2 * s.u * f0 + 2 * s.v * g0 := by grind
      · dsimp only
        calc (2 * p) * ((s.g + s.f) / 2) = p * (2 * ((s.g + s.f) / 2)) := by grind
          _ = p * (s.g + s.f) := by rw [hgf_half]
          _ = p * s.g + p * s.f := by grind
          _ = (s.q * f0 + s.r * g0) + (s.u * f0 + s.v * g0) := by rw [hg, hf]
          _ = (s.q + s.u) * f0 + (s.r + s.v) * g0 := by grind
      · dsimp only
        rw [natAbs_two_mul, natAbs_two_mul]; omega
      · dsimp only
        have h1 := natAbs_add_le s.q s.u
        have h2 := natAbs_add_le s.r s.v
        omega
      · dsimp only
        have hdet_eq : (2 * s.u) * (s.r + s.v) - (2 * s.v) * (s.q + s.u) =
            2 * (s.u * s.r - s.v * s.q) := by grind
        rw [hdet_eq]
        rcases hdet with hpos | hneg
        · left; rw [hpos]
        · right; rw [hneg]; omega
    · rename_i _ hC
      have hg_half : 2 * (s.g / 2) = s.g := by omega
      refine ⟨?_, ?_, hodd, ?_, ?_, ?_⟩
      · dsimp only
        calc (2 * p) * s.f = 2 * (p * s.f) := by grind
          _ = 2 * (s.u * f0 + s.v * g0) := by rw [hf]
          _ = 2 * s.u * f0 + 2 * s.v * g0 := by grind
      · dsimp only
        calc (2 * p) * (s.g / 2) = p * (2 * (s.g / 2)) := by grind
          _ = p * s.g := by rw [hg_half]
          _ = s.q * f0 + s.r * g0 := hg
      · dsimp only
        rw [natAbs_two_mul, natAbs_two_mul]; omega
      · dsimp only
        omega
      · dsimp only
        have hdet_eq : (2 * s.u) * s.r - (2 * s.v) * s.q =
            2 * (s.u * s.r - s.v * s.q) := by grind
        rw [hdet_eq]
        rcases hdet with hpos | hneg
        · left; rw [hpos]
        · right; rw [hneg]; omega

/-- Inductive invariant for `divstepMatIter` across any `k` steps. -/
private theorem divstepMatIter_inv (f0 g0 : Int) :
    ∀ (k n : Nat) (s : DivstepState),
      (2 : Int) ^ n * s.f = s.u * f0 + s.v * g0 →
      (2 : Int) ^ n * s.g = s.q * f0 + s.r * g0 →
      s.f % 2 ≠ 0 →
      s.u.natAbs + s.v.natAbs ≤ 2 ^ n →
      s.q.natAbs + s.r.natAbs ≤ 2 ^ n →
      (s.u * s.r - s.v * s.q = (2 : Int) ^ n ∨ s.u * s.r - s.v * s.q = -((2 : Int) ^ n)) →
      let t := divstepMatIter k s
      (2 : Int) ^ (n + k) * t.f = t.u * f0 + t.v * g0 ∧
      (2 : Int) ^ (n + k) * t.g = t.q * f0 + t.r * g0 ∧
      t.f % 2 ≠ 0 ∧
      t.u.natAbs + t.v.natAbs ≤ 2 ^ (n + k) ∧
      t.q.natAbs + t.r.natAbs ≤ 2 ^ (n + k) ∧
      (t.u * t.r - t.v * t.q = (2 : Int) ^ (n + k) ∨
       t.u * t.r - t.v * t.q = -((2 : Int) ^ (n + k))) := by
  intro k
  induction k with
  | zero =>
    intro n s hf hg hodd huv hqr hdet
    simpa [divstepMatIter] using ⟨hf, hg, hodd, huv, hqr, hdet⟩
  | succ k ih =>
    intro n s hf hg hodd huv hqr hdet
    have hstep := divstepMat_step_inv f0 g0 n s hf hg hodd huv hqr hdet
    rcases hstep with ⟨hf1, hg1, hodd1, huv1, hqr1, hdet1⟩
    have hrec := ih (n + 1) (divstepMat s) hf1 hg1 hodd1 huv1 hqr1 hdet1
    have hidx : n + (k + 1) = n + 1 + k := by omega
    rw [hidx]
    exact hrec

/-- Universal specification of `k` Bernstein-Yang divsteps: exact transition invariant,
    oddness of `f_k`, L1 matrix norm bounds `|u| + |v| ≤ 2^k` and `|q| + |r| ≤ 2^k`,
    and unimodular determinant `u*r - v*q = ±2^k`. -/
theorem divsteps_step_spec (k : Nat) (zeta f0 g0 : Int) (hodd : f0 % 2 ≠ 0) :
    let s := divstepsN k zeta f0 g0
    (2 : Int) ^ k * s.f = s.u * f0 + s.v * g0 ∧
    (2 : Int) ^ k * s.g = s.q * f0 + s.r * g0 ∧
    s.f % 2 ≠ 0 ∧
    s.u.natAbs + s.v.natAbs ≤ 2 ^ k ∧
    s.q.natAbs + s.r.natAbs ≤ 2 ^ k ∧
    (s.u * s.r - s.v * s.q = (2 : Int) ^ k ∨ s.u * s.r - s.v * s.q = -((2 : Int) ^ k)) := by
  have h := divstepMatIter_inv f0 g0 k 0
    { zeta := zeta, f := f0, g := g0, u := 1, v := 0, q := 0, r := 1 }
    (by simp) (by simp) hodd (by simp) (by simp) (by left; simp)
  simpa [divstepsN] using h

/-- Specialization to 62 divsteps (`modinv64` batch): exact `2^62` divisibility,
    `|u| + |v| ≤ 2^62`, `|q| + |r| ≤ 2^62`, and `u*r - v*q = ±2^62`. -/
theorem divsteps62_divisible (zeta f0 g0 : Int) (hodd : f0 % 2 ≠ 0) :
    let s := divstepsN 62 zeta f0 g0
    ((2 : Int) ^ 62) ∣ (s.u * f0 + s.v * g0) ∧
    ((2 : Int) ^ 62) ∣ (s.q * f0 + s.r * g0) ∧
    s.u.natAbs + s.v.natAbs ≤ 2 ^ 62 ∧
    s.q.natAbs + s.r.natAbs ≤ 2 ^ 62 ∧
    (s.u * s.r - s.v * s.q = (2 : Int) ^ 62 ∨ s.u * s.r - s.v * s.q = -((2 : Int) ^ 62)) := by
  have h := divsteps_step_spec 62 zeta f0 g0 hodd
  dsimp only at h ⊢
  rcases h with ⟨hf, hg, _, huv, hqr, hdet⟩
  exact ⟨⟨(divstepsN 62 zeta f0 g0).f, hf.symm⟩,
         ⟨(divstepsN 62 zeta f0 g0).g, hg.symm⟩,
         huv, hqr, hdet⟩

/-- Helper: dividing two even integers congruent mod `2^(k+1)` preserves congruence mod `2^k`. -/
private theorem div2_congr_pow2 (a b : Int) (k : Nat)
    (ha : a % 2 = 0) (hb : b % 2 = 0) (h : a % (2 : Int) ^ (k + 1) = b % (2 : Int) ^ (k + 1)) :
    (a / 2) % (2 : Int) ^ k = (b / 2) % (2 : Int) ^ k := by
  have hdvd : ((2 : Int) ^ (k + 1)) ∣ (a - b) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
  rcases hdvd with ⟨m, hm⟩
  have hpow : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ, Int.mul_comm]
  have hhalf : a / 2 - b / 2 = (2 : Int) ^ k * m := by
    have ha2 : 2 * (a / 2) = a := by omega
    have hb2 : 2 * (b / 2) = b := by omega
    have h2 : 2 * (a / 2 - b / 2) = 2 * ((2 : Int) ^ k * m) := by
      calc 2 * (a / 2 - b / 2) = a - b := by omega
        _ = (2 : Int) ^ (k + 1) * m := hm
        _ = 2 * ((2 : Int) ^ k * m) := by rw [hpow, Int.mul_assoc]
    omega
  have hdiff : a / 2 = b / 2 + (2 : Int) ^ k * m := by omega
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem mod_pow2_of_succ (a b : Int) (k : Nat)
    (h : a % (2 : Int) ^ (k + 1) = b % (2 : Int) ^ (k + 1)) :
    a % (2 : Int) ^ k = b % (2 : Int) ^ k := by
  have hdvd : ((2 : Int) ^ (k + 1)) ∣ (a - b) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
  rcases hdvd with ⟨m, hm⟩
  have hpow : (2 : Int) ^ (k + 1) = (2 : Int) ^ k * 2 := by rw [Int.pow_succ]
  have hdiff : a = b + (2 : Int) ^ k * (2 * m) := by rw [hpow] at hm; grind
  rw [hdiff, Int.add_mul_emod_self_left]

private theorem mod2_of_mod_pow2_succ (a b : Int) (k : Nat)
    (h : a % (2 : Int) ^ (k + 1) = b % (2 : Int) ^ (k + 1)) :
    a % 2 = b % 2 := by
  have hdvd : ((2 : Int) ^ (k + 1)) ∣ (a - b) := Int.dvd_of_emod_eq_zero (by
    rw [Int.sub_emod, h, Int.sub_self, Int.zero_emod])
  rcases hdvd with ⟨m, hm⟩
  have hpow : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ, Int.mul_comm]
  have hdiff : a = b + 2 * ((2 : Int) ^ k * m) := by rw [hpow] at hm; grind
  rw [hdiff, Int.add_mul_emod_self_left]

/-- Theorem: `k` divsteps depend ONLY on `f mod 2^k` and `g mod 2^k`.
    Justifies `secp521r1_modinv64_divsteps_62` reading only the bottom 62-bit limbs `f->v[0], g->v[0]`. -/
theorem divstepMatIter_low_bits_only :
    ∀ (k : Nat) (s1 s2 : DivstepState),
      s1.zeta = s2.zeta →
      s1.u = s2.u → s1.v = s2.v → s1.q = s2.q → s1.r = s2.r →
      s1.f % 2 ≠ 0 →
      s1.f % (2 : Int) ^ k = s2.f % (2 : Int) ^ k →
      s1.g % (2 : Int) ^ k = s2.g % (2 : Int) ^ k →
      let t1 := divstepMatIter k s1
      let t2 := divstepMatIter k s2
      t1.zeta = t2.zeta ∧ t1.u = t2.u ∧ t1.v = t2.v ∧ t1.q = t2.q ∧ t1.r = t2.r := by
  intro k
  induction k with
  | zero =>
    intro s1 s2 hz hu hv hq hr _ _ _
    exact ⟨hz, hu, hv, hq, hr⟩
  | succ k ih =>
    intro s1 s2 hz hu hv hq hr hodd hf hg
    have hf2 : s1.f % 2 = s2.f % 2 := mod2_of_mod_pow2_succ s1.f s2.f k hf
    have hg2 : s1.g % 2 = s2.g % 2 := mod2_of_mod_pow2_succ s1.g s2.g k hg
    apply ih (divstepMat s1) (divstepMat s2)
    · unfold divstepMat; rw [hz, hg2]; split
      · rfl
      · split <;> rfl
    · unfold divstepMat; rw [hz, hg2, hu, hq]; split
      · rfl
      · split <;> rfl
    · unfold divstepMat; rw [hz, hg2, hv, hr]; split
      · rfl
      · split <;> rfl
    · unfold divstepMat; rw [hz, hg2, hu, hq]; split
      · rfl
      · split <;> rfl
    · unfold divstepMat; rw [hz, hg2, hv, hr]; split
      · rfl
      · split <;> rfl
    · unfold divstepMat; split
      · rename_i hA; exact hA.2
      · split <;> exact hodd
    · unfold divstepMat
      rw [hz, hg2]
      split
      · exact mod_pow2_of_succ s1.g s2.g k hg
      · split <;> exact mod_pow2_of_succ s1.f s2.f k hf
    · unfold divstepMat
      rw [hz, hg2]
      split
      · rename_i hA
        have hsub : (s1.g - s1.f) % (2 : Int) ^ (k + 1) = (s2.g - s2.f) % (2 : Int) ^ (k + 1) := by
          rw [Int.sub_emod, hg, hf, ← Int.sub_emod]
        exact div2_congr_pow2 (s1.g - s1.f) (s2.g - s2.f) k (by omega) (by omega) hsub
      · split
        · rename_i _ hB
          have hadd : (s1.g + s1.f) % (2 : Int) ^ (k + 1) = (s2.g + s2.f) % (2 : Int) ^ (k + 1) := by
            rw [Int.add_emod, hg, hf, ← Int.add_emod]
          exact div2_congr_pow2 (s1.g + s1.f) (s2.g + s2.f) k (by omega) (by omega) hadd
        · rename_i _ hC
          exact div2_congr_pow2 s1.g s2.g k (by omega) (by omega) hg

theorem divsteps62_low_bits_only (zeta f0 g0 f1 g1 : Int) (hodd : f0 % 2 ≠ 0)
    (hf : f0 % (2 : Int) ^ 62 = f1 % (2 : Int) ^ 62)
    (hg : g0 % (2 : Int) ^ 62 = g1 % (2 : Int) ^ 62) :
    let s0 := divstepsN 62 zeta f0 g0
    let s1 := divstepsN 62 zeta f1 g1
    s0.zeta = s1.zeta ∧ s0.u = s1.u ∧ s0.v = s1.v ∧ s0.q = s1.q ∧ s0.r = s1.r :=
  divstepMatIter_low_bits_only 62
    { zeta := zeta, f := f0, g := g0, u := 1, v := 0, q := 0, r := 1 }
    { zeta := zeta, f := f1, g := g1, u := 1, v := 0, q := 0, r := 1 }
    rfl rfl rfl rfl rfl hodd hf hg

/-! ### Part 3: Balanced `updateDE62` — Exact Modular Soundness and `(-2M, M)` Bounds -/

/-- Exact integer model of `secp521r1_modinv64_update_de_62` multiplier `md`. -/
def updateMultiplier (M_inv62 d e c1 c2 : Int) : Int :=
  let m0 : Int := (if d < 0 then c1 else 0) + (if e < 0 then c2 else 0)
  let t : Int := (M_inv62 * (c1 * d + c2 * e) + m0) % ((2 : Int) ^ 62)
  m0 - t

/-- Exact integer model of `secp521r1_modinv64_update_de_62`. -/
def updateDE62 (M M_inv62 d e u v q r : Int) : Int × Int :=
  let md := updateMultiplier M_inv62 d e u v
  let me := updateMultiplier M_inv62 d e q r
  ((u * d + v * e + M * md) / ((2 : Int) ^ 62),
   (q * d + r * e + M * me) / ((2 : Int) ^ 62))

/-- Exact integer model of `secp521r1_modinv64_update_fg_62`. -/
def updateFG62 (f g u v q r : Int) : Int × Int :=
  ((u * f + v * g) / ((2 : Int) ^ 62),
   (q * f + r * g) / ((2 : Int) ^ 62))

/-- Helper: `c1 * d + c2 * e + M * updateMultiplier M_inv62 d e c1 c2` is ALWAYS divisible by `2^62`. -/
theorem updateMultiplier_dvd (M M_inv62 d e c1 c2 : Int)
    (hinv : (M * M_inv62) % ((2 : Int) ^ 62) = 1) :
    ((2 : Int) ^ 62) ∣ (c1 * d + c2 * e + M * updateMultiplier M_inv62 d e c1 c2) := by
  apply Int.dvd_of_emod_eq_zero
  unfold updateMultiplier
  dsimp only
  generalize c1 * d + c2 * e = S
  generalize (if d < 0 then c1 else 0) + (if e < 0 then c2 else 0) = m0
  have h1 : (S + M * (m0 - (M_inv62 * S + m0) % (2 : Int) ^ 62)) % (2 : Int) ^ 62 =
      (S + M * (m0 - (M_inv62 * S + m0))) % (2 : Int) ^ 62 := by
    rw [Int.add_emod, Int.mul_emod M, Int.sub_emod m0, Int.emod_emod, ← Int.sub_emod,
        ← Int.mul_emod, ← Int.add_emod]
  rw [h1]
  have h2 : S + M * (m0 - (M_inv62 * S + m0)) = S * (1 - M * M_inv62) := by grind
  rw [h2, Int.mul_emod, Int.sub_emod, hinv]
  have h1B : (1 : Int) % (2 : Int) ^ 62 = 1 := by decide
  rw [h1B, Int.sub_self, Int.zero_emod, Int.mul_zero, Int.zero_emod]

/-- Helper: cancel multiplication by `2` modulo any odd `M`. -/
private theorem cancel_two_mod_odd (M x y : Int) (hodd : M % 2 = 1)
    (h : (2 * x) % M = (2 * y) % M) : x % M = y % M := by
  let inv2 : Int := (M + 1) / 2
  have h2inv : 2 * inv2 = M + 1 := by dsimp only [inv2]; omega
  have hmul : (inv2 * (2 * x)) % M = (inv2 * (2 * y)) % M := by
    rw [Int.mul_emod, h, ← Int.mul_emod]
  have hl : inv2 * (2 * x) = x + M * x := by
    have : inv2 * (2 * x) = (2 * inv2) * x := by grind
    rw [this, h2inv]; grind
  have hr : inv2 * (2 * y) = y + M * y := by
    have : inv2 * (2 * y) = (2 * inv2) * y := by grind
    rw [this, h2inv]; grind
  rw [hl, hr, Int.add_mul_emod_self_left, Int.add_mul_emod_self_left] at hmul
  exact hmul

/-- Helper: cancel multiplication by `2^k` modulo any odd `M`. -/
private theorem cancel_pow2_mod_odd (M : Int) (hodd : M % 2 = 1) :
    ∀ (k : Nat) (x y : Int), ((2 : Int) ^ k * x) % M = ((2 : Int) ^ k * y) % M → x % M = y % M := by
  intro k
  induction k with
  | zero => intro x y h; simpa using h
  | succ k ih =>
    intro x y h
    have hpow : (2 : Int) ^ (k + 1) = 2 * (2 : Int) ^ k := by rw [Int.pow_succ, Int.mul_comm]
    rw [hpow, Int.mul_assoc, Int.mul_assoc] at h
    exact ih x y (cancel_two_mod_odd M _ _ hodd h)

/-- Single-component soundness of `updateDE62`. -/
private theorem updateDE62_component_sound (M M_inv62 d e f g a c1 c2 : Int)
    (hodd : M % 2 = 1) (hinv : (M * M_inv62) % ((2 : Int) ^ 62) = 1)
    (hda : (d * a) % M = f % M) (hea : (e * a) % M = g % M)
    (hdvd_fg : ((2 : Int) ^ 62) ∣ (c1 * f + c2 * g)) :
    let md := updateMultiplier M_inv62 d e c1 c2
    let d' := (c1 * d + c2 * e + M * md) / ((2 : Int) ^ 62)
    let f' := (c1 * f + c2 * g) / ((2 : Int) ^ 62)
    (d' * a) % M = f' % M := by
  dsimp only
  let md := updateMultiplier M_inv62 d e c1 c2
  let d' := (c1 * d + c2 * e + M * md) / ((2 : Int) ^ 62)
  let f' := (c1 * f + c2 * g) / ((2 : Int) ^ 62)
  have hdvd_de : ((2 : Int) ^ 62) ∣ (c1 * d + c2 * e + M * md) :=
    updateMultiplier_dvd M M_inv62 d e c1 c2 hinv
  have hde_mul : (2 : Int) ^ 62 * d' = c1 * d + c2 * e + M * md := Int.mul_ediv_cancel' hdvd_de
  have hfg_mul : (2 : Int) ^ 62 * f' = c1 * f + c2 * g := Int.mul_ediv_cancel' hdvd_fg
  change (d' * a) % M = f' % M
  apply cancel_pow2_mod_odd M hodd 62 (d' * a) f'
  have hl : (2 : Int) ^ 62 * (d' * a) = (c1 * (d * a) + c2 * (e * a)) + M * (md * a) := by
    calc (2 : Int) ^ 62 * (d' * a) = ((2 : Int) ^ 62 * d') * a := by grind
      _ = (c1 * d + c2 * e + M * md) * a := by rw [hde_mul]
      _ = (c1 * (d * a) + c2 * (e * a)) + M * (md * a) := by grind
  rw [hl, hfg_mul, Int.add_mul_emod_self_left]
  rw [Int.add_emod, Int.mul_emod c1, Int.mul_emod c2, hda, hea,
      ← Int.mul_emod c1, ← Int.mul_emod c2, ← Int.add_emod]

/-- Theorem: `updateDE62` preserves the modular Bezout invariant `d * a ≡ f (mod M)` and
    `e * a ≡ g (mod M)` for every odd `M > 0`. -/
theorem updateDE62_sound (M M_inv62 d e f g a u v q r : Int)
    (_hM : 0 < M) (hodd : M % 2 = 1) (hinv : (M * M_inv62) % ((2 : Int) ^ 62) = 1)
    (hda : (d * a) % M = f % M) (hea : (e * a) % M = g % M)
    (hdvd_f : ((2 : Int) ^ 62) ∣ (u * f + v * g))
    (hdvd_g : ((2 : Int) ^ 62) ∣ (q * f + r * g)) :
    ((updateDE62 M M_inv62 d e u v q r).1 * a) % M = (updateFG62 f g u v q r).1 % M ∧
    ((updateDE62 M M_inv62 d e u v q r).2 * a) % M = (updateFG62 f g u v q r).2 % M := by
  exact ⟨updateDE62_component_sound M M_inv62 d e f g a u v hodd hinv hda hea hdvd_f,
         updateDE62_component_sound M M_inv62 d e f g a q r hodd hinv hda hea hdvd_g⟩

/-- Helper: `-|c|*M ≤ c*x ≤ |c|*M` (and strict when `c ≠ 0`) whenever `-M < x < M`. -/
private theorem mul_bound_strict (c x M : Int) (hx_lo : -M < x) (hx_hi : x < M) :
    -((c.natAbs : Int) * M) ≤ c * x ∧ c * x ≤ (c.natAbs : Int) * M ∧
    (c ≠ 0 → -((c.natAbs : Int) * M) < c * x ∧ c * x < (c.natAbs : Int) * M) := by
  by_cases hc0 : c = 0
  · subst hc0; simp
  · by_cases hpos : 0 < c
    · have habs : (c.natAbs : Int) = c := by omega
      rw [habs]
      have h1 : c * (-M) < c * x := Int.mul_lt_mul_of_pos_left hx_lo hpos
      have h2 : c * x < c * M := Int.mul_lt_mul_of_pos_left hx_hi hpos
      have h1' : -(c * M) < c * x := by
        have : c * (-M) = -(c * M) := by grind
        omega
      exact ⟨by omega, by omega, fun _ => ⟨h1', h2⟩⟩
    · have hneg : 0 < -c := by omega
      have habs : (c.natAbs : Int) = -c := by omega
      rw [habs]
      have h1 : (-c) * (-M) < (-c) * x := Int.mul_lt_mul_of_pos_left hx_lo hneg
      have h2 : (-c) * x < (-c) * M := Int.mul_lt_mul_of_pos_left hx_hi hneg
      have heq1 : (-c) * (-M) = c * M := by grind
      have heq2 : (-c) * x = -(c * x) := by grind
      have heq3 : (-c) * M = -(c * M) := by grind
      exact ⟨by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩

/-- Single-component bound preservation for `updateDE62`: `-2*M < d' < M`. -/
private theorem updateDE62_component_bounds (M M_inv62 d e c1 c2 : Int)
    (hM : 0 < M) (hinv : (M * M_inv62) % ((2 : Int) ^ 62) = 1)
    (hd_lo : -2 * M < d) (hd_hi : d < M)
    (he_lo : -2 * M < e) (he_hi : e < M)
    (hc : c1.natAbs + c2.natAbs ≤ 2 ^ 62) :
    -2 * M < (c1 * d + c2 * e + M * updateMultiplier M_inv62 d e c1 c2) / ((2 : Int) ^ 62) ∧
    (c1 * d + c2 * e + M * updateMultiplier M_inv62 d e c1 c2) / ((2 : Int) ^ 62) < M := by
  let B : Int := (2 : Int) ^ 62
  have hBpos : (0 : Int) < B := by decide
  let md := updateMultiplier M_inv62 d e c1 c2
  let d' := (c1 * d + c2 * e + M * md) / B
  have hdvd : B ∣ (c1 * d + c2 * e + M * md) := updateMultiplier_dvd M M_inv62 d e c1 c2 hinv
  have hmul : B * d' = c1 * d + c2 * e + M * md := Int.mul_ediv_cancel' hdvd
  let d_adj : Int := if d < 0 then d + M else d
  let e_adj : Int := if e < 0 then e + M else e
  have hda_lo : -M < d_adj := by dsimp only [d_adj]; split <;> omega
  have hda_hi : d_adj < M := by dsimp only [d_adj]; split <;> omega
  have hea_lo : -M < e_adj := by dsimp only [e_adj]; split <;> omega
  have hea_hi : e_adj < M := by dsimp only [e_adj]; split <;> omega
  let m0 : Int := (if d < 0 then c1 else 0) + (if e < 0 then c2 else 0)
  let t : Int := (M_inv62 * (c1 * d + c2 * e) + m0) % B
  have ht_lo : 0 ≤ t := Int.emod_nonneg _ (by omega)
  have ht_hi : t < B := Int.emod_lt_of_pos _ hBpos
  have hS_eq : c1 * d + c2 * e + M * md = c1 * d_adj + c2 * e_adj - M * t := by
    dsimp only [md, updateMultiplier, d_adj, e_adj, m0, t, B]
    split <;> split <;> grind
  have hb1 := mul_bound_strict c1 d_adj M hda_lo hda_hi
  have hb2 := mul_bound_strict c2 e_adj M hea_lo hea_hi
  have hsum_le : ((c1.natAbs : Int) + (c2.natAbs : Int)) * M ≤ B * M := by
    have hci : (c1.natAbs : Int) + (c2.natAbs : Int) ≤ B := by
      change (c1.natAbs : Int) + (c2.natAbs : Int) ≤ ((2 ^ 62 : Nat) : Int)
      omega
    exact Int.mul_le_mul_of_nonneg_right hci (by omega)
  have hS_strict : -(B * M) < c1 * d_adj + c2 * e_adj ∧ c1 * d_adj + c2 * e_adj < B * M := by
    by_cases h1 : c1 = 0
    · by_cases h2 : c2 = 0
      · subst h1 h2
        have hBM : 0 < B * M := Int.mul_pos hBpos hM
        simp; omega
      · have h2s := hb2.2.2 h2
        subst h1; simp at hsum_le ⊢; omega
    · have h1s := hb1.2.2 h1
      have hdist : ((c1.natAbs : Int) + (c2.natAbs : Int)) * M =
          (c1.natAbs : Int) * M + (c2.natAbs : Int) * M := by grind
      omega
  have hMt_lo : 0 ≤ M * t := Int.mul_nonneg (by omega) ht_lo
  have hMt_hi : M * t ≤ M * (B - 1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have hMB_eq : M * (B - 1) = B * M - M := by grind
  have hnum_lo : -(2 * B * M) < B * d' := by
    rw [hmul, hS_eq]
    have : -(B * M) - (B * M - M) = -(2 * B * M) + M := by grind
    omega
  have hnum_hi : B * d' < B * M := by
    rw [hmul, hS_eq]; omega
  change -2 * M < d' ∧ d' < M
  constructor
  · by_cases hlt : -2 * M < d'
    · exact hlt
    · exfalso
      have h1 : B * d' ≤ B * (-2 * M) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : B * (-2 * M) = -(2 * B * M) := by grind
      omega
  · by_cases hlt : d' < M
    · exact hlt
    · exfalso
      have h1 : B * M ≤ B * d' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

/-- Theorem: `updateDE62` strictly preserves `-2*M < d < M` and `-2*M < e < M`
    whenever `|u| + |v| ≤ 2^62` and `|q| + |r| ≤ 2^62`. -/
theorem updateDE62_bounds (M M_inv62 d e u v q r : Int)
    (hM : 0 < M) (hinv : (M * M_inv62) % ((2 : Int) ^ 62) = 1)
    (hd_lo : -2 * M < d) (hd_hi : d < M)
    (he_lo : -2 * M < e) (he_hi : e < M)
    (huv : u.natAbs + v.natAbs ≤ 2 ^ 62)
    (hqr : q.natAbs + r.natAbs ≤ 2 ^ 62) :
    -2 * M < (updateDE62 M M_inv62 d e u v q r).1 ∧
    (updateDE62 M M_inv62 d e u v q r).1 < M ∧
    -2 * M < (updateDE62 M M_inv62 d e u v q r).2 ∧
    (updateDE62 M M_inv62 d e u v q r).2 < M := by
  have hd := updateDE62_component_bounds M M_inv62 d e u v hM hinv hd_lo hd_hi he_lo he_hi huv
  have he := updateDE62_component_bounds M M_inv62 d e q r hM hinv hd_lo hd_hi he_lo he_hi hqr
  exact ⟨hd.1, hd.2, he.1, he.2⟩

/-! ### Part 4: Full Batched `modinv64` Loop and End-to-End Soundness -/

/-- State of the `modinv64` outer batch loop. -/
structure Modinv64State where
  zeta : Int
  f : Int
  g : Int
  d : Int
  e : Int
  deriving Repr, DecidableEq

/-- One 62-divstep batch of `modinv64`. -/
def modinv64Batch (M M_inv62 : Int) (st : Modinv64State) : Modinv64State :=
  let ds := divstepsN 62 st.zeta st.f st.g
  let (d', e') := updateDE62 M M_inv62 st.d st.e ds.u ds.v ds.q ds.r
  let (f', g') := updateFG62 st.f st.g ds.u ds.v ds.q ds.r
  { zeta := ds.zeta, f := f', g := g', d := d', e := e' }

/-- Iterate `modinv64Batch` `k` times. -/
def modinv64Loop (M M_inv62 : Int) : Nat → Modinv64State → Modinv64State
  | 0, st => st
  | k + 1, st => modinv64Loop M M_inv62 k (modinv64Batch M M_inv62 st)

/-- Initial state for computing `a⁻¹ mod M`. -/
def modinv64Init (M a : Int) : Modinv64State :=
  { zeta := -1, f := M, g := a, d := 0, e := 1 }

/-- Exact 3-pass branchless normalization matching `secp521r1_modinv64_normalize_62`. -/
def normalize62 (M d sign : Int) : Int :=
  let d1 := if d < 0 then d + M else d
  let d2 := if sign < 0 then -d1 else d1
  if d2 < 0 then d2 + M else d2

/-- Helper: Cramer's rule shows `gcd(f', g') = 1` whenever `gcd(f, g) = 1` and
    `2^62 * f' = u*f + v*g`, `2^62 * g' = q*f + r*g`, `u*r - v*q = ±2^62`. -/
private theorem coprime_preserved_batch (f g f' g' u v q r : Int)
    (hcop : Int.gcd f g = 1)
    (hf : (2 : Int) ^ 62 * f' = u * f + v * g)
    (hg : (2 : Int) ^ 62 * g' = q * f + r * g)
    (hdet : u * r - v * q = (2 : Int) ^ 62 ∨ u * r - v * q = -((2 : Int) ^ 62)) :
    Int.gcd f' g' = 1 := by
  let c : Nat := Int.gcd f' g'
  have hc_f' : (c : Int) ∣ f' := Int.gcd_dvd_left f' g'
  have hc_g' : (c : Int) ∣ g' := Int.gcd_dvd_right f' g'
  have hBpos : (2 : Int) ^ 62 ≠ 0 := by decide
  have hc_f : (c : Int) ∣ f := by
    have hcomb : (2 : Int) ^ 62 * (r * f' - v * g') = (u * r - v * q) * f := by
      calc (2 : Int) ^ 62 * (r * f' - v * g')
          = r * ((2 : Int) ^ 62 * f') - v * ((2 : Int) ^ 62 * g') := by grind
        _ = r * (u * f + v * g) - v * (q * f + r * g) := by rw [hf, hg]
        _ = (u * r - v * q) * f := by grind
    rcases hc_f' with ⟨kf, hkf⟩
    rcases hc_g' with ⟨kg, hkg⟩
    rcases hdet with hpos | hneg
    · have hfeq : f = (c : Int) * (r * kf - v * kg) := by
        rw [hpos] at hcomb
        have : r * f' - v * g' = f := Int.eq_of_mul_eq_mul_left hBpos hcomb
        rw [← this, hkf, hkg]; grind
      exact ⟨r * kf - v * kg, hfeq⟩
    · have hfeq : f = (c : Int) * (v * kg - r * kf) := by
        rw [hneg] at hcomb
        have h1 : (2 : Int) ^ 62 * (r * f' - v * g') = (2 : Int) ^ 62 * (-f) := by grind
        have : r * f' - v * g' = -f := Int.eq_of_mul_eq_mul_left hBpos h1
        have : f = -(r * f' - v * g') := by omega
        rw [this, hkf, hkg]; grind
      exact ⟨v * kg - r * kf, hfeq⟩
  have hc_g : (c : Int) ∣ g := by
    have hcomb : (2 : Int) ^ 62 * (u * g' - q * f') = (u * r - v * q) * g := by
      calc (2 : Int) ^ 62 * (u * g' - q * f')
          = u * ((2 : Int) ^ 62 * g') - q * ((2 : Int) ^ 62 * f') := by grind
        _ = u * (q * f + r * g) - q * (u * f + v * g) := by rw [hf, hg]
        _ = (u * r - v * q) * g := by grind
    rcases hc_f' with ⟨kf, hkf⟩
    rcases hc_g' with ⟨kg, hkg⟩
    rcases hdet with hpos | hneg
    · have hgeq : g = (c : Int) * (u * kg - q * kf) := by
        rw [hpos] at hcomb
        have : u * g' - q * f' = g := Int.eq_of_mul_eq_mul_left hBpos hcomb
        rw [← this, hkf, hkg]; grind
      exact ⟨u * kg - q * kf, hgeq⟩
    · have hgeq : g = (c : Int) * (q * kf - u * kg) := by
        rw [hneg] at hcomb
        have h1 : (2 : Int) ^ 62 * (u * g' - q * f') = (2 : Int) ^ 62 * (-g) := by grind
        have : u * g' - q * f' = -g := Int.eq_of_mul_eq_mul_left hBpos h1
        have : g = -(u * g' - q * f') := by omega
        rw [this, hkf, hkg]; grind
      exact ⟨q * kf - u * kg, hgeq⟩
  have hc_nat_f : c ∣ f.natAbs := Int.ofNat_dvd_left.mp hc_f
  have hc_nat_g : c ∣ g.natAbs := Int.ofNat_dvd_left.mp hc_g
  have hc_gcd : c ∣ Nat.gcd f.natAbs g.natAbs := Nat.dvd_gcd hc_nat_f hc_nat_g
  have h1 : c ∣ 1 := by
    have hcop' : Nat.gcd f.natAbs g.natAbs = 1 := hcop
    rw [hcop'] at hc_gcd
    exact hc_gcd
  exact Nat.eq_one_of_dvd_one h1

/-- Inductive loop invariant for `modinv64Loop`. -/
theorem modinv64Loop_inv (M M_inv62 a : Int)
    (hM : 0 < M) (hoddM : M % 2 = 1) (hinv : (M * M_inv62) % ((2 : Int) ^ 62) = 1) :
    ∀ (k : Nat) (st : Modinv64State),
      st.f % 2 ≠ 0 →
      Int.gcd st.f st.g = 1 →
      (st.d * a) % M = st.f % M →
      (st.e * a) % M = st.g % M →
      -2 * M < st.d ∧ st.d < M →
      -2 * M < st.e ∧ st.e < M →
      let out := modinv64Loop M M_inv62 k st
      out.f % 2 ≠ 0 ∧
      Int.gcd out.f out.g = 1 ∧
      (out.d * a) % M = out.f % M ∧
      (out.e * a) % M = out.g % M ∧
      -2 * M < out.d ∧ out.d < M ∧
      -2 * M < out.e ∧ out.e < M := by
  intro k
  induction k with
  | zero =>
    intro st hf hcop hda hea hd he
    exact ⟨hf, hcop, hda, hea, hd.1, hd.2, he.1, he.2⟩
  | succ k ih =>
    intro st hf hcop hda hea hd he
    have hds := divsteps_step_spec 62 st.zeta st.f st.g hf
    dsimp only at hds
    rcases hds with ⟨hf_eq, hg_eq, hf_odd, huv, hqr, hdet⟩
    let ds := divstepsN 62 st.zeta st.f st.g
    have hdvd_f : ((2 : Int) ^ 62) ∣ (ds.u * st.f + ds.v * st.g) := ⟨ds.f, hf_eq.symm⟩
    have hdvd_g : ((2 : Int) ^ 62) ∣ (ds.q * st.f + ds.r * st.g) := ⟨ds.g, hg_eq.symm⟩
    have hsound := updateDE62_sound M M_inv62 st.d st.e st.f st.g a ds.u ds.v ds.q ds.r
      hM hoddM hinv hda hea hdvd_f hdvd_g
    have hbnd := updateDE62_bounds M M_inv62 st.d st.e ds.u ds.v ds.q ds.r
      hM hinv hd.1 hd.2 he.1 he.2 huv hqr
    have hBne : (2 : Int) ^ 62 ≠ 0 := by decide
    have hf'_eq : (updateFG62 st.f st.g ds.u ds.v ds.q ds.r).1 = ds.f := by
      unfold updateFG62; dsimp only
      rw [← hf_eq, Int.mul_ediv_cancel_left _ hBne]
    have hg'_eq : (updateFG62 st.f st.g ds.u ds.v ds.q ds.r).2 = ds.g := by
      unfold updateFG62; dsimp only
      rw [← hg_eq, Int.mul_ediv_cancel_left _ hBne]
    have hcop' : Int.gcd (updateFG62 st.f st.g ds.u ds.v ds.q ds.r).1
                         (updateFG62 st.f st.g ds.u ds.v ds.q ds.r).2 = 1 := by
      rw [hf'_eq, hg'_eq]
      exact coprime_preserved_batch st.f st.g ds.f ds.g ds.u ds.v ds.q ds.r hcop hf_eq hg_eq hdet
    have hf'_odd : (updateFG62 st.f st.g ds.u ds.v ds.q ds.r).1 % 2 ≠ 0 := by
      rw [hf'_eq]; exact hf_odd
    unfold modinv64Loop modinv64Batch
    dsimp only
    exact ih _ hf'_odd hcop' hsound.1 hsound.2 ⟨hbnd.1, hbnd.2.1⟩ ⟨hbnd.2.2.1, hbnd.2.2.2⟩

private theorem add_mod_self (x M : Int) : (x + M) % M = x % M := by
  have h : x + M = x + M * 1 := by omega
  rw [h, Int.add_mul_emod_self_left]

private theorem neg_emod_congr (a b M : Int) (h : a % M = b % M) : (-a) % M = (-b) % M := by
  have ha : -a = 0 - a := by omega
  have hb : -b = 0 - b := by omega
  rw [ha, hb, Int.sub_emod, h, ← Int.sub_emod]

/-- Normalization correctness: maps any `d ∈ (-2M, M)` and `sign` into `[0, M)`
    preserving `(if sign < 0 then -d else d) mod M`. -/
theorem normalize62_spec (M d sign : Int) (_hM : 0 < M)
    (hd_lo : -2 * M < d) (hd_hi : d < M) :
    let res := normalize62 M d sign
    0 ≤ res ∧ res < M ∧
    res % M = (if sign < 0 then -d else d) % M := by
  unfold normalize62
  dsimp only
  let d1 := if d < 0 then d + M else d
  have hd1_lo : -M < d1 := by dsimp only [d1]; split <;> omega
  have hd1_hi : d1 < M := by dsimp only [d1]; split <;> omega
  have hd1_mod : d1 % M = d % M := by
    dsimp only [d1]; split
    · exact add_mod_self d M
    · rfl
  let d2 := if sign < 0 then -d1 else d1
  have hd2_lo : -M < d2 := by dsimp only [d2]; split <;> omega
  have hd2_hi : d2 < M := by dsimp only [d2]; split <;> omega
  have hd2_mod : d2 % M = (if sign < 0 then -d else d) % M := by
    dsimp only [d2]; split
    · exact neg_emod_congr d1 d M hd1_mod
    · exact hd1_mod
  change 0 ≤ (if d2 < 0 then d2 + M else d2) ∧ (if d2 < 0 then d2 + M else d2) < M ∧
    (if d2 < 0 then d2 + M else d2) % M = (if sign < 0 then -d else d) % M
  refine ⟨?_, ?_, ?_⟩
  · split <;> omega
  · split <;> omega
  · split
    · rw [add_mod_self, hd2_mod]
    · exact hd2_mod

/-- Main Soundness Theorem (`modinv64_sound`):
    For ANY odd modulus `M > 1`, `M_inv62` with `(M * M_inv62) % 2^62 = 1`, and any
    coprime `a` (`Int.gcd M a = 1`), if after `k` batches of `modinv64` we have
    `g = 0`, then `f = 1 ∨ f = -1`, and `inv = normalize62 M d f` satisfies
    `0 ≤ inv < M` and `(inv * a) % M = 1`. -/
theorem modinv64_sound (M M_inv62 a : Int) (k : Nat)
    (hM : 1 < M) (hoddM : M % 2 = 1) (hinv : (M * M_inv62) % ((2 : Int) ^ 62) = 1)
    (hcop : Int.gcd M a = 1)
    (hg0 : (modinv64Loop M M_inv62 k (modinv64Init M a)).g = 0) :
    let out := modinv64Loop M M_inv62 k (modinv64Init M a)
    let inv := normalize62 M out.d out.f
    (out.f = 1 ∨ out.f = -1) ∧ 0 ≤ inv ∧ inv < M ∧ (inv * a) % M = 1 := by
  have hinv_loop := modinv64Loop_inv M M_inv62 a (by omega) hoddM hinv k (modinv64Init M a)
    (by unfold modinv64Init; dsimp only; omega)
    hcop
    (by unfold modinv64Init; dsimp only; simp)
    (by unfold modinv64Init; dsimp only; simp)
    (by unfold modinv64Init; dsimp only; omega)
    (by unfold modinv64Init; dsimp only; omega)
  dsimp only at hinv_loop ⊢
  let out := modinv64Loop M M_inv62 k (modinv64Init M a)
  change out.f % 2 ≠ 0 ∧ Int.gcd out.f out.g = 1 ∧ (out.d * a) % M = out.f % M ∧
    (out.e * a) % M = out.g % M ∧ -2 * M < out.d ∧ out.d < M ∧ -2 * M < out.e ∧ out.e < M at hinv_loop
  rcases hinv_loop with ⟨_, hcop_out, hda, _, hd_lo, hd_hi, _, _⟩
  have hf_pm1 : out.f = 1 ∨ out.f = -1 := by
    have hg0' : out.g = 0 := hg0
    rw [hg0'] at hcop_out
    have habs : out.f.natAbs = 1 := by simpa [Int.gcd] using hcop_out
    omega
  have hnorm := normalize62_spec M out.d out.f (by omega) hd_lo hd_hi
  dsimp only at hnorm
  rcases hnorm with ⟨hlo, hhi, hmod⟩
  change (out.f = 1 ∨ out.f = -1) ∧ 0 ≤ normalize62 M out.d out.f ∧
    normalize62 M out.d out.f < M ∧ (normalize62 M out.d out.f * a) % M = 1
  refine ⟨hf_pm1, hlo, hhi, ?_⟩
  have h1M : (1 : Int) % M = 1 := Int.emod_eq_of_lt (by omega) hM
  rw [Int.mul_emod, hmod, ← Int.mul_emod]
  rcases hf_pm1 with hf1 | hfm1
  · rw [hf1] at hda ⊢
    simp only [show ¬((1 : Int) < 0) by omega, ↓reduceIte]
    rw [hda, h1M]
  · rw [hfm1] at hda ⊢
    simp only [show ((-1 : Int) < 0) by omega, ↓reduceIte]
    have hneg : (-out.d) * a = -(out.d * a) := by grind
    rw [hneg, neg_emod_congr (out.d * a) (-1) M hda]
    simpa using h1M

/-- Zero-input soundness: when `a = 0`, `modinv64` keeps `f = M`, `g = 0`, `d = 0`
    across ANY number of batches `k`, and `normalize62` returns `0` (matching Fermat `0^(p-2) = 0`). -/
private theorem divstepMatIter_zero_g (f0 : Int) :
    ∀ (k : Nat) (zeta u v q r : Int),
      let t := divstepMatIter k { zeta := zeta, f := f0, g := 0, u := u, v := v, q := q, r := r }
      t.f = f0 ∧ t.g = 0 ∧ t.u = (2 : Int) ^ k * u ∧ t.v = (2 : Int) ^ k * v ∧
      t.q = q ∧ t.r = r := by
  intro k
  induction k with
  | zero => intro zeta u v q r; simp [divstepMatIter]
  | succ k ih =>
    intro zeta u v q r
    unfold divstepMatIter divstepMat
    have hg0 : ¬((0 : Int) % 2 ≠ 0) := by omega
    simp only [hg0, and_false, ↓reduceIte, Int.zero_ediv]
    have hrec := ih (zeta - 1) (2 * u) (2 * v) q r
    dsimp only at hrec ⊢
    have hpow : (2 : Int) ^ (k + 1) = (2 : Int) ^ k * 2 := Int.pow_succ 2 k
    refine ⟨hrec.1, hrec.2.1, ?_, ?_, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩
    · rw [hrec.2.2.1, hpow, Int.mul_assoc]
    · rw [hrec.2.2.2.1, hpow, Int.mul_assoc]

theorem modinv64_zero (M M_inv62 : Int) (hM : 0 < M) (k : Nat) :
    let out := modinv64Loop M M_inv62 k (modinv64Init M 0)
    out.f = M ∧ out.g = 0 ∧ out.d = 0 ∧ normalize62 M out.d out.f = 0 := by
  have hloop : ∀ (n : Nat) (zeta e : Int),
      let out := modinv64Loop M M_inv62 n { zeta := zeta, f := M, g := 0, d := 0, e := e }
      out.f = M ∧ out.g = 0 ∧ out.d = 0 := by
    intro n
    induction n with
    | zero => intro zeta e; simp [modinv64Loop]
    | succ n ih =>
      intro zeta e
      unfold modinv64Loop modinv64Batch
      dsimp only
      have hds := divstepMatIter_zero_g M 62 zeta 1 0 0 1
      dsimp only at hds
      rcases hds with ⟨_, _, hu, hv, hq, hr⟩
      change (divstepsN 62 zeta M 0).u = (2 : Int) ^ 62 * 1 at hu
      change (divstepsN 62 zeta M 0).v = (2 : Int) ^ 62 * 0 at hv
      change (divstepsN 62 zeta M 0).q = 0 at hq
      change (divstepsN 62 zeta M 0).r = 1 at hr
      rw [Int.mul_one] at hu; rw [Int.mul_zero] at hv
      have hd' : (updateDE62 M M_inv62 0 e
                    (divstepsN 62 zeta M 0).u (divstepsN 62 zeta M 0).v
                    (divstepsN 62 zeta M 0).q (divstepsN 62 zeta M 0).r).1 = 0 := by
        unfold updateDE62 updateMultiplier
        rw [hu, hv]; simp
      have hf' : (updateFG62 M 0
                    (divstepsN 62 zeta M 0).u (divstepsN 62 zeta M 0).v
                    (divstepsN 62 zeta M 0).q (divstepsN 62 zeta M 0).r).1 = M := by
        unfold updateFG62
        rw [hu, hv]; simp
      have hg' : (updateFG62 M 0
                    (divstepsN 62 zeta M 0).u (divstepsN 62 zeta M 0).v
                    (divstepsN 62 zeta M 0).q (divstepsN 62 zeta M 0).r).2 = 0 := by
        unfold updateFG62
        rw [hq, hr]; simp
      rw [hd', hf', hg']
      exact ih _ _
  have h := hloop k (-1) 1
  dsimp only at h ⊢
  rcases h with ⟨hf, hg, hd⟩
  unfold modinv64Init
  refine ⟨hf, hg, hd, ?_⟩
  unfold normalize62
  rw [hd, hf]
  simp [show ¬((0 : Int) < 0) by omega, show ¬(M < 0) by omega]

/-- Helper: any `0 < a < M` is coprime to any prime `M`. -/
private theorem coprime_of_prime (M a : Nat) (ha0 : 0 < a) (haM : a < M)
    (hprime : ∀ d : Nat, 1 < d → d < M → M % d ≠ 0) :
    Int.gcd (M : Int) (a : Int) = 1 := by
  change Nat.gcd M a = 1
  let g := Nat.gcd M a
  have hg_M : g ∣ M := Nat.gcd_dvd_left M a
  have hg_a : g ∣ a := Nat.gcd_dvd_right M a
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right M ha0
  have hg_le_a : g ≤ a := Nat.le_of_dvd ha0 hg_a
  by_cases hg1 : g = 1
  · exact hg1
  · exfalso
    exact hprime g (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hg_M)

private theorem lift_inv62_int (M M_inv62 : Nat) (h : (M * M_inv62) % 2 ^ 62 = 1) :
    ((M : Int) * (M_inv62 : Int)) % ((2 : Int) ^ 62) = 1 := by
  have hcast : (((M * M_inv62) % 2 ^ 62 : Nat) : Int) = (1 : Int) := congrArg Int.ofNat h
  rw [Int.natCast_emod, Int.natCast_mul] at hcast
  have hpow : (((2 ^ 62 : Nat) : Int)) = (2 : Int) ^ 62 := by decide
  rw [hpow] at hcast
  exact hcast

/-- Specialization of `modinv64_sound` to the NIST P-521 prime field `F_P` using `P_prime`:
    every `0 < a < P` is automatically coprime to `P`. -/
theorem modinv64_sound_P (a : Nat) (ha0 : 0 < a) (haP : a < P) (k : Nat)
    (hg0 : (modinv64Loop (P : Int) (P_INV62 : Int) k (modinv64Init (P : Int) (a : Int))).g = 0) :
    let out := modinv64Loop (P : Int) (P_INV62 : Int) k (modinv64Init (P : Int) (a : Int))
    let inv := normalize62 (P : Int) out.d out.f
    0 ≤ inv ∧ inv < (P : Int) ∧ (inv * (a : Int)) % (P : Int) = 1 := by
  have hcop : Int.gcd (P : Int) (a : Int) = 1 := coprime_of_prime P a ha0 haP P_prime
  have hP1_nat : (1 : Nat) < P := by have := P_mod_4; omega
  have hP1 : (1 : Int) < (P : Int) := Int.ofNat_lt.mpr hP1_nat
  have hPodd : (P : Int) % 2 = 1 := by
    have hnat : P % 2 = 1 := by have := P_mod_4; omega
    have hcast : (((P % 2 : Nat) : Int)) = (1 : Int) := congrArg Int.ofNat hnat
    rwa [Int.natCast_emod] at hcast
  have hPinv : ((P : Int) * (P_INV62 : Int)) % ((2 : Int) ^ 62) = 1 :=
    lift_inv62_int P P_INV62 p_inv62_exact
  have h := modinv64_sound (P : Int) (P_INV62 : Int) (a : Int) k hP1 hPodd hPinv hcop hg0
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

private theorem N_gt_one : (1 : Nat) < N := by unfold N; omega
private theorem N_odd : N % 2 = 1 := by unfold N; omega

private theorem int_gcd_ofNat (m n : Nat) (h : Nat.gcd m n = 1) : Int.gcd (m : Int) (n : Int) = 1 := h

/-- Specialization of `modinv64_sound` to the NIST P-521 scalar group order `N`. -/
theorem modinv64_sound_N (a : Nat) (hcop : Nat.gcd N a = 1) (k : Nat)
    (hg0 : (modinv64Loop (N : Int) (N_INV62 : Int) k (modinv64Init (N : Int) (a : Int))).g = 0) :
    let out := modinv64Loop (N : Int) (N_INV62 : Int) k (modinv64Init (N : Int) (a : Int))
    let inv := normalize62 (N : Int) out.d out.f
    0 ≤ inv ∧ inv < (N : Int) ∧ (inv * (a : Int)) % (N : Int) = 1 := by
  have hN1 : (1 : Int) < (N : Int) := Int.ofNat_lt.mpr N_gt_one
  have hNodd : (N : Int) % 2 = 1 := by
    have hcast : (((N % 2 : Nat) : Int)) = (1 : Int) := congrArg Int.ofNat N_odd
    rwa [Int.natCast_emod] at hcast
  have hNinv : ((N : Int) * (N_INV62 : Int)) % ((2 : Int) ^ 62) = 1 :=
    lift_inv62_int N N_INV62 n_inv62_exact
  have h := modinv64_sound (N : Int) (N_INV62 : Int) (a : Int) k hN1 hNodd hNinv (int_gcd_ofNat N a hcop) hg0
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-! ### Part 5: Exact Limb Conversions (9x58 Fe <-> 9x62 Signed62 <-> 9x64 Scalar) -/

/-- Exact value of 9 unsigned 62-bit limbs (matching `secp521r1_modinv64_signed62` when non-negative). -/
def limbs62ToNat (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat) : Nat :=
  v0 + v1 * 2 ^ 62 + v2 * 2 ^ 124 + v3 * 2 ^ 186 + v4 * 2 ^ 248
  + v5 * 2 ^ 310 + v6 * 2 ^ 372 + v7 * 2 ^ 434 + v8 * 2 ^ 496

/-- Exact value of 9 unsigned 64-bit scalar limbs (matching `secp521r1_scalar`). -/
def limbs64ToNat (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat) : Nat :=
  d0 + d1 * 2 ^ 64 + d2 * 2 ^ 128 + d3 * 2 ^ 192 + d4 * 2 ^ 256
  + d5 * 2 ^ 320 + d6 * 2 ^ 384 + d7 * 2 ^ 448 + d8 * 2 ^ 512

/-- Theorem: `fe_to_signed62` preserves the integer value identically for every canonical `Fe`. -/
theorem fe_to_signed62_exact (a : Fe) (ha : a.Canonical) :
    let v0 := a.n0 + (a.n1 % 2 ^ 4) * 2 ^ 58
    let v1 := a.n1 / 2 ^ 4 + (a.n2 % 2 ^ 8) * 2 ^ 54
    let v2 := a.n2 / 2 ^ 8 + (a.n3 % 2 ^ 12) * 2 ^ 50
    let v3 := a.n3 / 2 ^ 12 + (a.n4 % 2 ^ 16) * 2 ^ 46
    let v4 := a.n4 / 2 ^ 16 + (a.n5 % 2 ^ 20) * 2 ^ 42
    let v5 := a.n5 / 2 ^ 20 + (a.n6 % 2 ^ 24) * 2 ^ 38
    let v6 := a.n6 / 2 ^ 24 + (a.n7 % 2 ^ 28) * 2 ^ 34
    let v7 := a.n7 / 2 ^ 28 + (a.n8 % 2 ^ 32) * 2 ^ 30
    let v8 := a.n8 / 2 ^ 32
    v0 < 2 ^ 62 ∧ v1 < 2 ^ 62 ∧ v2 < 2 ^ 62 ∧ v3 < 2 ^ 62 ∧
    v4 < 2 ^ 62 ∧ v5 < 2 ^ 62 ∧ v6 < 2 ^ 62 ∧ v7 < 2 ^ 62 ∧ v8 < 2 ^ 25 ∧
    limbs62ToNat v0 v1 v2 v3 v4 v5 v6 v7 v8 = a.toNat := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  unfold limbs62ToNat Fe.toNat B58 B57 at *
  dsimp only
  omega

/-- Theorem: `signed62_to_fe` preserves the integer value identically and produces canonical bounds. -/
theorem signed62_to_fe_exact (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat)
    (h0 : v0 < 2 ^ 62) (h1 : v1 < 2 ^ 62) (h2 : v2 < 2 ^ 62) (h3 : v3 < 2 ^ 62)
    (h4 : v4 < 2 ^ 62) (h5 : v5 < 2 ^ 62) (h6 : v6 < 2 ^ 62) (h7 : v7 < 2 ^ 62)
    (h8 : v8 < 2 ^ 25) :
    let r : Fe :=
      ⟨ v0 % 2 ^ 58,
        v0 / 2 ^ 58 + (v1 % 2 ^ 54) * 2 ^ 4,
        v1 / 2 ^ 54 + (v2 % 2 ^ 50) * 2 ^ 8,
        v2 / 2 ^ 50 + (v3 % 2 ^ 46) * 2 ^ 12,
        v3 / 2 ^ 46 + (v4 % 2 ^ 42) * 2 ^ 16,
        v4 / 2 ^ 42 + (v5 % 2 ^ 38) * 2 ^ 20,
        v5 / 2 ^ 38 + (v6 % 2 ^ 34) * 2 ^ 24,
        v6 / 2 ^ 34 + (v7 % 2 ^ 30) * 2 ^ 28,
        v7 / 2 ^ 30 + v8 * 2 ^ 32 ⟩
    r.n0 < B58 ∧ r.n1 < B58 ∧ r.n2 < B58 ∧ r.n3 < B58 ∧
    r.n4 < B58 ∧ r.n5 < B58 ∧ r.n6 < B58 ∧ r.n7 < B58 ∧ r.n8 < B57 ∧
    r.toNat = limbs62ToNat v0 v1 v2 v3 v4 v5 v6 v7 v8 := by
  unfold limbs62ToNat Fe.toNat B58 B57
  dsimp only
  omega

/-- Theorem: `scalar_to_signed62` preserves the integer value identically for every 9x64 scalar. -/
theorem scalar_to_signed62_exact (d0 d1 d2 d3 d4 d5 d6 d7 d8 : Nat)
    (h0 : d0 < 2 ^ 64) (h1 : d1 < 2 ^ 64) (h2 : d2 < 2 ^ 64) (h3 : d3 < 2 ^ 64)
    (h4 : d4 < 2 ^ 64) (h5 : d5 < 2 ^ 64) (h6 : d6 < 2 ^ 64) (h7 : d7 < 2 ^ 64)
    (h8 : d8 < 2 ^ 9) :
    let v0 := d0 % 2 ^ 62
    let v1 := d0 / 2 ^ 62 + (d1 % 2 ^ 60) * 2 ^ 2
    let v2 := d1 / 2 ^ 60 + (d2 % 2 ^ 58) * 2 ^ 4
    let v3 := d2 / 2 ^ 58 + (d3 % 2 ^ 56) * 2 ^ 6
    let v4 := d3 / 2 ^ 56 + (d4 % 2 ^ 54) * 2 ^ 8
    let v5 := d4 / 2 ^ 54 + (d5 % 2 ^ 52) * 2 ^ 10
    let v6 := d5 / 2 ^ 52 + (d6 % 2 ^ 50) * 2 ^ 12
    let v7 := d6 / 2 ^ 50 + (d7 % 2 ^ 48) * 2 ^ 14
    let v8 := d7 / 2 ^ 48 + d8 * 2 ^ 16
    v0 < 2 ^ 62 ∧ v1 < 2 ^ 62 ∧ v2 < 2 ^ 62 ∧ v3 < 2 ^ 62 ∧
    v4 < 2 ^ 62 ∧ v5 < 2 ^ 62 ∧ v6 < 2 ^ 62 ∧ v7 < 2 ^ 62 ∧ v8 < 2 ^ 25 ∧
    limbs62ToNat v0 v1 v2 v3 v4 v5 v6 v7 v8 = limbs64ToNat d0 d1 d2 d3 d4 d5 d6 d7 d8 := by
  unfold limbs62ToNat limbs64ToNat
  dsimp only
  omega

/-- Theorem: `signed62_to_scalar` preserves the integer value identically for every canonical 9x62 value. -/
theorem signed62_to_scalar_exact (v0 v1 v2 v3 v4 v5 v6 v7 v8 : Nat)
    (h0 : v0 < 2 ^ 62) (h1 : v1 < 2 ^ 62) (h2 : v2 < 2 ^ 62) (h3 : v3 < 2 ^ 62)
    (h4 : v4 < 2 ^ 62) (h5 : v5 < 2 ^ 62) (h6 : v6 < 2 ^ 62) (h7 : v7 < 2 ^ 62)
    (h8 : v8 < 2 ^ 25) :
    let d0 := v0 + (v1 % 2 ^ 2) * 2 ^ 62
    let d1 := v1 / 2 ^ 2 + (v2 % 2 ^ 4) * 2 ^ 60
    let d2 := v2 / 2 ^ 4 + (v3 % 2 ^ 6) * 2 ^ 58
    let d3 := v3 / 2 ^ 6 + (v4 % 2 ^ 8) * 2 ^ 56
    let d4 := v4 / 2 ^ 8 + (v5 % 2 ^ 10) * 2 ^ 54
    let d5 := v5 / 2 ^ 10 + (v6 % 2 ^ 12) * 2 ^ 52
    let d6 := v6 / 2 ^ 12 + (v7 % 2 ^ 14) * 2 ^ 50
    let d7 := v7 / 2 ^ 14 + (v8 % 2 ^ 16) * 2 ^ 48
    let d8 := v8 / 2 ^ 16
    d0 < 2 ^ 64 ∧ d1 < 2 ^ 64 ∧ d2 < 2 ^ 64 ∧ d3 < 2 ^ 64 ∧
    d4 < 2 ^ 64 ∧ d5 < 2 ^ 64 ∧ d6 < 2 ^ 64 ∧ d7 < 2 ^ 64 ∧ d8 < 2 ^ 9 ∧
    limbs64ToNat d0 d1 d2 d3 d4 d5 d6 d7 d8 = limbs62ToNat v0 v1 v2 v3 v4 v5 v6 v7 v8 := by
  unfold limbs62ToNat limbs64ToNat
  dsimp only
  omega

end Secp521r1.SafeGCD
