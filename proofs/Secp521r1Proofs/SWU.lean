/-
  Universal formal verification of RFC 9380 Simplified SWU (Z = -4) on NIST P-521:
    - swu_g_ratio: exact polynomial ratio g(x2) = tv1^3 * g(x1) mod P
    - swu_c2_has_sqrt: exceptional point SWU_C2 always yields a quadratic residue
    - swu_exists_sqrt: for every u : Nat, at least one of g(x1) or g(x2) is a square mod P
    - swuMap_onCurve: ∀ u : Nat, swuMap u returns an affine point on NIST P-521
    - swuMap_preimage_complete: ∀ u : Nat, v = (-4) * u^2 satisfies either the exceptional
      condition (v^2 + v ≡ 0 mod P, x = SWU_C2) or one of the two quadratic inversion equations
-/

import Secp521r1Proofs.Group
import Secp521r1Proofs.Prime

set_option exponentiation.threshold 1024

namespace Secp521r1.SWU

open Secp521r1.Field
open Secp521r1.Group
open Secp521r1.Prime

/-- Helper: lift `fAdd`, `fSub`, `fMul`, `fNeg` to `Int` modulo `Pi = (P : Int)`. -/
def Pi : Int := (P : Int)

theorem Pi_pos : (0 : Int) < Pi := Int.ofNat_lt.mpr P_pos

theorem fAdd_int (a b : Nat) : ((fAdd a b : Nat) : Int) % Pi = ((a : Int) + (b : Int)) % Pi := by
  unfold fAdd Pi
  rw [Int.natCast_emod, Int.natCast_add, Int.emod_emod]

theorem fMul_int (a b : Nat) : ((fMul a b : Nat) : Int) % Pi = ((a : Int) * (b : Int)) % Pi := by
  unfold fMul Pi
  rw [Int.natCast_emod, Int.natCast_mul, Int.emod_emod]

theorem fSub_int (a b : Nat) : ((fSub a b : Nat) : Int) % Pi = ((a : Int) - (b : Int)) % Pi := by
  unfold fSub Pi
  have hge : b % P ≤ a % P + P := by
    have := Nat.mod_lt b P_pos; omega
  rw [Int.natCast_emod, Int.ofNat_sub hge, Int.natCast_add, Int.natCast_emod, Int.natCast_emod]
  have heq : (a : Int) % (P : Int) + (P : Int) - (b : Int) % (P : Int) =
      ((a : Int) % (P : Int) - (b : Int) % (P : Int)) + (P : Int) * 1 := by omega
  rw [heq, Int.add_mul_emod_self_left, ← Int.sub_emod, Int.emod_emod]

theorem fNeg_int (a : Nat) : ((fNeg a : Nat) : Int) % Pi = (-(a : Int)) % Pi := by
  unfold fNeg Pi
  have hge : a % P ≤ P := Nat.le_of_lt (Nat.mod_lt a P_pos)
  rw [Int.natCast_emod, Int.ofNat_sub hge, Int.natCast_emod]
  have heq : (P : Int) - (a : Int) % (P : Int) = (0 % (P : Int) - (a : Int) % (P : Int)) + (P : Int) * 1 := by
    simp; omega
  rw [heq, Int.add_mul_emod_self_left, ← Int.sub_emod, Int.emod_emod]
  simp

theorem fNeg_sq (y : Nat) : fMul (fNeg y) (fNeg y) = fMul y y := by
  have hI : ((fMul (fNeg y) (fNeg y) : Nat) : Int) % Pi = ((fMul y y : Nat) : Int) % Pi := by
    rw [fMul_int, Int.mul_emod, fNeg_int, ← Int.mul_emod, fMul_int]
    have : (-(y : Int)) * (-(y : Int)) = (y : Int) * (y : Int) := by grind
    rw [this]
  have h1 : fMul (fNeg y) (fNeg y) < P := Nat.mod_lt _ P_pos
  have h2 : fMul y y < P := Nat.mod_lt _ P_pos
  unfold Pi at hI
  rw [Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1),
      Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h2)] at hI
  exact Int.ofNat.inj hI

theorem swuG_int (x : Nat) :
    ((swuG x : Nat) : Int) % Pi =
    ((x : Int) * (x : Int) * (x : Int) - 3 * (x : Int) + (CURVE_B : Int)) % Pi := by
  unfold swuG
  rw [fAdd_int, Int.add_emod, fSub_int, Int.sub_emod, fMul_int, Int.mul_emod, fMul_int,
      fMul_int (3 : Nat) x]
  simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, Int.emod_emod]
  rfl

/-- Concrete square root of `swuG SWU_C2` modulo P. -/
private def SWU_C2_Y : Nat :=
  0x1386c4faab4b9b73ecf30fe24c43a7626603ea9ac33ef6a2456332501e77d10f589f08f8a82959f40b2dd9132b2f24046121095b8eb1b71bd9749bd5aed3e0a14f5

private theorem swu_c2_y_sq : (SWU_C2_Y * SWU_C2_Y) % P = swuG SWU_C2 := by decide
private theorem swu_c2_g_lt : swuG SWU_C2 < P := Nat.mod_lt _ P_pos

/-- Any residue with a witness square root satisfies the precondition of `feSqrtNat_complete`. -/
theorem has_sqrt_of_witness (a y : Nat) (h : (y * y) % P = a % P) :
    ∃ r : Nat, feSqrtNat a = some r ∧ r < P ∧ (r * r) % P = a % P := by
  apply feSqrtNat_complete
  by_cases ha0 : a % P = 0
  · exact Or.inl ha0
  · right
    have hy0 : y % P ≠ 0 := by
      intro hy
      have : (y * y) % P = 0 := by rw [Nat.mul_mod, hy, Nat.zero_mul, Nat.zero_mod]
      omega
    rw [modPow_P_eq]
    have hf := fermat_little_P y hy0
    rw [modPow_P_eq] at hf
    have hpow : (a ^ ((P - 1) / 2)) % P = ((y * y) ^ ((P - 1) / 2)) % P := by
      rw [Nat.pow_mod, ← h, ← Nat.pow_mod]
    rw [hpow]
    have h2 : (y * y) ^ ((P - 1) / 2) = y ^ (P - 1) := by
      rw [← Nat.pow_two, ← Nat.pow_mul]
      congr 1
    rw [h2, hf]

/-- Theorem: At the SWU exceptional point `SWU_C2`, `feSqrtNat (swuG SWU_C2)` always succeeds. -/
theorem swu_c2_has_sqrt :
    ∃ y : Nat, feSqrtNat (swuG SWU_C2) = some y ∧ y < P ∧ (y * y) % P = swuG SWU_C2 := by
  have h := has_sqrt_of_witness (swuG SWU_C2) SWU_C2_Y
    (by rw [swu_c2_y_sq, Nat.mod_eq_of_lt swu_c2_g_lt])
  rcases h with ⟨y, h1, h2, h3⟩
  exact ⟨y, h1, h2, by rw [Nat.mod_eq_of_lt swu_c2_g_lt] at h3; exact h3⟩

private theorem ring_mul_reassoc1 (t c i : Int) :
    3 * t * (c * (1 + i)) = 3 * c * (t + t * i) := by grind

private theorem ring_mul_reassoc2 (c i t : Int) :
    (c * (1 + i) - c) * t = c * (t * i) := by grind

private theorem ring_mul_reassoc3 (v c i ci : Int) :
    v * (c * (1 + i)) * ci = c * ci * (v * (1 + i)) := by grind

private theorem ring_v_sq_add_v (v : Int) :
    v * v + v = v * (v + 1) := by grind

private theorem ring_swu_case2_expand (v i : Int) :
    (v + 1) * (v * v + (1 - v * (1 + i)) * v + (1 - v * (1 + i))) =
    (v + 1) * (1 - (v * v + v) * i) := by grind

/-- Pure algebraic factorization underlying Simplified SWU (generic over `b : Int` so `grind` is instant). -/
private theorem swu_poly_factor (t x b : Int) :
    ((t * x) * (t * x) * (t * x) - 3 * (t * x) + b) -
    (t * t * t * (x * x * x - 3 * x + b)) =
    (t - 1) * (3 * (t * t + t) * x - b * (t * t + t + 1)) := by
  grind

/-- Theorem (Fundamental SWU Algebraic Ratio):
    Whenever `tv2 = (tv1^2 + tv1) % P ≠ 0`, `x1 = SWU_C1 * (1 + tv2⁻¹) % P`, and `x2 = tv1 * x1 % P`,
    we have `swuG x2 = (tv1^3 * swuG x1) % P`. -/
theorem swu_g_ratio (tv1 : Nat)
    (htv2_nz : fAdd (fMul tv1 tv1) tv1 ≠ 0) :
    let tv2 := fAdd (fMul tv1 tv1) tv1
    let x1 := fMul SWU_C1 (fAdd 1 (feInvNat tv2))
    let x2 := fMul tv1 x1
    swuG x2 = fMul (fMul (fMul tv1 tv1) tv1) (swuG x1) := by
  dsimp only
  let tv2 := fAdd (fMul tv1 tv1) tv1
  let inv := feInvNat tv2
  let x1 := fMul SWU_C1 (fAdd 1 inv)
  let x2 := fMul tv1 x1
  have htv2_lt : tv2 < P := Nat.mod_lt _ P_pos
  have htv2_mod_nz : tv2 % P ≠ 0 := by rw [Nat.mod_eq_of_lt htv2_lt]; exact htv2_nz
  have hinv : ((tv2 : Int) * (inv : Int)) % Pi = 1 % Pi := by
    have h := feInvNat_mul_self tv2 htv2_mod_nz
    have h1lt : 1 < P := by unfold P; omega
    unfold Pi
    rw [← Int.natCast_mul, ← Int.natCast_emod, h]
    exact (Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)).symm
  have hc1 : (3 * (SWU_C1 : Int)) % Pi = (CURVE_B : Int) % Pi := by
    have h := swu_c1_exact
    have hblt : CURVE_B < P := by decide
    unfold Pi
    have h3 : (3 * (SWU_C1 : Int)) = (((3 * SWU_C1 : Nat) : Int)) := by rw [Int.natCast_mul]; rfl
    rw [h3, ← Int.natCast_emod, h]
    exact (Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hblt)).symm
  have htv2_I : (tv2 : Int) % Pi = ((tv1 : Int) * (tv1 : Int) + (tv1 : Int)) % Pi := by
    have h := fAdd_int (fMul tv1 tv1) tv1
    rw [Int.add_emod, fMul_int, ← Int.add_emod] at h
    exact h
  have hx1_I : (x1 : Int) % Pi = ((SWU_C1 : Int) * (1 + (inv : Int))) % Pi := by
    have h := fMul_int SWU_C1 (fAdd 1 inv)
    rw [Int.mul_emod, fAdd_int, ← Int.mul_emod] at h
    exact h
  have hx2_I : (x2 : Int) % Pi = ((tv1 : Int) * (x1 : Int)) % Pi := fMul_int tv1 x1
  have hkey : (3 * ((tv1 : Int) * (tv1 : Int) + (tv1 : Int)) * (x1 : Int)) % Pi =
              ((CURVE_B : Int) * ((tv1 : Int) * (tv1 : Int) + (tv1 : Int) + 1)) % Pi := by
    calc (3 * ((tv1 : Int) * (tv1 : Int) + (tv1 : Int)) * (x1 : Int)) % Pi
        = (3 * (tv2 : Int) * ((SWU_C1 : Int) * (1 + (inv : Int)))) % Pi := by
          rw [Int.mul_emod, Int.mul_emod 3, ← htv2_I, hx1_I, ← Int.mul_emod 3, ← Int.mul_emod]
      _ = ((3 * (SWU_C1 : Int)) * ((tv2 : Int) + (tv2 : Int) * (inv : Int))) % Pi := by
          congr 1; exact ring_mul_reassoc1 _ _ _
      _ = ((CURVE_B : Int) * ((tv2 : Int) + 1)) % Pi := by
          rw [Int.mul_emod, hc1, Int.add_emod (tv2 : Int), hinv, ← Int.add_emod, ← Int.mul_emod]
      _ = ((CURVE_B : Int) * ((tv1 : Int) * (tv1 : Int) + (tv1 : Int) + 1)) % Pi := by
          rw [Int.mul_emod, Int.add_emod (tv2 : Int), htv2_I, ← Int.add_emod, ← Int.mul_emod]
  have hdiff : (((swuG x2 : Nat) : Int) - ((fMul (fMul (fMul tv1 tv1) tv1) (swuG x1) : Nat) : Int)) % Pi = 0 := by
    have hrhs_mod : ((fMul (fMul (fMul tv1 tv1) tv1) (swuG x1) : Nat) : Int) % Pi =
        ((tv1 : Int) * (tv1 : Int) * (tv1 : Int) *
         ((x1 : Int) * (x1 : Int) * (x1 : Int) - 3 * (x1 : Int) + (CURVE_B : Int))) % Pi := by
      rw [fMul_int, Int.mul_emod, fMul_int, Int.mul_emod (fMul tv1 tv1 : Int), fMul_int, swuG_int x1]
      simp only [Int.mul_emod, Int.emod_emod]
    have hlhs_mod : ((swuG x2 : Nat) : Int) % Pi =
        (((tv1 : Int) * (x1 : Int)) * ((tv1 : Int) * (x1 : Int)) * ((tv1 : Int) * (x1 : Int)) -
         3 * ((tv1 : Int) * (x1 : Int)) + (CURVE_B : Int)) % Pi := by
      rw [swuG_int x2]
      simp only [Int.add_emod, Int.sub_emod, Int.mul_emod, hx2_I, Int.emod_emod]
    rw [Int.sub_emod, hlhs_mod, hrhs_mod, ← Int.sub_emod]
    have hfac := swu_poly_factor (tv1 : Int) (x1 : Int) (CURVE_B : Int)
    rw [hfac, Int.mul_emod, Int.sub_emod (3 * ((tv1 : Int) * (tv1 : Int) + (tv1 : Int)) * (x1 : Int)),
        hkey, Int.sub_self, Int.zero_emod, Int.mul_zero, Int.zero_emod]
  have hlt1 : swuG x2 < P := Nat.mod_lt _ P_pos
  have hlt2 : fMul (fMul (fMul tv1 tv1) tv1) (swuG x1) < P := Nat.mod_lt _ P_pos
  have hmod_eq : ((swuG x2 : Nat) : Int) % Pi = ((fMul (fMul (fMul tv1 tv1) tv1) (swuG x1) : Nat) : Int) % Pi := by
    have h1 := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hdiff
    exact h1
  unfold Pi at hmod_eq
  rw [Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hlt1),
      Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hlt2)] at hmod_eq
  exact Int.ofNat.inj hmod_eq

private theorem sq_pred_eq (m : Nat) (hm : 2 ≤ m) :
    (m - 1) * (m - 1) = 1 + m * (m - 2) := by
  have h1 : m = (m - 2) + 2 := by omega
  have h2 : m - 1 = (m - 2) + 1 := by omega
  rw [h2, h1]; grind

private theorem pow_mul_mod_split (a b e m : Nat) :
    ((a * b) % m) ^ e % m = ((a ^ e % m) * (b ^ e % m)) % m := by
  rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]

/-- Theorem: For every `u : Nat`, at least one of `g(x1)` or `g(x2)` in `swuMap u` has a square root mod P. -/
theorem swu_exists_sqrt (u : Nat) :
    let u0 := u % P
    let tv1 := fMul (P - 4) (fMul u0 u0)
    let tv2 := fAdd (fMul tv1 tv1) tv1
    let x1 := if tv2 == 0 then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2))
    let x2 := fMul tv1 x1
    (∃ y1, feSqrtNat (swuG x1) = some y1) ∨ (∃ y2, feSqrtNat (swuG x2) = some y2) := by
  dsimp only
  let u0 := u % P
  let tv1 := fMul (P - 4) (fMul u0 u0)
  let tv2 := fAdd (fMul tv1 tv1) tv1
  by_cases htv2 : tv2 = 0
  · left
    have hbeq : (tv2 == 0) = true := beq_iff_eq.mpr htv2
    change ∃ y1, feSqrtNat (swuG (if (tv2 == 0) = true then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2)))) = some y1
    rw [hbeq]
    simp only [↓reduceIte]
    rcases swu_c2_has_sqrt with ⟨y, hy, _, _⟩
    exact ⟨y, hy⟩
  · have hbeq : (tv2 == 0) = false := beq_false_of_ne htv2
    change (∃ y1, feSqrtNat (swuG (if (tv2 == 0) = true then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2)))) = some y1) ∨
           (∃ y2, feSqrtNat (swuG (fMul tv1 (if (tv2 == 0) = true then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2))))) = some y2)
    rw [hbeq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    let x1 := fMul SWU_C1 (fAdd 1 (feInvNat tv2))
    let x2 := fMul tv1 x1
    have hgx1_lt : swuG x1 < P := Nat.mod_lt _ P_pos
    by_cases hgx1_0 : swuG x1 % P = 0
    · left
      rcases feSqrtNat_complete (swuG x1) (Or.inl hgx1_0) with ⟨y1, hy1, _, _⟩
      exact ⟨y1, hy1⟩
    · rcases euler_criterion_P (swuG x1) hgx1_0 with hsq | hnsq
      · left
        rcases feSqrtNat_complete (swuG x1) (Or.inr hsq) with ⟨y1, hy1, _, _⟩
        exact ⟨y1, hy1⟩
      · right
        have hu0_nz : u0 % P ≠ 0 := by
          intro hu0
          have htv1_0 : tv1 = 0 := by
            dsimp only [tv1, fMul]
            rw [Nat.mul_mod, Nat.mul_mod u0, hu0, Nat.zero_mul, Nat.zero_mod, Nat.zero_mod, Nat.mul_zero, Nat.zero_mod]
          have : tv2 = 0 := by
            dsimp only [tv2, fAdd, fMul]; rw [htv1_0]; simp
          exact htv2 this
        have hratio := swu_g_ratio tv1 htv2
        have hgx2_sq : modPow (swuG x2) ((P - 1) / 2) P = 1 := by
          rw [hratio, modPow_P_eq]
          have htv1_euler : modPow tv1 ((P - 1) / 2) P = P - 1 := by
            rw [modPow_P_eq]
            dsimp only [tv1, fMul]
            have h1 : (((P - 4) * (u0 * u0 % P) % P) ^ ((P - 1) / 2)) % P =
                      (((P - 4) ^ ((P - 1) / 2) % P) * ((u0 ^ (P - 1)) % P)) % P := by
              rw [Nat.pow_mod, Nat.mod_mod, Nat.mul_mod (P - 4), Nat.mod_mod, ← Nat.mul_mod,
                  ← Nat.pow_mod, Nat.mul_pow, Nat.mul_mod]
              have hu_pow : (u0 * u0) ^ ((P - 1) / 2) = u0 ^ (P - 1) := by
                rw [← Nat.pow_two, ← Nat.pow_mul]; congr 1
              rw [hu_pow]
            rw [h1]
            have hn4 := non_sq_neg4; rw [modPow_P_eq] at hn4
            have hu1 := fermat_little_P u0 hu0_nz; rw [modPow_P_eq] at hu1
            rw [hn4, hu1, Nat.mul_one, Nat.mod_eq_of_lt (by unfold P; omega)]
          have hprod : (fMul (fMul (fMul tv1 tv1) tv1) (swuG x1) ^ ((P - 1) / 2)) % P =
              ((((tv1 ^ ((P - 1) / 2) % P) * (tv1 ^ ((P - 1) / 2) % P) % P) *
                 (tv1 ^ ((P - 1) / 2) % P) % P) * (swuG x1 ^ ((P - 1) / 2) % P)) % P := by
            unfold fMul
            rw [pow_mul_mod_split, pow_mul_mod_split, pow_mul_mod_split]
          rw [hprod]
          rw [modPow_P_eq] at htv1_euler hnsq
          rw [htv1_euler, hnsq]
          have hpm1_sq : ((P - 1) * (P - 1)) % P = 1 := by
            have heq := sq_pred_eq P (by unfold P; omega)
            rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by unfold P; omega)]
          have hpm1_lt : P - 1 < P := by unfold P; omega
          rw [hpm1_sq, Nat.one_mul, Nat.mod_eq_of_lt hpm1_lt, hpm1_sq]
        rcases feSqrtNat_complete (swuG x2) (Or.inr hgx2_sq) with ⟨y2, hy2, _, _⟩
        exact ⟨y2, hy2⟩

private theorem swu_c2_lt_P : SWU_C2 < P := by decide

private theorem swuMap_eq_pick (u : Nat) :
    let u0 := u % P
    let tv1 := fMul (P - 4) (fMul u0 u0)
    let tv2 := fAdd (fMul tv1 tv1) tv1
    let x1 := if tv2 == 0 then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2))
    let x2 := fMul tv1 x1
    swuMap u = swuMapPick u0 x1 x2 (feSqrtNat (swuG x1)) (feSqrtNat (swuG x2)) := rfl

private theorem swuMapPick_onCurve (u0 x1 x2 : Nat) (r1 r2 : Option Nat)
    (hx1 : x1 < P) (hx2 : x2 < P)
    (hr1 : feSqrtNat (swuG x1) = r1) (hr2 : feSqrtNat (swuG x2) = r2)
    (hsq : (∃ y1, r1 = some y1) ∨ (∃ y2, r2 = some y2)) :
    match swuMapPick u0 x1 x2 r1 r2 with
    | .inf => False
    | .pt x y => onCurve x y = true := by
  have finish : ∀ x y0, x < P → y0 < P → (y0 * y0) % P = swuG x →
      onCurve x (if (u0 % 2 != y0 % 2) = true then fNeg y0 else y0) = true := by
    intro x y0 hx hy0 hysq
    unfold swuG at hysq
    unfold onCurve
    split
    · have hny_lt : fNeg y0 < P := Nat.mod_lt _ P_pos
      have hny_sq : fMul (fNeg y0) (fNeg y0) = fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B := by
        rw [fNeg_sq]; exact hysq
      simp only [hx, hny_lt, decide_true, Bool.true_and]
      exact beq_iff_eq.mpr hny_sq
    · simp only [hx, hy0, decide_true, Bool.true_and]
      exact beq_iff_eq.mpr hysq
  have hgx1_lt : swuG x1 < P := Nat.mod_lt _ P_pos
  have hgx2_lt : swuG x2 < P := Nat.mod_lt _ P_pos
  unfold swuMapPick
  cases r1 with
  | some y1 =>
    dsimp only
    have ⟨hy1_lt, hy1_sq⟩ := feSqrtNat_sound (swuG x1) y1 hr1
    rw [Nat.mod_eq_of_lt hgx1_lt] at hy1_sq
    exact finish x1 y1 hx1 hy1_lt hy1_sq
  | none =>
    cases r2 with
    | some y2 =>
      dsimp only
      have ⟨hy2_lt, hy2_sq⟩ := feSqrtNat_sound (swuG x2) y2 hr2
      rw [Nat.mod_eq_of_lt hgx2_lt] at hy2_sq
      exact finish x2 y2 hx2 hy2_lt hy2_sq
    | none =>
      rcases hsq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- Theorem (Universal Simplified SWU Curve Membership):
    For EVERY `u : Nat`, `swuMap u` produces an affine point `.pt x y` lying on NIST P-521. -/
theorem swuMap_onCurve (u : Nat) :
    match swuMap u with
    | .inf => False
    | .pt x y => onCurve x y = true := by
  have hsq := swu_exists_sqrt u
  rw [swuMap_eq_pick u]
  dsimp only at hsq ⊢
  let u0 := u % P
  let tv1 := fMul (P - 4) (fMul u0 u0)
  let tv2 := fAdd (fMul tv1 tv1) tv1
  let x1 := if tv2 == 0 then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2))
  let x2 := fMul tv1 x1
  have hx1_lt : x1 < P := by
    dsimp only [x1]
    split
    · exact swu_c2_lt_P
    · exact Nat.mod_lt _ P_pos
  have hx2_lt : x2 < P := Nat.mod_lt _ P_pos
  exact swuMapPick_onCurve u0 x1 x2 _ _ hx1_lt hx2_lt rfl rfl hsq

/-- Preimage equation satisfied by `swuMap u` for `v = (-4) * u^2 mod P`:
    either `u` is exceptional (`v^2 + v ≡ 0 mod P` and `x = SWU_C2`),
    or `v` satisfies Case 1 `(x - c1) * (v^2 + v) ≡ c1 (mod P)`
    or Case 2 `v^2 + (1 - x/c1) * v + (1 - x/c1) ≡ 0 (mod P)`. -/
def swuPreimageProp (v : Nat) : AffPoint → Prop
  | .inf => False
  | .pt x _ =>
    (fAdd (fMul v v) v = 0 ∧ x = SWU_C2) ∨
    ((((x : Int) - (SWU_C1 : Int)) * ((v : Int) * (v : Int) + (v : Int))) % Pi = (SWU_C1 : Int) % Pi) ∨
    (((v : Int) * (v : Int) + (1 - (x : Int) * (SWU_INV_C1 : Int)) * (v : Int) +
      (1 - (x : Int) * (SWU_INV_C1 : Int))) % Pi = 0)

private theorem swuMapPick_preimage_nonex (u0 v x1 x2 : Nat) (r1 r2 : Option Nat)
    (htv2 : fAdd (fMul v v) v ≠ 0)
    (hx1_def : x1 = fMul SWU_C1 (fAdd 1 (feInvNat (fAdd (fMul v v) v))))
    (hx2_def : x2 = fMul v x1)
    (hsq : (∃ y1, r1 = some y1) ∨ (∃ y2, r2 = some y2)) :
    swuPreimageProp v (swuMapPick u0 x1 x2 r1 r2) := by
  let tv2 := fAdd (fMul v v) v
  have htv2_lt : tv2 < P := Nat.mod_lt _ P_pos
  have htv2_nz : tv2 % P ≠ 0 := by rw [Nat.mod_eq_of_lt htv2_lt]; exact htv2
  have hinv : ((tv2 : Int) * (feInvNat tv2 : Int)) % Pi = 1 % Pi := by
    have h := feInvNat_mul_self tv2 htv2_nz
    have h1lt : 1 < P := by unfold P; omega
    unfold Pi
    rw [← Int.natCast_mul, ← Int.natCast_emod, h]
    exact (Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)).symm
  have htv2_I : (tv2 : Int) % Pi = ((v : Int) * (v : Int) + (v : Int)) % Pi := by
    have h := fAdd_int (fMul v v) v
    rw [Int.add_emod, fMul_int, ← Int.add_emod] at h
    exact h
  have hx1_I : (x1 : Int) % Pi = ((SWU_C1 : Int) * (1 + (feInvNat tv2 : Int))) % Pi := by
    rw [hx1_def]
    have h := fMul_int SWU_C1 (fAdd 1 (feInvNat tv2))
    rw [Int.mul_emod, fAdd_int, ← Int.mul_emod] at h
    exact h
  unfold swuMapPick
  cases r1 with
  | some y1 =>
    dsimp only [swuPreimageProp]
    right; left
    calc (((x1 : Int) - (SWU_C1 : Int)) * ((v : Int) * (v : Int) + (v : Int))) % Pi
        = (((SWU_C1 : Int) * (1 + (feInvNat tv2 : Int)) - (SWU_C1 : Int)) * (tv2 : Int)) % Pi := by
          rw [Int.mul_emod, Int.sub_emod, hx1_I, ← Int.sub_emod, ← htv2_I, ← Int.mul_emod]
      _ = ((SWU_C1 : Int) * ((tv2 : Int) * (feInvNat tv2 : Int))) % Pi := by
          congr 1; exact ring_mul_reassoc2 _ _ _
      _ = ((SWU_C1 : Int) * 1) % Pi := by
          rw [Int.mul_emod, hinv, ← Int.mul_emod]
      _ = (SWU_C1 : Int) % Pi := by rw [Int.mul_one]
  | none =>
    cases r2 with
    | some y2 =>
      dsimp only [swuPreimageProp]
      right; right
      have hinv_c1 : ((SWU_C1 : Int) * (SWU_INV_C1 : Int)) % Pi = 1 % Pi := by
        have h := swu_inv_c1_exact
        have h1lt : 1 < P := by unfold P; omega
        unfold Pi
        rw [← Int.natCast_mul, ← Int.natCast_emod, h]
        exact (Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)).symm
      have hx2_I : (x2 : Int) % Pi = ((v : Int) * (x1 : Int)) % Pi := by
        rw [hx2_def]; exact fMul_int v x1
      have hx2_div : ((x2 : Int) * (SWU_INV_C1 : Int)) % Pi =
          ((v : Int) * (1 + (feInvNat tv2 : Int))) % Pi := by
        calc ((x2 : Int) * (SWU_INV_C1 : Int)) % Pi
            = (((v : Int) * ((SWU_C1 : Int) * (1 + (feInvNat tv2 : Int)))) * (SWU_INV_C1 : Int)) % Pi := by
              rw [Int.mul_emod, hx2_I, Int.mul_emod (v : Int), hx1_I, ← Int.mul_emod (v : Int), ← Int.mul_emod]
          _ = (((SWU_C1 : Int) * (SWU_INV_C1 : Int)) * ((v : Int) * (1 + (feInvNat tv2 : Int)))) % Pi := by
              congr 1; exact ring_mul_reassoc3 _ _ _ _
          _ = (1 * ((v : Int) * (1 + (feInvNat tv2 : Int)))) % Pi := by
              rw [Int.mul_emod, hinv_c1, ← Int.mul_emod]
          _ = ((v : Int) * (1 + (feInvNat tv2 : Int))) % Pi := by rw [Int.one_mul]
      have hv1_nz : ((v + 1) : Nat) % P ≠ 0 := by
        intro h0
        have : tv2 = 0 := by
          have hI : (tv2 : Int) % Pi = 0 := by
            rw [htv2_I]
            have hfac : (v : Int) * (v : Int) + (v : Int) = (v : Int) * ((v + 1 : Nat) : Int) := by
              rw [Int.natCast_add]; exact ring_v_sq_add_v (v : Int)
            rw [hfac, Int.mul_emod]
            have h0I : ((v + 1 : Nat) : Int) % Pi = 0 := by
              unfold Pi; rw [← Int.natCast_emod, h0]; rfl
            rw [h0I, Int.mul_zero, Int.zero_emod]
          unfold Pi at hI
          rw [Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr htv2_lt)] at hI
          exact Int.ofNat.inj hI
        exact htv2 this
      let target : Int := (v : Int) * (v : Int) +
          (1 - (x2 : Int) * (SWU_INV_C1 : Int)) * (v : Int) +
          (1 - (x2 : Int) * (SWU_INV_C1 : Int))
      have hmul0 : (((v + 1 : Nat) : Int) * target) % Pi = 0 := by
        dsimp only [target]
        rw [Int.mul_emod]
        have hsub : ((v : Int) * (v : Int) +
            (1 - (x2 : Int) * (SWU_INV_C1 : Int)) * (v : Int) +
            (1 - (x2 : Int) * (SWU_INV_C1 : Int))) % Pi =
            ((v : Int) * (v : Int) +
            (1 - (v : Int) * (1 + (feInvNat tv2 : Int))) * (v : Int) +
            (1 - (v : Int) * (1 + (feInvNat tv2 : Int)))) % Pi := by
          rw [Int.add_emod, Int.add_emod ((v : Int) * (v : Int)),
              Int.mul_emod (1 - (x2 : Int) * (SWU_INV_C1 : Int)),
              Int.sub_emod 1 ((x2 : Int) * (SWU_INV_C1 : Int)), hx2_div,
              ← Int.sub_emod 1, ← Int.mul_emod, ← Int.add_emod ((v : Int) * (v : Int)), ← Int.add_emod]
        rw [hsub, ← Int.mul_emod]
        have hexp : ((v + 1 : Nat) : Int) *
            ((v : Int) * (v : Int) +
             (1 - (v : Int) * (1 + (feInvNat tv2 : Int))) * (v : Int) +
             (1 - (v : Int) * (1 + (feInvNat tv2 : Int)))) =
            (v + 1 : Int) * (1 - ((v : Int) * (v : Int) + (v : Int)) * (feInvNat tv2 : Int)) := by
          rw [Int.natCast_add]; exact ring_swu_case2_expand (v : Int) (feInvNat tv2 : Int)
        rw [hexp, Int.mul_emod, Int.sub_emod 1, Int.mul_emod ((v : Int) * (v : Int) + (v : Int)),
            ← htv2_I, ← Int.mul_emod (tv2 : Int), hinv, Int.sub_self, Int.zero_emod, Int.mul_zero, Int.zero_emod]
      let tNat := (target % Pi).toNat
      have ht_nn : 0 ≤ target % Pi := Int.emod_nonneg target (by have := Pi_pos; omega)
      have ht_cast : (tNat : Int) = target % Pi := Int.toNat_of_nonneg ht_nn
      have hnat0 : ((v + 1) * tNat) % P = 0 := by
        have hI : (((v + 1) * tNat : Nat) : Int) % Pi = 0 := by
          rw [Int.natCast_mul, ht_cast, Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
          exact hmul0
        have hmod' : ((((v + 1) * tNat) % P : Nat) : Int) = (0 : Nat) := by
          rw [Int.natCast_emod]; exact hI
        exact Int.ofNat.inj hmod'
      rcases P_dvd_mul (v + 1) tNat hnat0 with hbad | ht0
      · exact absurd hbad hv1_nz
      · have ht_lt : tNat < P := by
          have h := Int.emod_lt_of_pos target Pi_pos
          rw [← ht_cast] at h
          unfold Pi at h
          exact Int.ofNat_lt.mp h
        rw [Nat.mod_eq_of_lt ht_lt] at ht0
        rw [ht0] at ht_cast
        exact ht_cast.symm
    | none =>
      rcases hsq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private theorem swuMapPick_preimage_ex (u0 v x1 x2 : Nat) (r1 r2 : Option Nat)
    (htv2 : fAdd (fMul v v) v = 0) (hx1 : x1 = SWU_C2) (hr1 : ∃ y1, r1 = some y1) :
    swuPreimageProp v (swuMapPick u0 x1 x2 r1 r2) := by
  subst hx1
  rcases hr1 with ⟨y1, hy1⟩
  subst hy1
  unfold swuMapPick swuPreimageProp
  exact Or.inl ⟨htv2, rfl⟩

/-- Theorem (Universal SWU Preimage Completeness):
    For EVERY `u : Nat`, let `v = (-4) * u^2 mod P` and `.pt x _ = swuMap u`.
    Then either `u` is exceptional (`v^2 + v ≡ 0 mod P` and `x = SWU_C2`), or `v` satisfies
    Case 1 `(x - c1) * (v^2 + v) ≡ c1 (mod P)` or Case 2 `v^2 + (1 - x/c1)*v + (1 - x/c1) ≡ 0 (mod P)`. -/
theorem swuMap_preimage_complete (u : Nat) :
    let u0 := u % P
    let v := fMul (P - 4) (fMul u0 u0)
    swuPreimageProp v (swuMap u) := by
  have hsq := swu_exists_sqrt u
  rw [swuMap_eq_pick u]
  dsimp only at hsq ⊢
  let u0 := u % P
  let v := fMul (P - 4) (fMul u0 u0)
  let tv2 := fAdd (fMul v v) v
  let x1 := if tv2 == 0 then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2))
  let x2 := fMul v x1
  by_cases htv2 : tv2 = 0
  · have hbeq : (tv2 == 0) = true := beq_iff_eq.mpr htv2
    have hsplit : x1 = SWU_C2 := by dsimp only [x1]; rw [hbeq]; rfl
    rcases swu_c2_has_sqrt with ⟨y1, hy1, _, _⟩
    have hr1 : feSqrtNat (swuG x1) = some y1 :=
      (congrArg (fun t => feSqrtNat (swuG t)) hsplit).trans hy1
    exact swuMapPick_preimage_ex u0 v x1 x2 (feSqrtNat (swuG x1)) (feSqrtNat (swuG x2)) htv2 hsplit ⟨y1, hr1⟩
  · have hbeq : (tv2 == 0) = false := beq_false_of_ne htv2
    have hsplit : x1 = fMul SWU_C1 (fAdd 1 (feInvNat tv2)) := by dsimp only [x1]; rw [hbeq]; rfl
    exact swuMapPick_preimage_nonex u0 v x1 x2 (feSqrtNat (swuG x1)) (feSqrtNat (swuG x2)) htv2 hsplit rfl hsq

end Secp521r1.SWU
