/-
  Universal formal verification of Renes-Costello-Batina (2015) complete
  homogeneous projective formulas (Algorithms 4, 5, and 6) on NIST P-521,
  together with kernel verification of the 3 non-trivial 4-tooth comb basis
  points (`comb[2] = 2^131*G`, `comb[4] = 2^262*G`, `comb[8] = 2^393*G`):

    - Fp = Fin P with built-in Lean.Grind.CommRing instance
    - Universal CommRing identities for RCB Alg 4 (`rcbAddR`) and Alg 6 (`rcbDblR`)
    - rcbAddMixed_eq_rcbAdd: ∀ a x2 y2, rcbAddMixed a x2 y2 = rcbAdd a ⟨x2, y2, 1⟩
    - rcbAdd_self_eq_rcbDbl: ∀ p, projOnCurve p = true → rcbAdd p p = rcbDbl p
    - rcbDbl_respects_projEq & rcbAdd_respects_projEq (projective invariance)
    - rcbDbl_onCurve, rcbAdd_onCurve, rcbAddMixed_onCurve (universal curve closure)
    - rcbDbl_matches_affAdd & rcbAdd_matches_affAdd_distinct (universal affine group law)
    - rcbAdd_inf_left, rcbAdd_inf_right, rcbAdd_neg_eq_inf (universal identity & inverse)
    - comb_basis_2_exact, comb_basis_4_exact, comb_basis_8_exact (kernel comb verification)
-/

import Secp521r1Proofs.Group
import Secp521r1Proofs.Prime
import Secp521r1Proofs.CombWitness

set_option exponentiation.threshold 1024

namespace Secp521r1.RCB

open Secp521r1.Field
open Secp521r1.Group
open Secp521r1.Prime

/-! ### Part 1: Finite field Fp = Fin P as a `Lean.Grind.CommRing` -/

instance : NeZero P := ⟨by unfold P; omega⟩

/-- The prime field F_P represented as `Fin P`, inheriting `Lean.Grind.CommRing`. -/
abbrev Fp : Type := Fin P

/-- Canonical projection `Nat → Fp`. -/
def toFp (x : Nat) : Fp := ⟨x % P, Nat.mod_lt x P_pos⟩

theorem toFp_val (x : Nat) : (toFp x).val = x % P := rfl

theorem toFp_mod (x : Nat) : toFp (x % P) = toFp x := by
  apply Fin.ext; simp [toFp]

theorem toFp_zero : toFp 0 = 0 := by
  apply Fin.ext; rfl

theorem toFp_one : toFp 1 = 1 := by
  apply Fin.ext; rfl

theorem toFp_fAdd (a b : Nat) : toFp (fAdd a b) = toFp a + toFp b := by
  apply Fin.ext
  rw [toFp_val, Fin.val_add, toFp_val, toFp_val]
  unfold fAdd; rw [Nat.add_mod, Nat.mod_mod]

theorem toFp_fMul (a b : Nat) : toFp (fMul a b) = toFp a * toFp b := by
  apply Fin.ext
  rw [toFp_val, Fin.val_mul, toFp_val, toFp_val]
  unfold fMul; rw [Nat.mul_mod, Nat.mod_mod]

theorem toFp_fNeg (a : Nat) : toFp (fNeg a) = -toFp a := by
  apply Fin.ext
  rw [toFp_val, Fin.val_neg, toFp_val]
  unfold fNeg
  by_cases h : a % P = 0
  · have h0 : toFp a = 0 := Fin.ext h
    rw [h, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
    simp only [h0, ↓reduceIte]
  · have hne : toFp a ≠ 0 := fun he => h (congrArg Fin.val he)
    have hlt : P - a % P < P := by have := Nat.mod_lt a P_pos; omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
    simp only [hne, ↓reduceIte]

theorem toFp_fSub (a b : Nat) : toFp (fSub a b) = toFp a - toFp b := by
  apply Fin.ext
  rw [toFp_val, Fin.val_sub, toFp_val, toFp_val]
  unfold fSub
  have hb : b % P < P := Nat.mod_lt b P_pos
  have heq : a % P + P - b % P = P - b % P + a % P := by omega
  rw [heq, Nat.mod_mod]

private theorem toFp_ne_zero_of_mod_ne_zero {a : Nat} (h : a % P ≠ 0) : toFp a ≠ 0 := by
  intro he; exact h (congrArg Fin.val he)

private theorem toFp_inj_lt {a b : Nat} (ha : a < P) (hb : b < P) (h : toFp a = toFp b) : a = b := by
  have hv := congrArg Fin.val h
  rw [toFp_val, toFp_val, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

theorem toFp_ofNat_3 : toFp 3 = (3 : Fp) := by
  apply Fin.ext; rfl

theorem toFp_ofNat_2 : toFp 2 = (2 : Fp) := by
  apply Fin.ext; rfl

/-- Integral domain property of `Fp`: `a * b = 0 → a = 0 ∨ b = 0`. -/
theorem Fp_mul_eq_zero (a b : Fp) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  have hv : (a.val * b.val) % P = 0 := congrArg Fin.val h
  rcases P_dvd_mul a.val b.val hv with ha | hb
  · left; apply Fin.ext; rw [Nat.mod_eq_of_lt a.isLt] at ha; exact ha
  · right; apply Fin.ext; rw [Nat.mod_eq_of_lt b.isLt] at hb; exact hb

/-- Every nonzero `a : Fp` has explicit inverse `toFp (feInvNat a.val)`. -/
theorem Fp_mul_inv (a : Fp) (ha : a ≠ 0) : a * toFp (feInvNat a.val) = 1 := by
  have ha_nz : a.val % P ≠ 0 := by
    rw [Nat.mod_eq_of_lt a.isLt]
    intro hz; exact ha (Fin.ext hz)
  have hinv := feInvNat_mul_self a.val ha_nz
  apply Fin.ext
  change (a.val * (feInvNat a.val % P)) % P = 1 % P
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hinv, Nat.mod_eq_of_lt (by unfold P; omega)]

/-- Projective point over any commutative ring `R`. -/
def onCurveR {R : Type} [Lean.Grind.CommRing R] (b X Y Z : R) : Prop :=
  Y * Y * Z = X * X * X - 3 * X * Z * Z + b * Z * Z * Z

/-- Renes-Costello-Batina Algorithm 4 over any commutative ring `R` (for `a = -3`). -/
def rcbAddR {R : Type} [Lean.Grind.CommRing R] (b X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let t0 := X1 * X2; let t1 := Y1 * Y2; let t2 := Z1 * Z2
  let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
  let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
  let Y3 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
  let X3 := 3 * (Y3 - b * t2)
  let Z3 := t1 - X3
  let X3 := t1 + X3
  let t2_3 := 3 * t2
  let Y3 := 3 * (b * Y3 - t2_3 - t0)
  let t0 := 3 * t0 - t2_3
  (t3 * X3 - t4 * Y3, X3 * Z3 + t0 * Y3, t4 * Z3 + t3 * t0)

/-- Renes-Costello-Batina Algorithm 6 over any commutative ring `R` (for `a = -3`). -/
def rcbDblR {R : Type} [Lean.Grind.CommRing R] (b X Y Z : R) : R × R × R :=
  let t0 := X * X; let t1 := Y * Y; let t2 := Z * Z
  let t3 := 2 * X * Y
  let Z3 := 2 * X * Z
  let Y3 := 3 * (b * t2 - Z3)
  let X3 := t1 - Y3
  let Y3 := (Y3 + t1) * X3
  let X3 := X3 * t3
  let t2_3 := 3 * t2
  let Z3 := 3 * (b * Z3 - t2_3 - t0)
  let t0 := 3 * t0 - t2_3
  let Y3 := Y3 + t0 * Z3
  let t0 := 2 * Y * Z
  let X3 := X3 - t0 * Z3
  let Z3 := 4 * t0 * t1
  (X3, Y3, Z3)

/-! ### Part 2: Universal algebraic theorems over any `Lean.Grind.CommRing R` -/

section GenericRing

variable {R : Type} [Lean.Grind.CommRing R]

theorem rcbAddR_comm (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    rcbAddR b X1 Y1 Z1 X2 Y2 Z2 = rcbAddR b X2 Y2 Z2 X1 Y1 Z1 := by
  unfold rcbAddR
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

theorem rcbAddR_homog (b l m X1 Y1 Z1 X2 Y2 Z2 : R) :
    let (X3, Y3, Z3) := rcbAddR b X1 Y1 Z1 X2 Y2 Z2
    rcbAddR b (l * X1) (l * Y1) (l * Z1) (m * X2) (m * Y2) (m * Z2) =
    (l * l * m * m * X3, l * l * m * m * Y3, l * l * m * m * Z3) := by
  unfold rcbAddR; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

theorem rcbDblR_homog (b l X Y Z : R) :
    let (X3, Y3, Z3) := rcbDblR b X Y Z
    rcbDblR b (l * X) (l * Y) (l * Z) =
    (l * l * l * l * X3, l * l * l * l * Y3, l * l * l * l * Z3) := by
  unfold rcbDblR; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

theorem rcbAddR_inf_left (b X2 Y2 Z2 : R) :
    rcbAddR b 0 1 0 X2 Y2 Z2 = (X2 * Y2, Y2 * Y2, Z2 * Y2) := by
  unfold rcbAddR
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

theorem rcbDblR_inf (b : R) : rcbDblR b 0 1 0 = (0, 1, 0) := by
  unfold rcbDblR
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

theorem rcbAddR_neg_affine (b x y : R) :
    let (X3, _, Z3) := rcbAddR b x y 1 x (-y) 1
    X3 = 0 ∧ Z3 = 0 := by
  unfold rcbAddR; dsimp only
  refine ⟨?_, ?_⟩ <;> grind

theorem rcbAddR_self_eq_dbl (b X Y Z : R) (hc : onCurveR b X Y Z) :
    rcbAddR b X Y Z X Y Z = rcbDblR b X Y Z := by
  unfold rcbAddR rcbDblR onCurveR at *
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

/-- Universal RCB Algorithm 6 affine doubling equivalence and curve closure. -/
theorem rcbDblR_affine_matches (b x y inv2y : R)
    (hc : y * y = x * x * x - 3 * x + b)
    (hi : 2 * y * inv2y = 1) :
    let lam := (3 * x * x - 3) * inv2y
    let x3 := lam * lam - 2 * x
    let y3 := lam * (x - x3) - y
    let (X3, Y3, Z3) := rcbDblR b x y 1
    Z3 = 8 * y * y * y ∧
    Z3 * (inv2y * inv2y * inv2y) = 1 ∧
    X3 = x3 * Z3 ∧
    Y3 = y3 * Z3 ∧
    y3 * y3 = x3 * x3 * x3 - 3 * x3 + b := by
  unfold rcbDblR; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Universal RCB Algorithm 4 distinct-x affine addition equivalence and curve closure. -/
theorem rcbAddR_affine_matches (b x1 y1 x2 y2 invDx : R)
    (hc1 : y1 * y1 = x1 * x1 * x1 - 3 * x1 + b)
    (hc2 : y2 * y2 = x2 * x2 * x2 - 3 * x2 + b)
    (hi : (x2 - x1) * invDx = 1) :
    let lam := (y2 - y1) * invDx
    let x3 := lam * lam - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    let (X3, Y3, Z3) := rcbAddR b x1 y1 1 x2 y2 1
    X3 = x3 * Z3 ∧
    Y3 = y3 * Z3 ∧
    y3 * y3 = x3 * x3 * x3 - 3 * x3 + b := by
  unfold rcbAddR; dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- Curve closure for `rcbDblR` at `y = 0` (`y^2 = 0 = x^3 - 3x + b`): outputs `(0, Y3, 0)` which lies on E. -/
theorem rcbDblR_affine_y0 (b x : R) (hc : 0 = x * x * x - 3 * x + b) :
    let (X3, _, Z3) := rcbDblR b x 0 1
    X3 = 0 ∧ Z3 = 0 := by
  unfold rcbDblR; dsimp only
  refine ⟨?_, ?_⟩ <;> grind

/-- Curve closure transfers from affine equation to any scaled projective triple `(x3 * Z3, y3 * Z3, Z3)`. -/
theorem onCurveR_of_scaled (b x3 y3 Z3 : R) (hc : y3 * y3 = x3 * x3 * x3 - 3 * x3 + b) :
    onCurveR b (x3 * Z3) (y3 * Z3) Z3 := by
  unfold onCurveR; grind

/-- Scaling a point on E preserves `onCurveR`. -/
theorem onCurveR_scale (b s X Y Z : R) (hc : onCurveR b X Y Z) :
    onCurveR b (s * X) (s * Y) (s * Z) := by
  unfold onCurveR at *; grind

/-- Any point of the form `(0, Y, 0)` lies on `E`. -/
theorem onCurveR_inf (b Y : R) : onCurveR b 0 Y 0 := by
  unfold onCurveR; grind

private theorem cr_mul_zero (a : R) : a * 0 = 0 := by grind
private theorem cr_zero_mul (a : R) : 0 * a = 0 := by grind
private theorem cr_mul_one (a : R) : a * 1 = a := by grind
private theorem cr_one_mul (a : R) : 1 * a = a := by grind
private theorem cr_eq_of_sub_zero (a b : R) (h : a - b = 0) : a = b := by grind
private theorem cr_neg_of_add_zero (a b : R) (h : a + b = 0) : a = -b := by grind
private theorem cr_onCurveR_z0 (b X Y : R) (hc : onCurveR b X Y 0) : X * (X * X) = 0 := by
  unfold onCurveR at hc; grind
private theorem cr_mul_inv_left (z zi x : R) (h : z * zi = 1) : x = z * (x * zi) := by grind
private theorem cr_onCurveR_affine (b X Y Z zi : R) (hc : onCurveR b X Y Z) (h : Z * zi = 1) :
    (Y * zi) * (Y * zi) = (X * zi) * (X * zi) * (X * zi) - 3 * (X * zi) + b := by
  unfold onCurveR at hc; grind
private theorem cr_onCurveR_of_aff (b x y : R) (h : y * y = x * x * x - 3 * x + b) :
    onCurveR b x y 1 := by
  unfold onCurveR; grind
private theorem cr_zero_of_aff_y0 (b x : R) (h : 0 * 0 = x * x * x - 3 * x + b) :
    (0 : R) = x * x * x - 3 * x + b := by grind
private theorem cr_y_sq_diff (b x y1 y2 : R)
    (h1 : y1 * y1 = x * x * x - 3 * x + b) (h2 : y2 * y2 = x * x * x - 3 * x + b) :
    (y2 - y1) * (y2 + y1) = 0 := by grind
private theorem cr_rcbDblR_inf_scaled (b Y : R) :
    rcbDblR b 0 Y 0 = (0, Y * Y * Y * Y, 0) := by
  unfold rcbDblR; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
private theorem cr_rcbAddR_inf_left_scaled (b Ya X2 Y2 Z2 : R) :
    rcbAddR b 0 Ya 0 X2 Y2 Z2 =
    ((Ya * Ya * Y2) * X2, (Ya * Ya * Y2) * Y2, (Ya * Ya * Y2) * Z2) := by
  unfold rcbAddR; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind
private theorem cr_projEq_trans_aux (ax az bx bz cx cz : R)
    (h1 : ax * bz = bx * az) (h2 : bx * cz = cx * bz) :
    bz * (ax * cz - cx * az) = 0 := by grind
private theorem cr_scale_from_cross (ax az bx bz azi : R)
    (hinv : az * azi = 1) (hcross : ax * bz = bx * az) :
    bx = (bz * azi) * ax := by grind
private theorem cr_scale_z (az bz azi : R) (hinv : az * azi = 1) :
    bz = (bz * azi) * az := by grind
private theorem cr_scale_cross (s x z : R) : x * (s * z) = (s * x) * z := by grind
private theorem cr_inf_left_cross (x y z : R) : (x * y) * z = x * (z * y) := by grind
private theorem cr_aff_lam_dbl (x inv2y : R) :
    (3 * (x * x) - 3) * inv2y = (3 * x * x - 3) * inv2y := by grind
private theorem cr_aff_x3_dbl (lam x : R) :
    lam * lam - x - x = lam * lam - 2 * x := by grind
private theorem cr_cancel_inv (a z zi : R) (h : z * zi = 1) : (a * z) * zi = a := by grind
private theorem cr_rcbDblR_affine_y0' (b x : R) (hc : 0 = x * x * x - 3 * x + b) :
    (rcbDblR b x 0 1).1 = 0 ∧ (rcbDblR b x 0 1).2.2 = 0 :=
  rcbDblR_affine_y0 b x hc
private theorem cr_rcbAddR_neg_affine' (b x y : R) :
    (rcbAddR b x y 1 x (-y) 1).1 = 0 ∧ (rcbAddR b x y 1 x (-y) 1).2.2 = 0 :=
  rcbAddR_neg_affine b x y
private theorem cr_rcbDblR_affine_matches' (b x y inv2y : R)
    (hc : y * y = x * x * x - 3 * x + b)
    (hi : 2 * y * inv2y = 1) :
    let lam := (3 * x * x - 3) * inv2y
    let x3 := lam * lam - 2 * x
    let y3 := lam * (x - x3) - y
    (rcbDblR b x y 1).2.2 = 8 * y * y * y ∧
    (rcbDblR b x y 1).2.2 * (inv2y * inv2y * inv2y) = 1 ∧
    (rcbDblR b x y 1).1 = x3 * (rcbDblR b x y 1).2.2 ∧
    (rcbDblR b x y 1).2.1 = y3 * (rcbDblR b x y 1).2.2 ∧
    y3 * y3 = x3 * x3 * x3 - 3 * x3 + b :=
  rcbDblR_affine_matches b x y inv2y hc hi
private theorem cr_rcbAddR_affine_matches' (b x1 y1 x2 y2 invDx : R)
    (hc1 : y1 * y1 = x1 * x1 * x1 - 3 * x1 + b)
    (hc2 : y2 * y2 = x2 * x2 * x2 - 3 * x2 + b)
    (hi : (x2 - x1) * invDx = 1) :
    let lam := (y2 - y1) * invDx
    let x3 := lam * lam - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    (rcbAddR b x1 y1 1 x2 y2 1).1 = x3 * (rcbAddR b x1 y1 1 x2 y2 1).2.2 ∧
    (rcbAddR b x1 y1 1 x2 y2 1).2.1 = y3 * (rcbAddR b x1 y1 1 x2 y2 1).2.2 ∧
    y3 * y3 = x3 * x3 * x3 - 3 * x3 + b :=
  rcbAddR_affine_matches b x1 y1 x2 y2 invDx hc1 hc2 hi
private theorem cr_onCurveR_reassoc (b x y z : R) :
    (y * y * z = x * x * x - 3 * (x * (z * z)) + b * (z * z * z)) ↔ onCurveR b x y z := by
  unfold onCurveR; constructor <;> intro h <;> grind

private theorem cr_rcbDblR_of_witness (b x y lam inv2y x3 y3 : R)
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
  have ⟨_, hinv, hX, hY, hcc⟩ := cr_rcbDblR_affine_matches' b x y inv2y hc hi
  exact ⟨hinv, hX, hY, hcc⟩

end GenericRing

/-! ### Part 3: Bridging executable `ProjPoint` operations to `rcbAddR` / `rcbDblR` over `Fp` -/

private def bFp : Fp := toFp CURVE_B

private theorem toFp_rcbAdd (a b : ProjPoint) :
    (toFp (rcbAdd a b).x, toFp (rcbAdd a b).y, toFp (rcbAdd a b).z) =
    rcbAddR bFp (toFp a.x) (toFp a.y) (toFp a.z) (toFp b.x) (toFp b.y) (toFp b.z) := by
  unfold rcbAdd rcbAddR bFp
  dsimp only
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

private theorem toFp_rcbDbl (a : ProjPoint) :
    (toFp (rcbDbl a).x, toFp (rcbDbl a).y, toFp (rcbDbl a).z) =
    rcbDblR bFp (toFp a.x) (toFp a.y) (toFp a.z) := by
  unfold rcbDbl rcbDblR bFp
  dsimp only
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

private theorem toFp_rcbAddMixed (a : ProjPoint) (x2 y2 : Nat) :
    (toFp (rcbAddMixed a x2 y2).x, toFp (rcbAddMixed a x2 y2).y, toFp (rcbAddMixed a x2 y2).z) =
    rcbAddR bFp (toFp a.x) (toFp a.y) (toFp a.z) (toFp x2) (toFp y2) 1 := by
  unfold rcbAddMixed rcbAddR bFp
  dsimp only
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

/-- Theorem (Universal Alg 5 = Alg 4):
    For ALL `a : ProjPoint` and `x2 y2 : Nat`, `rcbAddMixed a x2 y2 = rcbAdd a ⟨x2, y2, 1⟩`. -/
theorem rcbAddMixed_eq_rcbAdd (a : ProjPoint) (x2 y2 : Nat) :
    rcbAddMixed a x2 y2 = rcbAdd a ⟨x2, y2, 1⟩ := by
  have h1 := toFp_rcbAddMixed a x2 y2
  have h2 := toFp_rcbAdd a ⟨x2, y2, 1⟩
  dsimp only at h2
  rw [toFp_one] at h2
  rw [← h2] at h1
  have hx := congrArg (fun t => t.1.val) h1
  have hy := congrArg (fun t => t.2.1.val) h1
  have hz := congrArg (fun t => t.2.2.val) h1
  dsimp only [toFp] at hx hy hz
  have hlt_m : (rcbAddMixed a x2 y2).x < P ∧ (rcbAddMixed a x2 y2).y < P ∧ (rcbAddMixed a x2 y2).z < P := by
    unfold rcbAddMixed fAdd fSub; exact ⟨Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos⟩
  have hlt_a : (rcbAdd a ⟨x2, y2, 1⟩).x < P ∧ (rcbAdd a ⟨x2, y2, 1⟩).y < P ∧ (rcbAdd a ⟨x2, y2, 1⟩).z < P := by
    unfold rcbAdd fAdd fSub; exact ⟨Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos⟩
  rw [Nat.mod_eq_of_lt hlt_m.1, Nat.mod_eq_of_lt hlt_a.1] at hx
  rw [Nat.mod_eq_of_lt hlt_m.2.1, Nat.mod_eq_of_lt hlt_a.2.1] at hy
  rw [Nat.mod_eq_of_lt hlt_m.2.2, Nat.mod_eq_of_lt hlt_a.2.2] at hz
  cases hm : rcbAddMixed a x2 y2
  cases ha : rcbAdd a ⟨x2, y2, 1⟩
  rw [hm, ha] at hx hy hz
  dsimp only at hx hy hz
  subst hx; subst hy; subst hz; rfl

theorem projOnCurve_iff_onCurveR (p : ProjPoint) :
    projOnCurve p = true ↔ onCurveR bFp (toFp p.x) (toFp p.y) (toFp p.z) := by
  unfold projOnCurve bFp
  dsimp only
  rw [beq_iff_eq]
  constructor
  · intro h
    have hfp := congrArg toFp h
    simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_ofNat_3] at hfp
    exact (cr_onCurveR_reassoc (toFp CURVE_B) (toFp p.x) (toFp p.y) (toFp p.z)).mp hfp
  · intro h
    have h1 : toFp (fMul (fMul p.y p.y) p.z) =
        toFp (fAdd (fSub (fMul (fMul p.x p.x) p.x) (fMul 3 (fMul p.x (fMul p.z p.z))))
                   (fMul CURVE_B (fMul (fMul p.z p.z) p.z))) := by
      simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_ofNat_3]
      exact (cr_onCurveR_reassoc (toFp CURVE_B) (toFp p.x) (toFp p.y) (toFp p.z)).mpr h
    have hv := congrArg Fin.val h1
    dsimp only [toFp] at hv
    have hl1 : fMul (fMul p.y p.y) p.z < P := Nat.mod_lt _ P_pos
    have hl2 : fAdd (fSub (fMul (fMul p.x p.x) p.x) (fMul 3 (fMul p.x (fMul p.z p.z))))
                    (fMul CURVE_B (fMul (fMul p.z p.z) p.z)) < P := Nat.mod_lt _ P_pos
    rw [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hv
    exact hv

theorem onCurve_implies_onCurveR (x y : Nat) (h : onCurve x y = true) :
    toFp y * toFp y = toFp x * toFp x * toFp x - 3 * toFp x + bFp := by
  unfold onCurve at h
  have h1 : fMul y y = fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B := by
    have : (fMul y y == fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B) = true := by
      cases hh : (fMul y y == fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B)
      · simp [hh] at h
      · rfl
    exact beq_iff_eq.mp this
  have hfp := congrArg toFp h1
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_ofNat_3] at hfp
  unfold bFp; exact hfp

/-- Theorem (Universal Alg 4 Self-Add = Alg 6 Doubling):
    For EVERY projective point `p` on NIST P-521, `rcbAdd p p = rcbDbl p`. -/
theorem rcbAdd_self_eq_rcbDbl (p : ProjPoint) (hp : projOnCurve p = true) :
    rcbAdd p p = rcbDbl p := by
  have hc := (projOnCurve_iff_onCurveR p).mp hp
  have heq := rcbAddR_self_eq_dbl bFp (toFp p.x) (toFp p.y) (toFp p.z) hc
  rw [← toFp_rcbAdd p p, ← toFp_rcbDbl p] at heq
  have hx := congrArg (fun t => t.1.val) heq
  have hy := congrArg (fun t => t.2.1.val) heq
  have hz := congrArg (fun t => t.2.2.val) heq
  dsimp only [toFp] at hx hy hz
  have hlt_a : (rcbAdd p p).x < P ∧ (rcbAdd p p).y < P ∧ (rcbAdd p p).z < P := by
    unfold rcbAdd fAdd fSub; exact ⟨Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos⟩
  have hlt_d : (rcbDbl p).x < P ∧ (rcbDbl p).y < P ∧ (rcbDbl p).z < P := by
    unfold rcbDbl fAdd fSub; exact ⟨Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos⟩
  rw [Nat.mod_eq_of_lt hlt_a.1, Nat.mod_eq_of_lt hlt_d.1] at hx
  rw [Nat.mod_eq_of_lt hlt_a.2.1, Nat.mod_eq_of_lt hlt_d.2.1] at hy
  rw [Nat.mod_eq_of_lt hlt_a.2.2, Nat.mod_eq_of_lt hlt_d.2.2] at hz
  cases ha : rcbAdd p p
  cases hd : rcbDbl p
  rw [ha, hd] at hx hy hz
  dsimp only at hx hy hz
  subst hx; subst hy; subst hz; rfl

/-- Helper: decompose any projective point on E as either `(0, Y, 0)` (infinity)
    or `Z * (x, y, 1)` (affine on E). -/
private theorem proj_onCurve_cases (X Y Z : Fp) (hc : onCurveR bFp X Y Z) :
    (Z = 0 ∧ X = 0) ∨
    (∃ (x y : Fp), Z ≠ 0 ∧ X = Z * x ∧ Y = Z * y ∧
      y * y = x * x * x - 3 * x + bFp) := by
  by_cases hZ : Z = 0
  · left
    refine ⟨hZ, ?_⟩
    subst hZ
    have hx3 : X * (X * X) = 0 := cr_onCurveR_z0 bFp X Y hc
    rcases Fp_mul_eq_zero X (X * X) hx3 with hx | hx2
    · exact hx
    · rcases Fp_mul_eq_zero X X hx2 with hx | hx <;> exact hx
  · right
    let zi := toFp (feInvNat Z.val)
    have hzi : Z * zi = 1 := Fp_mul_inv Z hZ
    exact ⟨X * zi, Y * zi, hZ, cr_mul_inv_left Z zi X hzi, cr_mul_inv_left Z zi Y hzi,
           cr_onCurveR_affine bFp X Y Z zi hc hzi⟩

/-- Theorem (Universal Curve Closure for RCB Algorithm 6):
    For EVERY projective point `p` on NIST P-521, `rcbDbl p` lies on NIST P-521. -/
theorem rcbDbl_onCurve (p : ProjPoint) (hp : projOnCurve p = true) :
    projOnCurve (rcbDbl p) = true := by
  rw [projOnCurve_iff_onCurveR] at hp ⊢
  have hfp := toFp_rcbDbl p
  have hx := congrArg Prod.fst hfp
  have hy := congrArg (fun t => t.2.1) hfp
  have hz := congrArg (fun t => t.2.2) hfp
  dsimp only at hx hy hz
  rw [hx, hy, hz]
  rcases proj_onCurve_cases (toFp p.x) (toFp p.y) (toFp p.z) hp with ⟨hZ, hX⟩ | ⟨x, y, hZ, hX, hY, haff⟩
  · rw [hX, hZ, cr_rcbDblR_inf_scaled]
    exact onCurveR_inf bFp _
  · have hhom := rcbDblR_homog bFp (toFp p.z) x y 1
    dsimp only at hhom
    have hpt : rcbDblR bFp (toFp p.x) (toFp p.y) (toFp p.z) =
        let (X3, Y3, Z3) := rcbDblR bFp x y 1
        (toFp p.z * toFp p.z * toFp p.z * toFp p.z * X3,
         toFp p.z * toFp p.z * toFp p.z * toFp p.z * Y3,
         toFp p.z * toFp p.z * toFp p.z * toFp p.z * Z3) := by
      rw [hX, hY]
      calc rcbDblR bFp (toFp p.z * x) (toFp p.z * y) (toFp p.z)
          = rcbDblR bFp (toFp p.z * x) (toFp p.z * y) (toFp p.z * 1) := by rw [cr_mul_one]
        _ = _ := hhom
    rw [hpt]
    apply onCurveR_scale
    by_cases hy0 : y = 0
    · subst hy0
      have h0 : (0 : Fp) = x * x * x - 3 * x + bFp := cr_zero_of_aff_y0 bFp x haff
      have ⟨hX3, hZ3⟩ := cr_rcbDblR_affine_y0' bFp x h0
      rw [hX3, hZ3]; exact onCurveR_inf bFp _
    · have h2y_nz : (2 : Fp) * y ≠ 0 := by
        intro h0
        rcases Fp_mul_eq_zero 2 y h0 with h2 | hy
        · have hv : (2 : Nat) % P = 0 := congrArg Fin.val h2
          unfold P at hv; omega
        · exact hy0 hy
      let inv2y := toFp (feInvNat ((2 : Fp) * y).val)
      have hi : 2 * y * inv2y = 1 := Fp_mul_inv (2 * y) h2y_nz
      have ⟨_, _, hX3, hY3, hc3⟩ := cr_rcbDblR_affine_matches' bFp x y inv2y haff hi
      rw [hX3, hY3]
      exact onCurveR_of_scaled bFp _ _ _ hc3

/-- Theorem (Universal Curve Closure for RCB Algorithm 4):
    For EVERY pair of projective points `a, b` on NIST P-521, `rcbAdd a b` lies on NIST P-521. -/
theorem rcbAdd_onCurve (a b : ProjPoint)
    (ha : projOnCurve a = true) (hb : projOnCurve b = true) :
    projOnCurve (rcbAdd a b) = true := by
  rw [projOnCurve_iff_onCurveR] at ha hb ⊢
  have hfp := toFp_rcbAdd a b
  have hx := congrArg Prod.fst hfp
  have hy := congrArg (fun t => t.2.1) hfp
  have hz := congrArg (fun t => t.2.2) hfp
  dsimp only at hx hy hz
  rw [hx, hy, hz]
  rcases proj_onCurve_cases (toFp a.x) (toFp a.y) (toFp a.z) ha with ⟨hZa, hXa⟩ | ⟨x1, y1, hZa, hXa, hYa, hca⟩
  · rw [hXa, hZa, cr_rcbAddR_inf_left_scaled]
    exact onCurveR_scale bFp _ _ _ _ hb
  · rcases proj_onCurve_cases (toFp b.x) (toFp b.y) (toFp b.z) hb with ⟨hZb, hXb⟩ | ⟨x2, y2, hZb, hXb, hYb, hcb⟩
    · rw [rcbAddR_comm, hXb, hZb, cr_rcbAddR_inf_left_scaled]
      exact onCurveR_scale bFp _ _ _ _ ha
    · have hhom := rcbAddR_homog bFp (toFp a.z) (toFp b.z) x1 y1 1 x2 y2 1
      dsimp only at hhom
      have hpt : rcbAddR bFp (toFp a.x) (toFp a.y) (toFp a.z) (toFp b.x) (toFp b.y) (toFp b.z) =
          let (X3, Y3, Z3) := rcbAddR bFp x1 y1 1 x2 y2 1
          (toFp a.z * toFp a.z * toFp b.z * toFp b.z * X3,
           toFp a.z * toFp a.z * toFp b.z * toFp b.z * Y3,
           toFp a.z * toFp a.z * toFp b.z * toFp b.z * Z3) := by
        rw [hXa, hYa, hXb, hYb]
        calc rcbAddR bFp (toFp a.z * x1) (toFp a.z * y1) (toFp a.z) (toFp b.z * x2) (toFp b.z * y2) (toFp b.z)
            = rcbAddR bFp (toFp a.z * x1) (toFp a.z * y1) (toFp a.z * 1) (toFp b.z * x2) (toFp b.z * y2) (toFp b.z * 1) := by
              rw [cr_mul_one, cr_mul_one]
          _ = _ := hhom
      rw [hpt]
      apply onCurveR_scale
      by_cases hdx : x2 - x1 = 0
      · have hx_eq : x2 = x1 := cr_eq_of_sub_zero x2 x1 hdx
        rw [hx_eq] at hcb ⊢
        have hy_sq : (y2 - y1) * (y2 + y1) = 0 := cr_y_sq_diff bFp x1 y1 y2 hca hcb
        rcases Fp_mul_eq_zero (y2 - y1) (y2 + y1) hy_sq with hsame | hneg
        · have hy_eq : y2 = y1 := cr_eq_of_sub_zero y2 y1 hsame
          rw [hy_eq]
          have hc1 : onCurveR bFp x1 y1 1 := cr_onCurveR_of_aff bFp x1 y1 hca
          rw [rcbAddR_self_eq_dbl bFp x1 y1 1 hc1]
          by_cases hy0 : y1 = 0
          · rw [hy0] at hca ⊢
            have h0 : (0 : Fp) = x1 * x1 * x1 - 3 * x1 + bFp := cr_zero_of_aff_y0 bFp x1 hca
            have ⟨hX3, hZ3⟩ := cr_rcbDblR_affine_y0' bFp x1 h0
            rw [hX3, hZ3]; exact onCurveR_inf bFp _
          · have h2y_nz : (2 : Fp) * y1 ≠ 0 := by
              intro h0
              rcases Fp_mul_eq_zero 2 y1 h0 with h2 | hy
              · have hv : (2 : Nat) % P = 0 := congrArg Fin.val h2
                unfold P at hv; omega
              · exact hy0 hy
            let inv2y := toFp (feInvNat ((2 : Fp) * y1).val)
            have hi : 2 * y1 * inv2y = 1 := Fp_mul_inv (2 * y1) h2y_nz
            have ⟨_, _, hX3, hY3, hc3⟩ := cr_rcbDblR_affine_matches' bFp x1 y1 inv2y hca hi
            rw [hX3, hY3]; exact onCurveR_of_scaled bFp _ _ _ hc3
        · have hy_neg : y2 = -y1 := cr_neg_of_add_zero y2 y1 hneg
          rw [hy_neg]
          have ⟨hX3, hZ3⟩ := cr_rcbAddR_neg_affine' bFp x1 y1
          rw [hX3, hZ3]; exact onCurveR_inf bFp _
      · let invDx := toFp (feInvNat (x2 - x1).val)
        have hi : (x2 - x1) * invDx = 1 := Fp_mul_inv (x2 - x1) hdx
        have ⟨hX3, hY3, hc3⟩ := cr_rcbAddR_affine_matches' bFp x1 y1 x2 y2 invDx hca hcb hi
        rw [hX3, hY3]; exact onCurveR_of_scaled bFp _ _ _ hc3

/-- Theorem (Universal Curve Closure for RCB Algorithm 5 Mixed Addition): -/
theorem rcbAddMixed_onCurve (a : ProjPoint) (x2 y2 : Nat)
    (ha : projOnCurve a = true) (hb : onCurve x2 y2 = true) :
    projOnCurve (rcbAddMixed a x2 y2) = true := by
  rw [rcbAddMixed_eq_rcbAdd]
  apply rcbAdd_onCurve a ⟨x2, y2, 1⟩ ha
  rw [projOnCurve_iff_onCurveR]
  have hc := onCurve_implies_onCurveR x2 y2 hb
  dsimp only; rw [toFp_one]
  exact cr_onCurveR_of_aff bFp (toFp x2) (toFp y2) hc

/-! ### Part 4: Universal `projEq` invariance, identity/inverse laws, and affine group-law matching -/

theorem projEq_iff_Fp (a b : ProjPoint) :
    projEq a b = true ↔
    (toFp a.z = 0 ∧ toFp b.z = 0) ∨
    (toFp a.z ≠ 0 ∧ toFp b.z ≠ 0 ∧
     toFp a.x * toFp b.z = toFp b.x * toFp a.z ∧
     toFp a.y * toFp b.z = toFp b.y * toFp a.z) := by
  unfold projEq
  have hz0 : ∀ p : ProjPoint, (p.z % P == 0) = true ↔ toFp p.z = 0 := by
    intro p; rw [beq_iff_eq]; constructor
    · intro h; apply Fin.ext; exact h
    · intro h; exact congrArg Fin.val h
  have hznz : ∀ p : ProjPoint, (p.z % P != 0) = true ↔ toFp p.z ≠ 0 := by
    intro p; simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h he; exact h (congrArg Fin.val he)
    · intro h he; exact h (Fin.ext he)
  have hfeq : ∀ u v w t : Nat, (fMul u v == fMul w t) = true ↔ toFp u * toFp v = toFp w * toFp t := by
    intro u v w t; rw [beq_iff_eq]
    constructor
    · intro h; rw [← toFp_fMul, ← toFp_fMul, h]
    · intro h
      have h1 : toFp (fMul u v) = toFp (fMul w t) := by rw [toFp_fMul, toFp_fMul, h]
      have hv := congrArg Fin.val h1
      dsimp only [toFp] at hv
      have hl1 : fMul u v < P := Nat.mod_lt _ P_pos
      have hl2 : fMul w t < P := Nat.mod_lt _ P_pos
      rw [Nat.mod_eq_of_lt hl1, Nat.mod_eq_of_lt hl2] at hv
      exact hv
  simp only [Bool.or_eq_true, Bool.and_eq_true, hz0, hznz, hfeq]
  constructor
  · intro h
    rcases h with h1 | ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨ha, hb, hx, hy⟩
  · intro h
    rcases h with h1 | ⟨ha, hb, hx, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩

theorem projEq_trans (a b c : ProjPoint) (hab : projEq a b = true) (hbc : projEq b c = true) :
    projEq a c = true := by
  rw [projEq_iff_Fp] at hab hbc ⊢
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb, hax, hay⟩
  · rcases hbc with ⟨_, hc⟩ | ⟨hbnz, _, _, _⟩
    · exact Or.inl ⟨ha, hc⟩
    · exact absurd hb hbnz
  · rcases hbc with ⟨hb0, _⟩ | ⟨_, hc, hbx, hby⟩
    · exact absurd hb0 hb
    · right
      refine ⟨ha, hc, ?_, ?_⟩
      · have h0 := cr_projEq_trans_aux (toFp a.x) (toFp a.z) (toFp b.x) (toFp b.z) (toFp c.x) (toFp c.z) hax hbx
        rcases Fp_mul_eq_zero _ _ h0 with hbz0 | hd
        · exact absurd hbz0 hb
        · exact cr_eq_of_sub_zero _ _ hd
      · have h0 := cr_projEq_trans_aux (toFp a.y) (toFp a.z) (toFp b.y) (toFp b.z) (toFp c.y) (toFp c.z) hay hby
        rcases Fp_mul_eq_zero _ _ h0 with hbz0 | hd
        · exact absurd hbz0 hb
        · exact cr_eq_of_sub_zero _ _ hd

/-- Theorem (Universal Projective Invariance of RCB Doubling):
    If `a` and `b` are equivalent projective points on E, then `rcbDbl a` and `rcbDbl b` are equivalent. -/
theorem rcbDbl_respects_projEq (a b : ProjPoint)
    (ha : projOnCurve a = true) (hb : projOnCurve b = true) (heq : projEq a b = true) :
    projEq (rcbDbl a) (rcbDbl b) = true := by
  rw [projOnCurve_iff_onCurveR] at ha hb
  rw [projEq_iff_Fp] at heq ⊢
  have hda := toFp_rcbDbl a
  have hdb := toFp_rcbDbl b
  have hax := congrArg Prod.fst hda; have hay := congrArg (fun t => t.2.1) hda; have haz := congrArg (fun t => t.2.2) hda
  have hbx := congrArg Prod.fst hdb; have hby := congrArg (fun t => t.2.1) hdb; have hbz := congrArg (fun t => t.2.2) hdb
  dsimp only at hax hay haz hbx hby hbz
  rw [hax, hay, haz, hbx, hby, hbz]
  rcases heq with ⟨hZa, hZb⟩ | ⟨hZa, hZb, hx, hy⟩
  · left
    rcases proj_onCurve_cases (toFp a.x) (toFp a.y) (toFp a.z) ha with ⟨_, hXa⟩ | ⟨_, _, hne, _, _, _⟩
    · rcases proj_onCurve_cases (toFp b.x) (toFp b.y) (toFp b.z) hb with ⟨_, hXb⟩ | ⟨_, _, hne, _, _, _⟩
      · rw [hXa, hZa, hXb, hZb, cr_rcbDblR_inf_scaled, cr_rcbDblR_inf_scaled]
        exact ⟨rfl, rfl⟩
      · exact absurd hZb hne
    · exact absurd hZa hne
  · let s : Fp := toFp b.z * toFp (feInvNat (toFp a.z).val)
    have hs_nz : s ≠ 0 := by
      intro hs0
      rcases Fp_mul_eq_zero _ _ hs0 with hzb | hinv
      · exact hZb hzb
      · have h1 := Fp_mul_inv (toFp a.z) hZa
        rw [hinv, cr_mul_zero] at h1
        have hv : (0 : Nat) = 1 % P := congrArg Fin.val h1
        unfold P at hv; omega
    have hinv_a : toFp a.z * toFp (feInvNat (toFp a.z).val) = 1 := Fp_mul_inv (toFp a.z) hZa
    have hbx_eq : toFp b.x = s * toFp a.x := cr_scale_from_cross _ _ _ _ _ hinv_a hx
    have hby_eq : toFp b.y = s * toFp a.y := cr_scale_from_cross _ _ _ _ _ hinv_a hy
    have hbz_eq : toFp b.z = s * toFp a.z := cr_scale_z _ _ _ hinv_a
    have hhom := rcbDblR_homog bFp s (toFp a.x) (toFp a.y) (toFp a.z)
    dsimp only at hhom
    rw [hbx_eq, hby_eq, hbz_eq, hhom]
    dsimp only
    have hs4_nz : s * s * s * s ≠ 0 := by
      intro h0
      rcases Fp_mul_eq_zero (s * s * s) s h0 with h3 | hs
      · rcases Fp_mul_eq_zero (s * s) s h3 with h2 | hs
        · rcases Fp_mul_eq_zero s s h2 with hs | hs <;> exact hs_nz hs
        · exact hs_nz hs
      · exact hs_nz hs
    by_cases hz3 : (rcbDblR bFp (toFp a.x) (toFp a.y) (toFp a.z)).2.2 = 0
    · left; rw [hz3, cr_mul_zero]; exact ⟨rfl, rfl⟩
    · right
      refine ⟨hz3, ?_, cr_scale_cross _ _ _, cr_scale_cross _ _ _⟩
      intro h0
      rcases Fp_mul_eq_zero _ _ h0 with h4 | hz'
      · exact hs4_nz h4
      · exact hz3 hz'

/-- Theorem (Universal Identity Laws for RCB Algorithm 4): -/
theorem rcbAdd_inf_left (p : ProjPoint) (hy : p.y % P ≠ 0) :
    projEq (rcbAdd projInf p) p = true := by
  rw [projEq_iff_Fp]
  have hfp := toFp_rcbAdd projInf p
  unfold projInf at hfp ⊢
  dsimp only at hfp
  rw [toFp_zero, toFp_one, rcbAddR_inf_left] at hfp
  have hx := congrArg Prod.fst hfp; have hy' := congrArg (fun t => t.2.1) hfp; have hz := congrArg (fun t => t.2.2) hfp
  dsimp only at hx hy' hz
  rw [hx, hy', hz]
  have hyFp : toFp p.y ≠ 0 := fun h => hy (congrArg Fin.val h)
  by_cases hzp : toFp p.z = 0
  · left; rw [hzp, cr_zero_mul]; exact ⟨rfl, rfl⟩
  · right
    refine ⟨?_, hzp, cr_inf_left_cross _ _ _, cr_inf_left_cross _ _ _⟩
    intro h0
    rcases Fp_mul_eq_zero _ _ h0 with hz0 | hy0
    · exact hzp hz0
    · exact hyFp hy0

theorem rcbAdd_inf_right (p : ProjPoint) (hy : p.y % P ≠ 0) :
    projEq (rcbAdd p projInf) p = true := by
  have hcomm : rcbAdd p projInf = rcbAdd projInf p := by
    have h1 := toFp_rcbAdd p projInf
    have h2 := toFp_rcbAdd projInf p
    rw [rcbAddR_comm] at h1
    rw [← h2] at h1
    have hx := congrArg (fun t => t.1.val) h1
    have hy' := congrArg (fun t => t.2.1.val) h1
    have hz := congrArg (fun t => t.2.2.val) h1
    dsimp only [toFp] at hx hy' hz
    have hlt1 : (rcbAdd p projInf).x < P ∧ (rcbAdd p projInf).y < P ∧ (rcbAdd p projInf).z < P := by
      unfold rcbAdd fAdd fSub; exact ⟨Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos⟩
    have hlt2 : (rcbAdd projInf p).x < P ∧ (rcbAdd projInf p).y < P ∧ (rcbAdd projInf p).z < P := by
      unfold rcbAdd fAdd fSub; exact ⟨Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos, Nat.mod_lt _ P_pos⟩
    rw [Nat.mod_eq_of_lt hlt1.1, Nat.mod_eq_of_lt hlt2.1] at hx
    rw [Nat.mod_eq_of_lt hlt1.2.1, Nat.mod_eq_of_lt hlt2.2.1] at hy'
    rw [Nat.mod_eq_of_lt hlt1.2.2, Nat.mod_eq_of_lt hlt2.2.2] at hz
    cases ha : rcbAdd p projInf
    cases hb : rcbAdd projInf p
    rw [ha, hb] at hx hy' hz
    dsimp only at hx hy' hz
    subst hx; subst hy'; subst hz; rfl
  rw [hcomm]; exact rcbAdd_inf_left p hy

/-- Theorem (Universal Inverse Law for RCB Algorithm 4): -/
theorem rcbAdd_neg_eq_inf (x y : Nat) :
    projEq (rcbAdd ⟨x, y, 1⟩ ⟨x, fNeg y, 1⟩) projInf = true := by
  rw [projEq_iff_Fp]
  left
  have hfp := toFp_rcbAdd ⟨x, y, 1⟩ ⟨x, fNeg y, 1⟩
  dsimp only at hfp
  rw [toFp_one, toFp_fNeg] at hfp
  have hz := congrArg (fun t => t.2.2) hfp
  dsimp only at hz
  have ⟨_, hz0⟩ := cr_rcbAddR_neg_affine' bFp (toFp x) (toFp y)
  rw [hz, hz0]
  exact ⟨rfl, toFp_zero⟩

/-- Theorem (Universal Affine Group-Law Matching for RCB Doubling):
    For ALL `(x, y)` on NIST P-521 with `y ≠ 0`, `projToAff (rcbDbl ⟨x, y, 1⟩) = affAdd (.pt x y) (.pt x y)`. -/
theorem rcbDbl_matches_affAdd (x y : Nat) (hc : onCurve x y = true) (hy0 : y ≠ 0) :
    projToAff (rcbDbl ⟨x, y, 1⟩) = affAdd (.pt x y) (.pt x y) := by
  have hca := onCurve_implies_onCurveR x y hc
  have ⟨hxlt, hylt⟩ : x < P ∧ y < P := by
    unfold onCurve at hc
    have h1 : decide (x < P) = true := by
      cases hh : decide (x < P) <;> simp [hh] at hc ⊢
    have h2 : decide (y < P) = true := by
      cases hh : decide (y < P) <;> simp [hh] at hc ⊢
    exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩
  have hyFp : toFp y ≠ 0 := by
    intro h; have hv := congrArg Fin.val h; dsimp only [toFp] at hv
    rw [Nat.mod_eq_of_lt hylt] at hv; exact hy0 hv
  have h2y_nz : (2 : Fp) * toFp y ≠ 0 := by
    intro h0
    rcases Fp_mul_eq_zero 2 (toFp y) h0 with h2 | hy
    · have hv : (2 : Nat) % P = 0 := congrArg Fin.val h2; unfold P at hv; omega
    · exact hyFp hy
  have h2y_val : ((2 : Fp) * toFp y).val = fMul 2 y := by
    rw [← toFp_ofNat_2, ← toFp_fMul]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ P_pos)
  let inv2y := toFp (feInvNat (fMul 2 y))
  have hi : 2 * toFp y * inv2y = 1 := by
    have h := Fp_mul_inv (2 * toFp y) h2y_nz
    rwa [h2y_val] at h
  have ⟨hZ3_eq, hZ3_inv, hX3_eq, hY3_eq, _⟩ := cr_rcbDblR_affine_matches' bFp (toFp x) (toFp y) inv2y hca hi
  have hfp := toFp_rcbDbl ⟨x, y, 1⟩
  dsimp only at hfp; rw [toFp_one] at hfp
  have hdx := congrArg Prod.fst hfp; have hdy := congrArg (fun t => t.2.1) hfp; have hdz := congrArg (fun t => t.2.2) hfp
  dsimp only at hdx hdy hdz
  have hZ3_nz : toFp (rcbDbl ⟨x, y, 1⟩).z ≠ 0 := by
    intro hz0
    rw [hdz] at hz0
    rw [hz0, cr_zero_mul] at hZ3_inv
    have hv : (0 : Nat) = 1 % P := congrArg Fin.val hZ3_inv
    unfold P at hv; omega
  have hZ3_mod_nz : (rcbDbl ⟨x, y, 1⟩).z % P ≠ 0 := fun h => hZ3_nz (Fin.ext h)
  have h2y_mod_nz : (y + y) % P ≠ 0 := by
    have h2eq : (y + y) % P = fMul 2 y := by unfold fMul; congr 1; omega
    rw [h2eq]
    intro h0; exact h2y_nz (Fin.ext (by rw [h2y_val]; exact h0))
  unfold projToAff affAdd
  simp only [Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt, beq_self_eq_true, ↓reduceIte,
             beq_false_of_ne hZ3_mod_nz, beq_false_of_ne h2y_mod_nz, Bool.false_eq_true]
  have hzi : toFp (rcbDbl ⟨x, y, 1⟩).z * toFp (feInvNat (rcbDbl ⟨x, y, 1⟩).z) = 1 := by
    have h := Fp_mul_inv (toFp (rcbDbl ⟨x, y, 1⟩).z) hZ3_nz
    dsimp only [toFp] at h
    have hmod : feInvNat ((rcbDbl ⟨x, y, 1⟩).z % P) = feInvNat (rcbDbl ⟨x, y, 1⟩).z := by
      unfold feInvNat; rw [Nat.mod_mod]
    rw [hmod] at h
    exact h
  have hlam : toFp (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y))) =
      (3 * toFp x * toFp x - 3) * inv2y := by
    simp only [toFp_fMul, toFp_fSub, toFp_ofNat_3, inv2y]
    exact cr_aff_lam_dbl (toFp x) inv2y
  have hx3 : toFp (fSub (fSub (fMul (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))
                                    (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))) x) x) =
      ((3 * toFp x * toFp x - 3) * inv2y) * ((3 * toFp x * toFp x - 3) * inv2y) - 2 * toFp x := by
    simp only [toFp_fSub, toFp_fMul, hlam]
    exact cr_aff_x3_dbl _ _
  have hy3 : toFp (fSub (fMul (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))
                              (fSub x (fSub (fSub (fMul (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))
                                                        (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))) x) x))) y) =
      ((3 * toFp x * toFp x - 3) * inv2y) *
      (toFp x - (((3 * toFp x * toFp x - 3) * inv2y) * ((3 * toFp x * toFp x - 3) * inv2y) - 2 * toFp x)) - toFp y := by
    simp only [toFp_fSub, toFp_fMul, hlam, hx3]
  have heqX : toFp (fMul (rcbDbl ⟨x, y, 1⟩).x (feInvNat (rcbDbl ⟨x, y, 1⟩).z)) =
      toFp (fSub (fSub (fMul (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))
                             (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))) x) x) := by
    rw [toFp_fMul, hdx, hX3_eq, ← hdz, hx3]
    exact cr_cancel_inv _ _ _ hzi
  have heqY : toFp (fMul (rcbDbl ⟨x, y, 1⟩).y (feInvNat (rcbDbl ⟨x, y, 1⟩).z)) =
      toFp (fSub (fMul (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))
                       (fSub x (fSub (fSub (fMul (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))
                                                 (fMul (fSub (fMul 3 (fMul x x)) 3) (feInvNat (fMul 2 y)))) x) x))) y) := by
    rw [toFp_fMul, hdy, hY3_eq, ← hdz, hy3]
    exact cr_cancel_inv _ _ _ hzi
  congr 1
  · exact toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) heqX
  · exact toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) heqY

/-- Theorem (Universal Affine Group-Law Matching for RCB Distinct-x Addition):
    For ALL `(x1, y1)` and `(x2, y2)` on NIST P-521 with `x1 ≠ x2` and `Z3 % P ≠ 0`,
    `projToAff (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩) = affAdd (.pt x1 y1) (.pt x2 y2)`. -/
theorem rcbAdd_matches_affAdd_distinct (x1 y1 x2 y2 : Nat)
    (hc1 : onCurve x1 y1 = true) (hc2 : onCurve x2 y2 = true)
    (hne : x1 ≠ x2) (hZ3 : (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z % P ≠ 0) :
    projToAff (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩) = affAdd (.pt x1 y1) (.pt x2 y2) := by
  have hca1 := onCurve_implies_onCurveR x1 y1 hc1
  have hca2 := onCurve_implies_onCurveR x2 y2 hc2
  have ⟨hx1lt, hy1lt⟩ : x1 < P ∧ y1 < P := by
    unfold onCurve at hc1
    exact ⟨of_decide_eq_true (by cases hh : decide (x1 < P) <;> simp [hh] at hc1 ⊢),
           of_decide_eq_true (by cases hh : decide (y1 < P) <;> simp [hh] at hc1 ⊢)⟩
  have ⟨hx2lt, hy2lt⟩ : x2 < P ∧ y2 < P := by
    unfold onCurve at hc2
    exact ⟨of_decide_eq_true (by cases hh : decide (x2 < P) <;> simp [hh] at hc2 ⊢),
           of_decide_eq_true (by cases hh : decide (y2 < P) <;> simp [hh] at hc2 ⊢)⟩
  have hdx_nz : toFp x2 - toFp x1 ≠ 0 := by
    intro h0
    have heq : toFp x2 = toFp x1 := cr_eq_of_sub_zero _ _ h0
    exact hne (toFp_inj_lt hx2lt hx1lt heq).symm
  have hdx_val : (toFp x2 - toFp x1).val = fSub x2 x1 := by
    rw [← toFp_fSub]
    exact Nat.mod_eq_of_lt (Nat.mod_lt _ P_pos)
  let invDx := toFp (feInvNat (fSub x2 x1))
  have hi : (toFp x2 - toFp x1) * invDx = 1 := by
    have h := Fp_mul_inv (toFp x2 - toFp x1) hdx_nz
    rwa [hdx_val] at h
  have ⟨hX3_eq, hY3_eq, _⟩ := cr_rcbAddR_affine_matches' bFp (toFp x1) (toFp y1) (toFp x2) (toFp y2) invDx hca1 hca2 hi
  have hfp := toFp_rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩
  dsimp only at hfp; rw [toFp_one] at hfp
  have hdx := congrArg Prod.fst hfp; have hdy := congrArg (fun t => t.2.1) hfp; have hdz := congrArg (fun t => t.2.2) hfp
  dsimp only at hdx hdy hdz
  have hZ3_nz : toFp (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hZ3
  have hzi : toFp (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z * toFp (feInvNat (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z) = 1 := by
    have h := Fp_mul_inv (toFp (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z) hZ3_nz
    dsimp only [toFp] at h
    have hmod : feInvNat ((rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z % P) = feInvNat (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z := by
      unfold feInvNat; rw [Nat.mod_mod]
    rw [hmod] at h
    exact h
  unfold projToAff affAdd
  simp only [Nat.mod_eq_of_lt hx1lt, Nat.mod_eq_of_lt hy1lt, Nat.mod_eq_of_lt hx2lt, Nat.mod_eq_of_lt hy2lt,
             beq_false_of_ne hZ3, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  have hlam : toFp (fMul (fSub y2 y1) (feInvNat (fSub x2 x1))) = (toFp y2 - toFp y1) * invDx := by
    simp only [toFp_fMul, toFp_fSub, invDx]
  have hx3 : toFp (fSub (fSub (fMul (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))
                                    (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))) x1) x2) =
      ((toFp y2 - toFp y1) * invDx) * ((toFp y2 - toFp y1) * invDx) - toFp x1 - toFp x2 := by
    simp only [toFp_fSub, toFp_fMul, hlam]
  have hy3 : toFp (fSub (fMul (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))
                              (fSub x1 (fSub (fSub (fMul (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))
                                                         (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))) x1) x2))) y1) =
      ((toFp y2 - toFp y1) * invDx) *
      (toFp x1 - (((toFp y2 - toFp y1) * invDx) * ((toFp y2 - toFp y1) * invDx) - toFp x1 - toFp x2)) - toFp y1 := by
    simp only [toFp_fSub, toFp_fMul, hlam, hx3]
  have heqX : toFp (fMul (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).x (feInvNat (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z)) =
      toFp (fSub (fSub (fMul (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))
                             (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))) x1) x2) := by
    rw [toFp_fMul, hdx, hX3_eq, ← hdz, hx3]
    exact cr_cancel_inv _ _ _ hzi
  have heqY : toFp (fMul (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).y (feInvNat (rcbAdd ⟨x1, y1, 1⟩ ⟨x2, y2, 1⟩).z)) =
      toFp (fSub (fMul (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))
                       (fSub x1 (fSub (fSub (fMul (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))
                                                  (fMul (fSub y2 y1) (feInvNat (fSub x2 x1)))) x1) x2))) y1) := by
    rw [toFp_fMul, hdy, hY3_eq, ← hdz, hy3]
    exact cr_cancel_inv _ _ _ hzi
  congr 1
  · exact toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) heqX
  · exact toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) heqY

/-! ### Part 5: Kernel verification of the 3 non-trivial comb basis points (`comb[2]`, `comb[4]`, `comb[8]`) -/

private def P_HEX : Nat :=
  0x01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem P_eq_hex : P = P_HEX := by decide

/-- Single-step witness check: `y % P ≠ 0`, `x3, y3 < P`, and the 3 tangent-slope equations
    `2*y*lam + 3 ≡ 3*x^2`, `x3 + 2*x ≡ lam^2`, `y3 + y + lam*x3 ≡ lam*x (mod P)`. -/
private def checkDblStep (x y lam x3 y3 : Nat) : Bool :=
  (y % P_HEX != 0) &&
  decide (x3 < P_HEX) &&
  decide (y3 < P_HEX) &&
  ((2 * y * lam + 3) % P_HEX == (3 * x * x) % P_HEX) &&
  ((x3 + 2 * x) % P_HEX == (lam * lam) % P_HEX) &&
  ((y3 + y + lam * x3) % P_HEX == (lam * x) % P_HEX)

/-- Verify an entire chain of doubling witnesses ending at `(endX, endY)`. -/
private def checkDblChain (x y endX endY : Nat) : List (Nat × Nat × Nat) → Bool
  | [] => (x == endX) && (y == endY)
  | (lam, x3, y3) :: rest =>
    checkDblStep x y lam x3 y3 && checkDblChain x3 y3 endX endY rest

private theorem toFp_of_mod_eq {a b : Nat} (h : a % P = b % P) : toFp a = toFp b :=
  Fin.ext h

private theorem toFp_add (a b : Nat) : toFp (a + b) = toFp a + toFp b := by
  apply Fin.ext; rw [toFp_val, Fin.val_add, toFp_val, toFp_val, Nat.add_mod]

private theorem toFp_mul (a b : Nat) : toFp (a * b) = toFp a * toFp b := by
  apply Fin.ext; rw [toFp_val, Fin.val_mul, toFp_val, toFp_val, Nat.mul_mod]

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

private theorem checkDblStep_sound (x y lam x3 y3 : Nat)
    (hc : onCurve x y = true) (hstep : checkDblStep x y lam x3 y3 = true) :
    projEq (rcbDbl ⟨x, y, 1⟩) ⟨x3, y3, 1⟩ = true ∧ onCurve x3 y3 = true := by
  unfold checkDblStep at hstep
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
    cr_rcbDblR_of_witness bFp (toFp x) (toFp y) (toFp lam) inv2y (toFp x3) (toFp y3) hca hi hf1 hf2 hf3
  have hfp := toFp_rcbDbl ⟨x, y, 1⟩
  dsimp only at hfp; rw [toFp_one] at hfp
  have hdx := congrArg Prod.fst hfp; have hdy := congrArg (fun t => t.2.1) hfp; have hdz := congrArg (fun t => t.2.2) hfp
  dsimp only at hdx hdy hdz
  have hZ3_nz : toFp (rcbDbl ⟨x, y, 1⟩).z ≠ 0 := by
    intro hz0
    rw [hdz] at hz0
    rw [hz0, cr_zero_mul] at hZ3_inv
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
  exact ⟨hZ3_nz, h1_nz, cr_mul_one _, cr_mul_one _⟩

private theorem iterProj_succ (f : ProjPoint → ProjPoint) (k : Nat) (p : ProjPoint) :
    iterProj f (k + 1) p = iterProj f k (f p) := rfl

private theorem iterProj_preserves (f : ProjPoint → ProjPoint) (Inv : ProjPoint → Prop)
    (hf : ∀ p, Inv p → Inv (f p)) : ∀ (k : Nat) (p : ProjPoint), Inv p → Inv (iterProj f k p)
  | 0, _, hp => hp
  | k + 1, p, hp => iterProj_preserves f Inv hf k (f p) (hf p hp)

private theorem iterProj_respects (f : ProjPoint → ProjPoint)
    (Inv : ProjPoint → Prop) (Rel : ProjPoint → ProjPoint → Prop)
    (hf : ∀ p, Inv p → Inv (f p))
    (hR : ∀ a b, Inv a → Inv b → Rel a b → Rel (f a) (f b)) :
    ∀ (k : Nat) (a b : ProjPoint), Inv a → Inv b → Rel a b →
      Rel (iterProj f k a) (iterProj f k b)
  | 0, _, _, _, _, h => h
  | k + 1, a, b, ha, hb, h =>
    iterProj_respects f Inv Rel hf hR k (f a) (f b) (hf a ha) (hf b hb) (hR a b ha hb h)

private theorem iterProj_add (f : ProjPoint → ProjPoint) :
    ∀ (m n : Nat) (p : ProjPoint), iterProj f (m + n) p = iterProj f n (iterProj f m p)
  | 0, n, p => by rw [Nat.zero_add]; rfl
  | m + 1, n, p => by
    rw [Nat.succ_add]
    exact iterProj_add f m n (f p)

private theorem projPow2Dbl_succ (k : Nat) (p : ProjPoint) :
    projPow2Dbl (k + 1) p = projPow2Dbl k (rcbDbl p) :=
  iterProj_succ rcbDbl k p

theorem projPow2Dbl_onCurve (k : Nat) (p : ProjPoint) (hp : projOnCurve p = true) :
    projOnCurve (projPow2Dbl k p) = true :=
  iterProj_preserves rcbDbl (fun q => projOnCurve q = true) rcbDbl_onCurve k p hp

theorem projPow2Dbl_respects_projEq (k : Nat) (a b : ProjPoint)
    (ha : projOnCurve a = true) (hb : projOnCurve b = true) (heq : projEq a b = true) :
    projEq (projPow2Dbl k a) (projPow2Dbl k b) = true :=
  iterProj_respects rcbDbl (fun q => projOnCurve q = true) (fun x y => projEq x y = true)
    rcbDbl_onCurve rcbDbl_respects_projEq k a b ha hb heq

private theorem projOnCurve_of_aff {x y : Nat} (hc : onCurve x y = true) :
    projOnCurve ⟨x, y, 1⟩ = true := by
  rw [projOnCurve_iff_onCurveR]
  dsimp only; rw [toFp_one]
  exact cr_onCurveR_of_aff bFp (toFp x) (toFp y) (onCurve_implies_onCurveR x y hc)

private theorem projEq_refl_aff (x y : Nat) : projEq ⟨x, y, 1⟩ ⟨x, y, 1⟩ = true := by
  rw [projEq_iff_Fp]
  right
  dsimp only; rw [toFp_one]
  have h1_nz : (1 : Fp) ≠ 0 := by
    intro h0; have hv : (1 : Nat) % P = 0 := congrArg Fin.val h0; unfold P at hv; omega
  exact ⟨h1_nz, h1_nz, rfl, rfl⟩

private theorem checkDblChain_sound (xs : List (Nat × Nat × Nat)) :
    ∀ x y endX endY : Nat,
    onCurve x y = true →
    checkDblChain x y endX endY xs = true →
    projEq (projPow2Dbl xs.length ⟨x, y, 1⟩) ⟨endX, endY, 1⟩ = true ∧ onCurve endX endY = true := by
  induction xs with
  | nil =>
    intro x y endX endY hc hch
    unfold checkDblChain at hch
    simp only [Bool.and_eq_true, beq_iff_eq] at hch
    rcases hch with ⟨rfl, rfl⟩
    exact ⟨projEq_refl_aff x y, hc⟩
  | cons hd rest ih =>
    rcases hd with ⟨lam, x3, y3⟩
    intro x y endX endY hc hch
    unfold checkDblChain at hch
    simp only [Bool.and_eq_true] at hch
    rcases hch with ⟨hstep, hrest⟩
    have ⟨h1eq, hc3⟩ := checkDblStep_sound x y lam x3 y3 hc hstep
    have ⟨hrestEq, hcEnd⟩ := ih x3 y3 endX endY hc3 hrest
    refine ⟨?_, hcEnd⟩
    simp only [List.length_cons]
    rw [projPow2Dbl_succ]
    have hpropag := projPow2Dbl_respects_projEq rest.length (rcbDbl ⟨x, y, 1⟩) ⟨x3, y3, 1⟩
      (rcbDbl_onCurve ⟨x, y, 1⟩ (projOnCurve_of_aff hc)) (projOnCurve_of_aff hc3) h1eq
    exact projEq_trans _ _ _ hpropag hrestEq

private def c2X : Nat := (combPt 2).x
private def c2Y : Nat := (combPt 2).y
private def c4X : Nat := (combPt 4).x
private def c4Y : Nat := (combPt 4).y
private def c8X : Nat := (combPt 8).x
private def c8Y : Nat := (combPt 8).y

set_option maxRecDepth 2048 in
private theorem comb131_chain_ok :
    checkDblChain GX GY c2X c2Y Secp521r1.CombWitness.combChain131 = true := rfl
set_option maxRecDepth 2048 in
private theorem comb262_chain_ok :
    checkDblChain c2X c2Y c4X c4Y Secp521r1.CombWitness.combChain262 = true := rfl
set_option maxRecDepth 2048 in
private theorem comb393_chain_ok :
    checkDblChain c4X c4Y c8X c8Y Secp521r1.CombWitness.combChain393 = true := rfl

set_option maxRecDepth 2048 in
private theorem combChain131_len : Secp521r1.CombWitness.combChain131.length = 131 := rfl
set_option maxRecDepth 2048 in
private theorem combChain262_len : Secp521r1.CombWitness.combChain262.length = 131 := rfl
set_option maxRecDepth 2048 in
private theorem combChain393_len : Secp521r1.CombWitness.combChain393.length = 131 := rfl

private theorem combPt2_eq : (⟨c2X, c2Y, 1⟩ : ProjPoint) = combPt 2 := rfl
private theorem combPt4_eq : (⟨c4X, c4Y, 1⟩ : ProjPoint) = combPt 4 := rfl
private theorem combPt8_eq : (⟨c8X, c8Y, 1⟩ : ProjPoint) = combPt 8 := rfl

private theorem projPow2Dbl_add_direct (m n : Nat) (p : ProjPoint) :
    projPow2Dbl (m + n) p = projPow2Dbl n (projPow2Dbl m p) :=
  iterProj_add rcbDbl m n p

/-- Theorems (Kernel Verification of the 3 Comb Basis Tooth Points):
    `comb[2] = 2^131 * G`, `comb[4] = 2^262 * G`, and `comb[8] = 2^393 * G`. -/
theorem comb_basis_2_exact : projEq (projPow2Dbl 131 ⟨GX, GY, 1⟩) (combPt 2) = true := by
  have ⟨h, _⟩ := checkDblChain_sound Secp521r1.CombWitness.combChain131 GX GY c2X c2Y g_on_curve comb131_chain_ok
  rw [combChain131_len, combPt2_eq] at h
  exact h

theorem comb_basis_4_exact : projEq (projPow2Dbl 262 ⟨GX, GY, 1⟩) (combPt 4) = true := by
  have ⟨h1, hc2⟩ := checkDblChain_sound Secp521r1.CombWitness.combChain131 GX GY c2X c2Y g_on_curve comb131_chain_ok
  have ⟨h2, _⟩ := checkDblChain_sound Secp521r1.CombWitness.combChain262 c2X c2Y c4X c4Y hc2 comb262_chain_ok
  rw [combChain131_len] at h1
  rw [combChain262_len, combPt4_eq] at h2
  have hsplit : (262 : Nat) = 131 + 131 := rfl
  rw [hsplit, projPow2Dbl_add_direct]
  have hprop := projPow2Dbl_respects_projEq 131 (projPow2Dbl 131 ⟨GX, GY, 1⟩) ⟨c2X, c2Y, 1⟩
    (projPow2Dbl_onCurve 131 ⟨GX, GY, 1⟩ (projOnCurve_of_aff g_on_curve)) (projOnCurve_of_aff hc2) h1
  exact projEq_trans _ _ _ hprop h2

theorem comb_basis_8_exact : projEq (projPow2Dbl 393 ⟨GX, GY, 1⟩) (combPt 8) = true := by
  have ⟨h1, hc2⟩ := checkDblChain_sound Secp521r1.CombWitness.combChain131 GX GY c2X c2Y g_on_curve comb131_chain_ok
  have ⟨h2, hc4⟩ := checkDblChain_sound Secp521r1.CombWitness.combChain262 c2X c2Y c4X c4Y hc2 comb262_chain_ok
  have ⟨h3, _⟩ := checkDblChain_sound Secp521r1.CombWitness.combChain393 c4X c4Y c8X c8Y hc4 comb393_chain_ok
  rw [combChain131_len] at h1
  rw [combChain262_len] at h2
  rw [combChain393_len, combPt8_eq] at h3
  have h262 : projEq (projPow2Dbl 262 ⟨GX, GY, 1⟩) ⟨c4X, c4Y, 1⟩ = true := by
    have hs : (262 : Nat) = 131 + 131 := rfl
    rw [hs, projPow2Dbl_add_direct]
    have hp := projPow2Dbl_respects_projEq 131 (projPow2Dbl 131 ⟨GX, GY, 1⟩) ⟨c2X, c2Y, 1⟩
      (projPow2Dbl_onCurve 131 ⟨GX, GY, 1⟩ (projOnCurve_of_aff g_on_curve)) (projOnCurve_of_aff hc2) h1
    exact projEq_trans _ _ _ hp h2
  have hs : (393 : Nat) = 262 + 131 := rfl
  rw [hs, projPow2Dbl_add_direct]
  have hprop := projPow2Dbl_respects_projEq 131 (projPow2Dbl 262 ⟨GX, GY, 1⟩) ⟨c4X, c4Y, 1⟩
    (projPow2Dbl_onCurve 262 ⟨GX, GY, 1⟩ (projOnCurve_of_aff g_on_curve)) (projOnCurve_of_aff hc4) h262
  exact projEq_trans _ _ _ hprop h3

end Secp521r1.RCB
