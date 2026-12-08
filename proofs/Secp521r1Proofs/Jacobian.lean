/-
  Universal formal verification of Jacobian coordinate formulas on NIST P-521
  and correspondence with the verified Renes-Costello-Batina (2015) complete
  homogeneous projective formulas:

    - curve_no_2torsion: ∀ x : Fp, x^3 - 3x + b ≠ 0 (kernel Frobenius + Bezout proof)
    - JacPoint, jacInf, jacOnCurve, jacToProj, jacEq
    - jacToProj_onCurve, jacEq_iff_projEq
    - jacDbl (EFD dbl-2001-b, 3M + 5S): jacDbl_onCurve, jacDbl_sound
    - jacScaleZ (global-Z rescaling): jacScaleZ_eq, jacScaleZ_onCurve
    - jacAdd (EFD add-2007-bl, 11M + 5S): jacAdd_onCurve, jacAdd_sound
    - jacAddMixed (EFD madd-2007-bl, 7M + 4S):
        jacAddMixed_eq_jacAdd, jacAddMixed_onCurve, jacAddMixed_sound
    - ecdsa_jac_x_check_iff: universal zero-inversion ECDSA Jacobian X-coordinate check
-/

import Secp521r1Proofs.RCB

set_option exponentiation.threshold 1024

namespace Secp521r1.Jacobian

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.Prime
open Secp521r1.RCB

/-! ### Part 1: Universal `Lean.Grind.CommRing` identities for Jacobian, RCB, and Frobenius -/

section GenericRing

variable {R : Type} [Lean.Grind.CommRing R]

/-- Jacobian curve equation `Y^2 = X^3 - 3 X Z^4 + b Z^6` over any commutative ring `R`. -/
def jacOnCurveR (b X Y Z : R) : Prop :=
  Y * Y = X * X * X - 3 * X * Z * Z * Z * Z + b * Z * Z * Z * Z * Z * Z

/-- EFD `dbl-2001-b` Jacobian doubling (`a = -3`, `3M + 5S`) over any commutative ring `R`. -/
def jacDblR (X1 Y1 Z1 : R) : R × R × R :=
  let delta  := Z1 * Z1
  let gamma  := Y1 * Y1
  let beta   := X1 * gamma
  let alpha  := 3 * (X1 - delta) * (X1 + delta)
  let X3     := alpha * alpha - 8 * beta
  let Z3     := (Y1 + Z1) * (Y1 + Z1) - gamma - delta
  let gamma2 := gamma * gamma
  let Y3     := alpha * (4 * beta - X3) - 8 * gamma2
  (X3, Y3, Z3)

/-- EFD `add-2007-bl` Jacobian addition (`11M + 5S`) over any commutative ring `R`. -/
def jacAddR (X1 Y1 Z1 X2 Y2 Z2 : R) : R × R × R :=
  let Z1Z1 := Z1 * Z1
  let Z2Z2 := Z2 * Z2
  let U1   := X1 * Z2Z2
  let U2   := X2 * Z1Z1
  let S1   := Y1 * (Z2 * Z2Z2)
  let S2   := Y2 * (Z1 * Z1Z1)
  let H    := U2 - U1
  let r    := 2 * (S2 - S1)
  let H2   := H + H
  let I    := H2 * H2
  let J    := H * I
  let V    := U1 * I
  let X3   := r * r - J - 2 * V
  let Y3   := r * (V - X3) - 2 * (S1 * J)
  let Z3   := ((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H
  (X3, Y3, Z3)

/-- Universal EFD `dbl-2001-b` affine doubling correspondence and curve closure. -/
theorem jacDblR_matches_affine (b x y Z1 inv2y : R)
    (hc : y * y = x * x * x - 3 * x + b)
    (hi : 2 * y * inv2y = 1) :
    let X1 := x * (Z1 * Z1)
    let Y1 := y * (Z1 * Z1 * Z1)
    let lam := (3 * x * x - 3) * inv2y
    let x3 := lam * lam - 2 * x
    let y3 := lam * (x - x3) - y
    (jacDblR X1 Y1 Z1).2.2 = 2 * Y1 * Z1 ∧
    (jacDblR X1 Y1 Z1).1 = x3 * ((jacDblR X1 Y1 Z1).2.2 * (jacDblR X1 Y1 Z1).2.2) ∧
    (jacDblR X1 Y1 Z1).2.1 = y3 * ((jacDblR X1 Y1 Z1).2.2 * (jacDblR X1 Y1 Z1).2.2 * (jacDblR X1 Y1 Z1).2.2) ∧
    y3 * y3 = x3 * x3 * x3 - 3 * x3 + b ∧
    jacOnCurveR b (jacDblR X1 Y1 Z1).1 (jacDblR X1 Y1 Z1).2.1 (jacDblR X1 Y1 Z1).2.2 := by
  unfold jacDblR jacOnCurveR; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Universal EFD `add-2007-bl` distinct-x affine addition correspondence and curve closure. -/
theorem jacAddR_matches_affine (b x1 y1 Z1 x2 y2 Z2 invDx : R)
    (hc1 : y1 * y1 = x1 * x1 * x1 - 3 * x1 + b)
    (hc2 : y2 * y2 = x2 * x2 * x2 - 3 * x2 + b)
    (hi : (x2 - x1) * invDx = 1) :
    let X1 := x1 * (Z1 * Z1)
    let Y1 := y1 * (Z1 * Z1 * Z1)
    let X2 := x2 * (Z2 * Z2)
    let Y2 := y2 * (Z2 * Z2 * Z2)
    let lam := (y2 - y1) * invDx
    let x3 := lam * lam - x1 - x2
    let y3 := lam * (x1 - x3) - y1
    (jacAddR X1 Y1 Z1 X2 Y2 Z2).2.2 = 2 * (Z1 * Z1 * Z1) * (Z2 * Z2 * Z2) * (x2 - x1) ∧
    (jacAddR X1 Y1 Z1 X2 Y2 Z2).1 = x3 * ((jacAddR X1 Y1 Z1 X2 Y2 Z2).2.2 * (jacAddR X1 Y1 Z1 X2 Y2 Z2).2.2) ∧
    (jacAddR X1 Y1 Z1 X2 Y2 Z2).2.1 = y3 * ((jacAddR X1 Y1 Z1 X2 Y2 Z2).2.2 * (jacAddR X1 Y1 Z1 X2 Y2 Z2).2.2 * (jacAddR X1 Y1 Z1 X2 Y2 Z2).2.2) ∧
    y3 * y3 = x3 * x3 * x3 - 3 * x3 + b ∧
    jacOnCurveR b (jacAddR X1 Y1 Z1 X2 Y2 Z2).1 (jacAddR X1 Y1 Z1 X2 Y2 Z2).2.1 (jacAddR X1 Y1 Z1 X2 Y2 Z2).2.2 := by
  unfold jacAddR jacOnCurveR; dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- Universal RCB Algorithm 4 denominator factorization:
    for `(x1, y1)` and `(x2, y2)` on `E` with `x1 ≠ x2`, `Z3 = (x2 - x1)^3 * y(P1 - P2)`
    where `(x_d, y_d) = P1 - P2` lies on `E`. -/
theorem rcbAddR_z_eq_diff_y (b x1 y1 x2 y2 invDx : R)
    (hc1 : y1 * y1 = x1 * x1 * x1 - 3 * x1 + b)
    (hc2 : y2 * y2 = x2 * x2 * x2 - 3 * x2 + b)
    (hi : (x2 - x1) * invDx = 1) :
    let lam_d := (-y2 - y1) * invDx
    let x_d := lam_d * lam_d - x1 - x2
    let y_d := lam_d * (x1 - x_d) - y1
    (rcbAddR b x1 y1 1 x2 y2 1).2.2 = (x2 - x1) * (x2 - x1) * (x2 - x1) * y_d ∧
    y_d * y_d = x_d * x_d * x_d - 3 * x_d + b := by
  unfold rcbAddR; dsimp only
  refine ⟨?_, ?_⟩ <;> grind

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

private theorem cr_rcbAddR_neg_affine' (b x y : R) :
    (rcbAddR b x y 1 x (-y) 1).1 = 0 ∧ (rcbAddR b x y 1 x (-y) 1).2.2 = 0 :=
  rcbAddR_neg_affine b x y

private theorem cr_polySq_eval (b c0 c1 c2 r : R) (hr : r * r * r - 3 * r + b = 0) :
    (c0 * c0 - 2 * c1 * c2 * b) +
    (2 * c0 * c1 + 3 * (2 * c1 * c2) - c2 * c2 * b) * r +
    (c1 * c1 + 2 * c0 * c2 + 3 * (c2 * c2)) * (r * r) =
    (c0 + c1 * r + c2 * (r * r)) * (c0 + c1 * r + c2 * (r * r)) := by grind

private theorem cr_bez_expand (b g0 g1 g2 u0 u1 u2 v0 v1 r : R) :
    (u0 + u1 * r + u2 * r * r) * (g0 + g1 * r + g2 * r * r) +
    (v0 + v1 * r) * (r * r * r - 3 * r + b) =
    (u0 * g0 + v0 * b) +
    (u0 * g1 + u1 * g0 + v1 * b + 3 * (-v0)) * r +
    (u0 * g2 + u1 * g1 + u2 * g0 + 3 * (-v1)) * (r * r) +
    (u1 * g2 + u2 * g1 + v0) * (r * r * r) +
    (u2 * g2 + v1) * (r * r * r * r) := by grind

private theorem cr_bez_simp (r : R) :
    (1 : R) + 0 * r + 0 * (r * r) + 0 * (r * r * r) + 0 * (r * r * r * r) = 1 := by grind

private theorem cr_bez_identity (b g0 g1 g2 u0 u1 u2 v0 v1 r : R)
    (hc0 : u0 * g0 + v0 * b = 1)
    (hc1 : u0 * g1 + u1 * g0 + v1 * b + 3 * (-v0) = 0)
    (hc2 : u0 * g2 + u1 * g1 + u2 * g0 + 3 * (-v1) = 0)
    (hc3 : u1 * g2 + u2 * g1 + v0 = 0)
    (hc4 : u2 * g2 + v1 = 0) :
    (u0 + u1 * r + u2 * r * r) * (g0 + g1 * r + g2 * r * r) +
    (v0 + v1 * r) * (r * r * r - 3 * r + b) = 1 := by
  rw [cr_bez_expand, hc0, hc1, hc2, hc3, hc4]
  exact cr_bez_simp r

private theorem cr_bez_contra (a b c d : R) (ha : b = 0) (hc : d = 0) (h : a * b + c * d = 1) :
    (0 : R) = 1 := by grind

private theorem cr_eval_x (r : R) : 0 + 1 * r + 0 * (r * r) = r := by grind

private theorem cr_sub_g_zero (e0 e1 e2 x : R) (h : e0 + e1 * x + e2 * (x * x) = x * x) :
    e0 + e1 * x + (e2 - 1) * x * x = 0 := by grind

private theorem cr_zero_sub (a : R) : (0 : R) - a = -a := by grind

private theorem cr_zero_sq_curve (b x : R) (h : (0 : R) * 0 = x * x * x - 3 * x + b) :
    x * x * x - 3 * x + b = 0 := by grind

private theorem cr_zero_mul_eq_one_contra (a : R) (h : (0 : R) * a = 1) : (0 : R) = 1 := by grind

private theorem cr_jacToProj_onCurve (b X Y Z : R) (hc : jacOnCurveR b X Y Z) :
    onCurveR b (X * Z) Y (Z * Z * Z) := by
  unfold jacOnCurveR onCurveR at *; grind

private theorem cr_jacOnCurveR_reassoc (b X Y Z : R) :
    (Y * Y = X * X * X - 3 * (X * (Z * Z * (Z * Z))) + b * (Z * Z * (Z * Z) * (Z * Z))) ↔
    jacOnCurveR b X Y Z := by
  unfold jacOnCurveR; constructor <;> intro h <;> grind

private theorem cr_jacOnCurveR_of_aff (b x y : R) (h : y * y = x * x * x - 3 * x + b) :
    jacOnCurveR b x y 1 := by
  unfold jacOnCurveR; grind

private theorem cr_onCurveR_of_aff (b x y : R) (h : y * y = x * x * x - 3 * x + b) :
    onCurveR b x y 1 := by
  unfold onCurveR; grind

private theorem cr_jacOnCurveR_to_aff (b X Y Z zi : R)
    (hc : jacOnCurveR b X Y Z) (hzi : Z * zi = 1) :
    let z2i := zi * zi
    let z3i := z2i * zi
    X = (X * z2i) * (Z * Z) ∧
    Y = (Y * z3i) * (Z * Z * Z) ∧
    (Y * z3i) * (Y * z3i) = (X * z2i) * (X * z2i) * (X * z2i) - 3 * (X * z2i) + b := by
  unfold jacOnCurveR at hc; dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> grind

private theorem cr_jacScaleZ_onCurve (b X Y Z s : R) (hc : jacOnCurveR b X Y Z) :
    jacOnCurveR b (X * (s * s)) (Y * (s * s * s)) (Z * s) := by
  unfold jacOnCurveR at *; grind

private theorem cr_jacScaleZ_cross (X Y Z s : R) :
    X * (s * s) * (Z * Z) = X * (Z * s * (Z * s)) ∧
    Y * (s * s * s) * (Z * Z * Z) = Y * (Z * s * (Z * s) * (Z * s)) := by
  refine ⟨?_, ?_⟩ <;> grind

private theorem cr_jacEq_projEq_x (Xa Za Xb Zb : R) :
    (Xa * Za) * (Zb * Zb * Zb) - (Xb * Zb) * (Za * Za * Za) =
    (Za * Zb) * (Xa * (Zb * Zb) - Xb * (Za * Za)) := by grind

private theorem cr_jacToProj_scale (x y Z : R) :
    x * (Z * Z) * Z = (Z * Z * Z) * x ∧ y * (Z * Z * Z) = (Z * Z * Z) * y := by
  refine ⟨?_, ?_⟩ <;> grind

private theorem cr_jacDbl_ops (X1 Y1 Z1 : R) :
    let delta  := Z1 * Z1
    let gamma  := Y1 * Y1
    let beta   := X1 * gamma
    let alpha  := 3 * ((X1 - delta) * (X1 + delta))
    let X3     := alpha * alpha - 8 * beta
    let Z3     := (Y1 + Z1) * (Y1 + Z1) - gamma - delta
    let gamma2 := gamma * gamma
    let Y3     := alpha * (4 * beta - X3) - 8 * gamma2
    (X3, Y3, Z3) = jacDblR X1 Y1 Z1 := by
  unfold jacDblR; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

private theorem cr_jacAddMixed_eq_jacAddR (X1 Y1 Z1 x2 y2 : R) :
    let Z1Z1 := Z1 * Z1
    let U2   := x2 * Z1Z1
    let S2   := y2 * (Z1 * Z1Z1)
    let H    := U2 - X1
    let R_   := 2 * (S2 - Y1)
    let HH   := H * H
    let I    := 4 * HH
    let J    := H * I
    let V    := X1 * I
    let X3   := R_ * R_ - J - 2 * V
    let Y3   := R_ * (V - X3) - 2 * (Y1 * J)
    let Z3   := (Z1 + H) * (Z1 + H) - Z1Z1 - HH
    (X3, Y3, Z3) = jacAddR X1 Y1 Z1 x2 y2 1 := by
  unfold jacAddR; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

private theorem cr_rcbAdd_ops (b X1 Y1 Z1 X2 Y2 Z2 : R) :
    let t0 := X1 * X2; let t1 := Y1 * Y2; let t2 := Z1 * Z2
    let t3 := (X1 + Y1) * (X2 + Y2) - (t0 + t1)
    let t4 := (Y1 + Z1) * (Y2 + Z2) - (t1 + t2)
    let Y3 := (X1 + Z1) * (X2 + Z2) - (t0 + t2)
    let X3 := Y3 - b * t2
    let Z3 := X3 + X3
    let X3 := X3 + Z3
    let Z3 := t1 - X3
    let X3 := t1 + X3
    let Y3 := b * Y3
    let t1 := t2 + t2
    let t2 := t1 + t2
    let Y3 := Y3 - t2 - t0
    let t1 := Y3 + Y3
    let Y3 := Y3 + t1
    let t1 := t0 + t0
    let t0 := t0 + t1 - t2
    let t1 := t4 * Y3
    let t2 := t0 * Y3
    let Y3 := X3 * Z3 + t2
    let X3 := t3 * X3 - t1
    let Z3 := t4 * Z3 + t3 * t0
    (X3, Y3, Z3) = rcbAddR b X1 Y1 Z1 X2 Y2 Z2 := by
  unfold rcbAddR; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

private theorem cr_rcbDbl_ops (b X Y Z : R) :
    let t0 := X * X; let t1 := Y * Y; let t2 := Z * Z
    let t3 := X * Y; let t3 := t3 + t3
    let Z3 := X * Z; let Z3 := Z3 + Z3
    let Y3 := b * t2 - Z3
    let X3 := Y3 + Y3; let Y3 := Y3 + X3
    let X3 := t1 - Y3
    let Y3 := X3 * (Y3 + t1)
    let X3 := X3 * t3
    let t3 := t2 + t2; let t2 := t2 + t3
    let Z3 := b * Z3 - t2 - t0
    let t3 := Z3 + Z3; let Z3 := Z3 + t3
    let t3 := t0 + t0; let t0 := t0 + t3 - t2
    let Y3 := Y3 + t0 * Z3
    let t0 := Y * Z; let t0 := t0 + t0
    let X3 := X3 - t0 * Z3
    let Z3 := t0 * t1; let Z3 := Z3 + Z3; let Z3 := Z3 + Z3
    (X3, Y3, Z3) = rcbDblR b X Y Z := by
  unfold rcbDblR; dsimp only
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> grind

private theorem cr_proj_cross_scaled_x (s x3 Zj Zp : R) :
    (x3 * (Zj * Zj) * Zj) * (s * Zp) = (s * (x3 * Zp)) * (Zj * Zj * Zj) := by grind

private theorem cr_proj_cross_scaled_y (s y3 Zj Zp : R) :
    (y3 * (Zj * Zj * Zj)) * (s * Zp) = (s * (y3 * Zp)) * (Zj * Zj * Zj) := by grind

private theorem cr_proj_scale_eq (s1 s2 X Z : R) :
    (s1 * X) * (s2 * Z) = (s2 * X) * (s1 * Z) := by grind

private theorem cr_y_sq_diff (b x y1 y2 : R)
    (h1 : y1 * y1 = x * x * x - 3 * x + b)
    (h2 : y2 * y2 = x * x * x - 3 * x + b) :
    (y2 - y1) * (y2 + y1) = 0 := by grind

private theorem cr_H_factor (x1 x2 Z1 Z2 : R) :
    x2 * (Z2 * Z2) * (Z1 * Z1) - x1 * (Z1 * Z1) * (Z2 * Z2) =
    (x2 - x1) * (Z1 * Z1 * (Z2 * Z2)) := by grind

private theorem cr_r_factor (y1 y2 Z1 Z2 : R) :
    2 * (y2 * (Z2 * Z2 * Z2) * (Z1 * (Z1 * Z1)) - y1 * (Z1 * Z1 * Z1) * (Z2 * (Z2 * Z2))) =
    (y2 - y1) * (2 * (Z1 * Z1 * Z1) * (Z2 * Z2 * Z2)) := by grind

private theorem cr_sub_eq_zero_iff (a b : R) : a - b = 0 ↔ a = b := by
  constructor <;> intro h <;> grind

private theorem cr_add_eq_zero_iff (a b : R) : a + b = 0 ↔ a = -b := by
  constructor <;> intro h <;> grind

private theorem cr_mul_one (a : R) : a * 1 = a := by grind
private theorem cr_mul_zero (a : R) : a * 0 = 0 := by grind
private theorem cr_zero_mul (a : R) : 0 * a = 0 := by grind

private theorem cr_ecdsa_cancel_right (x z2 z2i : R) (h : z2 * z2i = 1) :
    x * z2i * z2 = x := by grind

private theorem cr_ecdsa_cancel_left (v z2 z2i : R) (h : z2 * z2i = 1) :
    v * z2 * z2i = v := by grind

end GenericRing

/-! ### Part 2: Basic `Fp` helpers & universal proof that NIST P-521 has no 2-torsion -/

private def bFp : Fp := toFp CURVE_B

private def P_HEX : Nat :=
  0x01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem P_eq_hex : P = P_HEX := by decide

private theorem toFp_of_mod_eq {a b : Nat} (h : a % P = b % P) : toFp a = toFp b :=
  Fin.ext h

private theorem toFp_add (a b : Nat) : toFp (a + b) = toFp a + toFp b := by
  apply Fin.ext; rw [toFp_val, Fin.val_add, toFp_val, toFp_val, Nat.add_mod]

private theorem toFp_mul (a b : Nat) : toFp (a * b) = toFp a * toFp b := by
  apply Fin.ext; rw [toFp_val, Fin.val_mul, toFp_val, toFp_val, Nat.mul_mod]

private theorem toFp_ofNat_4 : toFp 4 = (4 : Fp) := by apply Fin.ext; rfl
private theorem toFp_ofNat_6 : toFp 6 = (6 : Fp) := by apply Fin.ext; rfl
private theorem toFp_ofNat_8 : toFp 8 = (8 : Fp) := by apply Fin.ext; rfl

private theorem toFp_ne_zero_of_mod_ne_zero {a : Nat} (h : a % P ≠ 0) : toFp a ≠ 0 := by
  intro he; exact h (congrArg Fin.val he)

private theorem toFp_inj_lt {a b : Nat} (ha : a < P) (hb : b < P) (h : toFp a = toFp b) : a = b := by
  have hv := congrArg Fin.val h
  rw [toFp_val, toFp_val, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private theorem one_ne_zero_Fp : (1 : Fp) ≠ 0 := by
  intro h; have hv : (1 : Nat) % P = 0 := congrArg Fin.val h; unfold P at hv; omega

private theorem two_ne_zero_Fp : (2 : Fp) ≠ 0 := by
  intro h; have hv : (2 : Nat) % P = 0 := congrArg Fin.val h; unfold P at hv; omega

private theorem Fp_mul_ne_zero {a b : Fp} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h; rcases Fp_mul_eq_zero a b h with h1 | h2
  · exact ha h1
  · exact hb h2

private theorem toFp_sub_of_lt {a b : Nat} (hb : b < P) :
    toFp ((a + P - b) % P) = toFp a - toFp b := by
  rw [toFp_mod]
  apply Fin.ext
  rw [toFp_val, Fin.val_sub, toFp_val, toFp_val, Nat.mod_eq_of_lt hb]
  have h1 : a + P - b = (P - b) + a := by omega
  rw [h1, Nat.add_mod (P - b) a, Nat.add_mod (P - b) (a % P), Nat.mod_mod]

/-- Squaring step in `F_P[x] / (x^3 - 3x + b)` represented as `(c0, c1, c2)`. -/
private def polySq (p : Nat × Nat × Nat) : Nat × Nat × Nat :=
  let c0 := p.1; let c1 := p.2.1; let c2 := p.2.2
  let c12 := (2 * c1 * c2) % P_HEX
  let c22 := (c2 * c2) % P_HEX
  let t0 := (c12 * CURVE_B) % P_HEX
  let d0 := (c0 * c0 + P_HEX - t0) % P_HEX
  let t1 := (c22 * CURVE_B) % P_HEX
  let d1 := (2 * c0 * c1 + 3 * c12 + P_HEX - t1) % P_HEX
  let d2 := (c1 * c1 + 2 * c0 * c2 + 3 * c22) % P_HEX
  (d0, d1, d2)

private abbrev polySqIter (n : Nat) (p : Nat × Nat × Nat) : Nat × Nat × Nat :=
  iterN polySq n p

private theorem polySqIter_add (m n : Nat) (p : Nat × Nat × Nat) :
    polySqIter (m + n) p = polySqIter n (polySqIter m p) :=
  iterN_add polySq m n p

private def pfCk0 : Nat × Nat × Nat := (0x0, 0x1, 0x0)
private def pfCk1 : Nat × Nat × Nat := (0x1e2c9b9f78300de9f068de3e313816e44f2fad3944ea69b2392b0e534b9c9953e7c22ab6e19fcd5ec956671a83d008e53ba3931abfeffcbfadb35cf0d350072db6a, 0x92ef70666f14123915afbc47abf305b77aa232bfcb5aa10627cf79bed2ed6a2a141928b819f5a3c69dcf5edaedc26bc294abbde7b9ee9f29d6cea1890d8438e3d0, 0x16d7743a7fc49856d2a17363af634f02fe0e3ae208164227fee92803b4e08c9fd6afe17b73fc439fdbad870b49daabd60aa0962c8184322685e62fc4b0bd6976f57)
private def pfCk2 : Nat × Nat × Nat := (0x374aba5ae64d910b48dd53ec4aeb930f3130811a7ec010acc1b1d233fa9079c343784fc22c4b1c3809ddeb0c517575d9b91fe239ab8c9bff09932744502e91ebda, 0x1cd486d020e2be71b68f01c760049ec3340328afbf92f1227bb6a677333bf257a409ea6892db93c9ad01a1cb11d7424ea6a1facf0863f5e6991b2a9280d4c881907, 0x19eba10d1104f909646beefa9a2c61f9e51553451c7c831cce2980b22a6578cd41638b0eebeb1c19a6c7c8c49bdeaaee1557d410b4cb94506f2d14c24dc05b6f6d6)
private def pfCk3 : Nat × Nat × Nat := (0x163634e74509ecacc19c373dc9284a241f62fa199286cfd4f33248798a5b4d28a25b35cc291a7f100db8121a4f656d682d0ff90e9bf8b262a832a9a23f932c232a5, 0x15db20f518e8bbd17cffd9a419fe4a509419d05a2d61846016b38a25be6f177b9e5ce3214036cc220dd8c4af3e481fa9ced2b4e4a6ed53eaec61bd291e8e053639b, 0x1bec322bfe6897500cbe9ce19846ba36da2089ca3329aa5c48f5b6063eb8e5a1190fd0c69b162c99a01f02597076040da49ccfe7c7d2cee411bf0c225dea8583702)
private def pfCk4 : Nat × Nat × Nat := (0x78450e5b38b41a96766b46265ab4dae8dd93bae3b5319807d585a2459f54b45a5f0c368445e777b5abbd00c4313d945a6794e0e813cf9c28c8a844a361a54965ee, 0x1ac24600b99223aa042f33ce97385f289528691b54f0b1cf81b3153151f91ebe5805582373b24c543bac058c73ad13ce14f170b5661fb61e8ba10b7fa6cd966f426, 0x19c8effc6bd6e86c88f0ac4112a7439b02d91dc4e3ed80c07ed68ad3bd2fec90a69b34a1608c790c9bdba7a5d9a1c1c46717e02c76023bfcf01ceb8582f7611d44)
private def pfCk5 : Nat × Nat × Nat := (0x45fd6a1645da372daee61aa7f73331763ea366a5bf0079e89a21a082f8b781cf9aaf250346d9a0f686ea5bf97cbfb137aa7ecd9a257266eae0c0090b99dbdcb089, 0x1fa90861d03d8fecdc19b23666c2f6e1ec1f333d44fef27591e689b5e40ef4eb1b55423863c70a789669dc268e2d0f3f39770aa420fdeb1e10d6a40429aeccbefa1, 0xdcc816ab181175ff1b37ce13156b47f66c35b4313d5499a51592c00f04b1f5f6ee6c03ef2294e9a01a9d7d1282186049576f125d4ccef925057865ff974442a65a)
private def pfCk6 : Nat × Nat × Nat := (0xf641aeaa11fa7f5d9f81c33ce45f479fca31cfec4cafce9c7715b00d39e9dd0d6c375f635f338c9ae68f8afad1ce237d66254b3e4f591d109f41d09d1ed9808c36, 0x21acd38ca2d031fd98b6f66490864e95c300bfff5f03b10f1dba20826603986ec4ed52a408d5948deaa15b8390db49ef7cbf2b9aeae4a039a7c2d0d9a57c4533f1, 0x99b9673f98d9c13b1012a408fd0f554033852e0be2a5528b54005629dde3ec0e6311d896ce34629ba3d6fcb9c1157d87966273633c7c3d5c79d45bffeced85ee29)
private def pfCk7 : Nat × Nat × Nat := (0x57048fc2080c00f6171229702631b4a2107d40520eaea201c994932f257b01fcde40d84f5bb87a1dc0dc22435762abc03d0f743dc26c215826b62f8e2ef5dd27f2, 0x847907823b05cccb75ee6f9710eca211cc569024f33873544eedae0f4d0015ab3efc1be3fd5fb90c12b5411c96efc46596fc49ff905cabe392f5e59fa4cb7cdf66, 0x19409c419538367ce5f8d972e9cd21f26755ea921dd2aeabcb55473b5feea53efe15b584dcce440a0286321c3450cf6c9ee50980ba470ba24adc13afa163d3e611c)
private def pfCk8 : Nat × Nat × Nat := (0x1d1570e57142f336306e34551f765d4928ae67c7b4e3f078b0d7b4fc029a1e4ed5bd342baf53f5da585a91b243cfb0287941412ab73450b4aeea7eadda3656a1122, 0xaf811d9bd4c7b36f67a717bd7ad96c4946f5658d1fae3e55f900ec61dcdfb4398923ed0dc8d350eb54d355f502bf339e9f1cf00c22bc2e78f44fd0909357723de6, 0x3feb3daed94e1136b74e01c23d25e5cf4440eec6feda9301c310214dd05f78379d680088804f770f9b4f8ad06549c02e79c22f7830d1ea64d63defe1ae60c60547)
private def pfCk9 : Nat × Nat × Nat := (0x19979f85ef39ed557906f87f885c97012117dac7a4654dec23975d473db699aefa1ddd734eba60f4375506387eec11078eab5b220af8307a036944e70505158b6f4, 0xf06b33e025f7d55a11518582c2142f3ceecaa99de7ca837e82fae436a3855a40b85b143ba517f9180b08bf9839d6a581ee9ec5d30c9f1132653e04bcbb6e8a1c50, 0x68193d158654eec3d3360614345bb0d223c6593e26e288acdbd89719bcc54fd0b4fd56a3dfda53b9fcca54d86abc12124a8378902ce48e3de8f08eb89a288aac55)
private def pfCk10 : Nat × Nat × Nat := (0x46ec10a6c582d94e7d3d86a052e9c88dc5e167828683a4634c0b1a88e719ec7898c85d0e75aba3ada3c829fcf514197c0820fda80980d2d68c12df070f417072aa, 0x105243078be481bf5f79ed98748b62420c5f08efa6a1c34f0afd842d96d596a62acdb39a02ab6b2c0791b4e97ccb0d007dc699599287ee1b1a6478d512d8d6f53a8, 0x8a4d9afc6a44fbfade9b4871ea45aaa7b3f3fe9c8dc69d1bf9a1219161d23b7c1584c24729b3f3313917da2874d01af5ef3c2abd6a8f5318481185f02ef8e4c6d)
private def pfCk11 : Nat × Nat × Nat := (0x663ef2aa54289e47d6c6147a2b09b59840f7397d31df10855520ee07e1c57f273812d109bd0be39f7826d3a351805765685b29e42218908e2026394df95013838e, 0x66d0eeefee3269711a406ea3a43513e4231909d237c7132af28c175392c2a38392db5757b6930898fd25cf753d16c4b133b35c95b1efd05e308f163ecc3a033184, 0xed620b432de1fd6b46e1e4fba6a318a206aec1b8c01b61c2fba7c7c26d898ed243b6b8599c7f8ada06a5b52c48ca1d13f0a27cf2aacd81bd3fc0ad576bd575bc65)
private def pfCk12 : Nat × Nat × Nat := (0x1a4db67fbc2096c0cc050dc1f4bff6a8c4683fe307b363ebdb1d632deeed2d5ede8f19850cce3a438dd3f71c84786cee6dbee85cef9ad86bb08cf5d264714d221ee, 0x6ebc1ae7e338f387c577737ac6811fe3132ab8d1cf09eeba4ec36a213405ec0ffff2b2dd16ce25f24ff44589d71c84f0bd73eb2506020bea91873025b63e8bd5aa, 0x119382859796d4f42a46a3c4915f3ac051dbbd18a6cb374c439423fb49779688e862f154c09e1ede424404c4f7602336f919f1b4a5559774863b41cf03f5d5e36b8)
private def pfCk13 : Nat × Nat × Nat := (0xd17198b8511e0123a233d8e4d133efff22cd024741d16e1141226929620d84edde7bec8bb0fef4ba01b4cfb8c7e5287cf44c37dff4aaef084ae55928d33355c441, 0xccc0187919e06d2597bfe59dd65be595a22c93d28702646cf1af4746c4359946310455795979c2a843bd147217a88aea26c7bff1d5ce3a26a815975534bfacd04c, 0x1c0cdcc106335df16c1e1ac1497fbde75ff429eae9289b738906fea3bb764694d026fa25679f72d5098709e4a1ca3c02f8c8134a71c2993f1dad359ec2c91d4042a)
private def pfCk14 : Nat × Nat × Nat := (0x14b1e46441f5399a6e5ba5488005acec3ce5e9ccb3010691308d266094982fe05f49415dfb9709ae39a04c4e58ce39f07ebfe51b5d88210afe4ca52453306b264c, 0xb975c0d90905f0488c8259cf94e919770376a80b850a1c148ef02560a8c3fb7eaed6ea8f3af3b81bb0fca4e0138b628c3f47cdaee164807fb6bf540d9d68ec9cef, 0x1bf8c7712581c6dcc8deda9fdb9031b4702e6a11cc5747af3fd89ffa81e2de83f01b90735cad0a07e202c46c70f04b84a85d6b34f4e6a13f09fd916b9574b21545)
private def pfCk15 : Nat × Nat × Nat := (0x18cbe3a496b871c7e63ec40d911ef8cb59f29e4c720f98e40101cc2ce7b9156c605c636185be9fcd3febf3398016c46555fef391dce0723ac86cd06df9920b7b2cd, 0x17eafd7718936b5c8d54d7c89c9f1f53eb6627fa52ad40c2f8ac7495f2a9f619fbd4120e5a068ede47d27cee7d5f83077d2970460b31f35eabc5becd427d3268cc3, 0x67142ee89ab72ba1b313903c4168668d18a116193f008521d6e829d14a22313dba42b7cd6aae07ea390e4803a82f9f79167b52dd6fafb324bdd1aaa400f3ed12f1)
private def pfCk16 : Nat × Nat × Nat := (0x1c9c34fe8b79f7e21add3d116e534e5d69c46f338992d0cec5aecb53cef4d1bcd3969d42aa307b10796f8e5eea364ebb130ecd4589c1c1c4e20069bae3b8501daea, 0x20533d8f060858d70ce830915c95b7a3a9f89cfdaee5a58ab8a39b65cea61e9c8a8ea7a25e06c0e06def1b273aa62d1ff92bfa93531fe1e5b00cf924bb10e4c5d0, 0x1ccc4f18bf1bb7f67046fb7796eae87129c7d0537d46db160530aeebc76529e408d034bb4eb569d70172659d16af6344131c2a782d69067c18eb057750673853bc5)
private def pfCk17 : Nat × Nat × Nat := (0xb9194b6bf8e9a6bb9b3b0562148b7aba2be25ca8061d0e718033cef433f6bc39d2f315ba2d9835889e19af88618670146d5d1792918d3848ad608f61a8c9f1c81d, 0x4abaa5a6583cc6d7c571035d874c312719d3613faa98e3c88c53197035d45e3df63d2634d6efdc0446eaa41973ff17849034e3b9bdbf3224d1d1d6bc02856c329c, 0x1a3735a4a038b2ca232627d4ef5ba42a2ea0ed1abfcf178c73fe61885e604a1e316867522e933e53bb0f3283bcf3cc7f5c9517436b73963dba94fb84f2b9b071bf0)

private def bezU0 : Nat := 0x41da558fb650db4d18dc5d7412f86bd3bd6d91cf6a7cae118841242f4c982da3b78ee3aac9d445a26bcc7da1cb434b5506aeb08884db7244a32010381712268a87
private def bezU1 : Nat := 0x124521c5a63d25338751ea837916053183423f151d92bf4710ef90df9f8ccdf063f99af3ab0f0bd1843a16afc69f16b49b9890c324999f97e8e4650532aea382f92
private def bezU2 : Nat := 0xd52bfd00dadf71d35ee334e212072c89bb604be53c3e688717380577fe155e89013641d00ade50078c5997628acabb4fb7fdae4c404e342b94baf480beea9ca7f4
private def bezV0 : Nat := 0x78e8fb0d3f8b556c01da4f6a7c3458cd439b2908001b320c0e5909f690cd4ef77067d87333d2c1270fde30a70e8337c360e46e2dd8ed0c85d2f194acc15e14f845
private def bezV1 : Nat := 0xbb4ab4794337ca10b10a1cc6ea14860d33eca01d375349f7ff847f3b77a027e91e784ff0ca155100556e44eee99e04347ce1e929368219fff0cb34843ebedab582

private theorem pf_step_1  : polySqIter 32 pfCk0  = pfCk1  := rfl
private theorem pf_step_2  : polySqIter 32 pfCk1  = pfCk2  := rfl
private theorem pf_step_3  : polySqIter 32 pfCk2  = pfCk3  := rfl
private theorem pf_step_4  : polySqIter 32 pfCk3  = pfCk4  := rfl
private theorem pf_step_5  : polySqIter 32 pfCk4  = pfCk5  := rfl
private theorem pf_step_6  : polySqIter 32 pfCk5  = pfCk6  := rfl
private theorem pf_step_7  : polySqIter 32 pfCk6  = pfCk7  := rfl
private theorem pf_step_8  : polySqIter 32 pfCk7  = pfCk8  := rfl
private theorem pf_step_9  : polySqIter 32 pfCk8  = pfCk9  := rfl
private theorem pf_step_10 : polySqIter 32 pfCk9  = pfCk10 := rfl
private theorem pf_step_11 : polySqIter 32 pfCk10 = pfCk11 := rfl
private theorem pf_step_12 : polySqIter 32 pfCk11 = pfCk12 := rfl
private theorem pf_step_13 : polySqIter 32 pfCk12 = pfCk13 := rfl
private theorem pf_step_14 : polySqIter 32 pfCk13 = pfCk14 := rfl
private theorem pf_step_15 : polySqIter 32 pfCk14 = pfCk15 := rfl
private theorem pf_step_16 : polySqIter 32 pfCk15 = pfCk16 := rfl
private theorem pf_step_17 : polySqIter 9  pfCk16 = pfCk17 := rfl

private theorem polySqIter_521 : polySqIter 521 pfCk0 = pfCk17 := by
  have h1  : polySqIter 32  pfCk0 = pfCk1  := pf_step_1
  have h2  : polySqIter 64  pfCk0 = pfCk2  := by rw [show (64  : Nat) = 32  + 32 by rfl, polySqIter_add, h1]; exact pf_step_2
  have h3  : polySqIter 96  pfCk0 = pfCk3  := by rw [show (96  : Nat) = 64  + 32 by rfl, polySqIter_add, h2]; exact pf_step_3
  have h4  : polySqIter 128 pfCk0 = pfCk4  := by rw [show (128 : Nat) = 96  + 32 by rfl, polySqIter_add, h3]; exact pf_step_4
  have h5  : polySqIter 160 pfCk0 = pfCk5  := by rw [show (160 : Nat) = 128 + 32 by rfl, polySqIter_add, h4]; exact pf_step_5
  have h6  : polySqIter 192 pfCk0 = pfCk6  := by rw [show (192 : Nat) = 160 + 32 by rfl, polySqIter_add, h5]; exact pf_step_6
  have h7  : polySqIter 224 pfCk0 = pfCk7  := by rw [show (224 : Nat) = 192 + 32 by rfl, polySqIter_add, h6]; exact pf_step_7
  have h8  : polySqIter 256 pfCk0 = pfCk8  := by rw [show (256 : Nat) = 224 + 32 by rfl, polySqIter_add, h7]; exact pf_step_8
  have h9  : polySqIter 288 pfCk0 = pfCk9  := by rw [show (288 : Nat) = 256 + 32 by rfl, polySqIter_add, h8]; exact pf_step_9
  have h10 : polySqIter 320 pfCk0 = pfCk10 := by rw [show (320 : Nat) = 288 + 32 by rfl, polySqIter_add, h9]; exact pf_step_10
  have h11 : polySqIter 352 pfCk0 = pfCk11 := by rw [show (352 : Nat) = 320 + 32 by rfl, polySqIter_add, h10]; exact pf_step_11
  have h12 : polySqIter 384 pfCk0 = pfCk12 := by rw [show (384 : Nat) = 352 + 32 by rfl, polySqIter_add, h11]; exact pf_step_12
  have h13 : polySqIter 416 pfCk0 = pfCk13 := by rw [show (416 : Nat) = 384 + 32 by rfl, polySqIter_add, h12]; exact pf_step_13
  have h14 : polySqIter 448 pfCk0 = pfCk14 := by rw [show (448 : Nat) = 416 + 32 by rfl, polySqIter_add, h13]; exact pf_step_14
  have h15 : polySqIter 480 pfCk0 = pfCk15 := by rw [show (480 : Nat) = 448 + 32 by rfl, polySqIter_add, h14]; exact pf_step_15
  have h16 : polySqIter 512 pfCk0 = pfCk16 := by rw [show (512 : Nat) = 480 + 32 by rfl, polySqIter_add, h15]; exact pf_step_16
  rw [show (521 : Nat) = 512 + 9 by rfl, polySqIter_add, h16]
  exact pf_step_17

private def evalPoly (p : Nat × Nat × Nat) (r : Fp) : Fp :=
  toFp p.1 + toFp p.2.1 * r + toFp p.2.2 * (r * r)

private def sqIter (k : Nat) (x : Fp) : Fp :=
  iterN (fun y => y * y) k x

private theorem sqIter_succ (k : Nat) (x : Fp) :
    sqIter (k + 1) x = sqIter k (x * x) := rfl

private theorem sqIter_eq_pow (a : Nat) : ∀ k : Nat, sqIter k (toFp a) = toFp (a ^ (2 ^ k))
  | 0 => by simp [sqIter, iterN]
  | k + 1 => by
    rw [sqIter_succ, ← toFp_mul, sqIter_eq_pow (a * a) k]
    congr 1
    rw [show a * a = a ^ 2 by rw [Nat.pow_two], ← Nat.pow_mul, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]

private theorem sqIter_521_eq_sq (r : Fp) : sqIter 521 r = r * r := by
  have hr : r = toFp r.val := by apply Fin.ext; rw [toFp_val, Nat.mod_eq_of_lt r.isLt]
  rw [hr, sqIter_eq_pow]
  have hpow : (2 : Nat) ^ 521 = P + 1 := by unfold P; omega
  rw [hpow, Nat.pow_succ]
  apply Fin.ext
  rw [toFp_val, Fin.val_mul, toFp_val, Nat.mul_mod, fermat_pow_P, ← Nat.mul_mod]

private theorem iterN_zero {α : Type} (f : α → α) (x : α) : iterN f 0 x = x := rfl
private theorem iterN_succ {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterN f (k + 1) x = iterN f k (f x) := rfl

private theorem sqIter_zero (x : Fp) : sqIter 0 x = x := rfl

private theorem evalPoly_polySq (p : Nat × Nat × Nat) (r : Fp)
    (hr : r * r * r - 3 * r + bFp = 0) :
    evalPoly (polySq p) r = evalPoly p r * evalPoly p r := by
  unfold evalPoly polySq
  rw [← P_eq_hex]
  dsimp only
  have hlt0 : ((2 * p.2.1 * p.2.2) % P * CURVE_B) % P < P := Nat.mod_lt _ P_pos
  have hlt1 : ((p.2.2 * p.2.2) % P * CURVE_B) % P < P := Nat.mod_lt _ P_pos
  rw [toFp_sub_of_lt hlt0, toFp_sub_of_lt hlt1, toFp_mod, toFp_mod, toFp_mod]
  simp only [toFp_add, toFp_mul, toFp_mod, toFp_ofNat_2, toFp_ofNat_3]
  exact cr_polySq_eval bFp (toFp p.1) (toFp p.2.1) (toFp p.2.2) r hr

private theorem evalPoly_polySqIter (r : Fp) (hr : r * r * r - 3 * r + bFp = 0) :
    ∀ (k : Nat) (p : Nat × Nat × Nat), evalPoly (iterN polySq k p) r = sqIter k (evalPoly p r) := by
  intro k
  induction k with
  | zero =>
    intro p
    rw [iterN_zero, sqIter_zero]
  | succ k ih =>
    intro p
    rw [iterN_succ, sqIter_succ, ih (polySq p), evalPoly_polySq p r hr]

private theorem bez_c0 : (bezU0 * pfCk17.1 + bezV0 * CURVE_B) % P_HEX = 1 := rfl
private theorem bez_c1 :
    (bezU0 * pfCk17.2.1 + bezU1 * pfCk17.1 + bezV1 * CURVE_B + 3 * (P_HEX - bezV0)) % P_HEX = 0 := rfl
private theorem bez_c2 :
    (bezU0 * (pfCk17.2.2 + P_HEX - 1) + bezU1 * pfCk17.2.1 + bezU2 * pfCk17.1 + 3 * (P_HEX - bezV1)) % P_HEX = 0 := rfl
private theorem bez_c3 :
    (bezU1 * (pfCk17.2.2 + P_HEX - 1) + bezU2 * pfCk17.2.1 + bezV0) % P_HEX = 0 := rfl
private theorem bez_c4 :
    (bezU2 * (pfCk17.2.2 + P_HEX - 1) + bezV1) % P_HEX = 0 := rfl

private theorem bezV0_lt : bezV0 < P := by unfold bezV0 P; omega
private theorem bezV1_lt : bezV1 < P := by unfold bezV1 P; omega

private theorem toFp_P_sub {a : Nat} (ha : a < P) : toFp (P - a) = -toFp a := by
  have h := toFp_sub_of_lt ha (a := 0)
  rw [Nat.zero_add, toFp_mod, toFp_zero, cr_zero_sub] at h
  exact h

private theorem toFp_add_P_sub_1 (a : Nat) : toFp (a + P - 1) = toFp a - 1 := by
  have h1lt : (1 : Nat) < P := by unfold P; omega
  have h := toFp_sub_of_lt h1lt (a := a)
  rw [toFp_mod, toFp_one] at h
  exact h

private theorem bez_identity_Fp (r : Fp) :
    let g0 := toFp pfCk17.1
    let g1 := toFp pfCk17.2.1
    let g2 := toFp pfCk17.2.2 - 1
    let u0 := toFp bezU0; let u1 := toFp bezU1; let u2 := toFp bezU2
    let v0 := toFp bezV0; let v1 := toFp bezV1
    (u0 + u1 * r + u2 * r * r) * (g0 + g1 * r + g2 * r * r) +
    (v0 + v1 * r) * (r * r * r - 3 * r + bFp) = 1 := by
  have h1mod : 1 = 1 % P := (Nat.mod_eq_of_lt (by unfold P; omega)).symm
  have h0mod : 0 = 0 % P := (Nat.zero_mod P).symm
  have hc0 : toFp bezU0 * toFp pfCk17.1 + toFp bezV0 * bFp = 1 := by
    have hm : (bezU0 * pfCk17.1 + bezV0 * CURVE_B) % P = 1 % P := by
      rw [P_eq_hex, bez_c0, ← P_eq_hex, ← h1mod]
    have h := toFp_of_mod_eq hm
    simp only [toFp_add, toFp_mul, toFp_one] at h
    exact h
  have hc1 : toFp bezU0 * toFp pfCk17.2.1 + toFp bezU1 * toFp pfCk17.1 +
      toFp bezV1 * bFp + 3 * (-toFp bezV0) = 0 := by
    have hm : (bezU0 * pfCk17.2.1 + bezU1 * pfCk17.1 + bezV1 * CURVE_B + 3 * (P - bezV0)) % P = 0 % P := by
      rw [P_eq_hex, bez_c1, ← P_eq_hex, ← h0mod]
    have h := toFp_of_mod_eq hm
    simp only [toFp_add, toFp_mul, toFp_ofNat_3, toFp_P_sub bezV0_lt, toFp_zero] at h
    exact h
  have hc2 : toFp bezU0 * (toFp pfCk17.2.2 - 1) + toFp bezU1 * toFp pfCk17.2.1 +
      toFp bezU2 * toFp pfCk17.1 + 3 * (-toFp bezV1) = 0 := by
    have hm : (bezU0 * (pfCk17.2.2 + P - 1) + bezU1 * pfCk17.2.1 + bezU2 * pfCk17.1 + 3 * (P - bezV1)) % P = 0 % P := by
      rw [P_eq_hex, bez_c2, ← P_eq_hex, ← h0mod]
    have h := toFp_of_mod_eq hm
    simp only [toFp_add, toFp_mul, toFp_ofNat_3, toFp_add_P_sub_1, toFp_P_sub bezV1_lt, toFp_zero] at h
    exact h
  have hc3 : toFp bezU1 * (toFp pfCk17.2.2 - 1) + toFp bezU2 * toFp pfCk17.2.1 + toFp bezV0 = 0 := by
    have hm : (bezU1 * (pfCk17.2.2 + P - 1) + bezU2 * pfCk17.2.1 + bezV0) % P = 0 % P := by
      rw [P_eq_hex, bez_c3, ← P_eq_hex, ← h0mod]
    have h := toFp_of_mod_eq hm
    simp only [toFp_add, toFp_mul, toFp_add_P_sub_1, toFp_zero] at h
    exact h
  have hc4 : toFp bezU2 * (toFp pfCk17.2.2 - 1) + toFp bezV1 = 0 := by
    have hm : (bezU2 * (pfCk17.2.2 + P - 1) + bezV1) % P = 0 % P := by
      rw [P_eq_hex, bez_c4, ← P_eq_hex, ← h0mod]
    have h := toFp_of_mod_eq hm
    simp only [toFp_add, toFp_mul, toFp_add_P_sub_1, toFp_zero] at h
    exact h
  exact cr_bez_identity bFp (toFp pfCk17.1) (toFp pfCk17.2.1) (toFp pfCk17.2.2 - 1)
    (toFp bezU0) (toFp bezU1) (toFp bezU2) (toFp bezV0) (toFp bezV1) r hc0 hc1 hc2 hc3 hc4

/-- Theorem (Universal Non-Existence of 2-Torsion on NIST P-521):
    For EVERY `x : Fp`, `x^3 - 3x + b ≠ 0` in `F_P`.
    Consequently, no finite point on NIST P-521 has `y = 0`, and Renes-Costello-Batina
    Algorithm 4 is strictly complete (never outputs `(0, 0, 0)` on any pair of curve points). -/
theorem curve_no_2torsion (x : Fp) : x * x * x - 3 * x + bFp ≠ 0 := by
  intro hr
  have h521 := evalPoly_polySqIter x hr 521 pfCk0
  change evalPoly (polySqIter 521 pfCk0) x = sqIter 521 (evalPoly pfCk0 x) at h521
  rw [polySqIter_521] at h521
  have hstart : evalPoly pfCk0 x = x := by
    unfold evalPoly pfCk0; dsimp only
    rw [toFp_zero, toFp_one]
    exact cr_eval_x x
  rw [hstart, sqIter_521_eq_sq] at h521
  unfold evalPoly at h521
  have hg := cr_sub_g_zero (toFp pfCk17.1) (toFp pfCk17.2.1) (toFp pfCk17.2.2) x h521
  have hbez := bez_identity_Fp x
  dsimp only at hbez
  exact one_ne_zero_Fp (cr_bez_contra _ _ _ _ hg hr hbez).symm

/-! ### Part 3: Bridging `rcbAdd` / `rcbDbl` to `Fp` and `JacPoint` foundations -/

private theorem toFp_rcbAdd (a b : ProjPoint) :
    (toFp (rcbAdd a b).x, toFp (rcbAdd a b).y, toFp (rcbAdd a b).z) =
    rcbAddR bFp (toFp a.x) (toFp a.y) (toFp a.z) (toFp b.x) (toFp b.y) (toFp b.z) := by
  unfold rcbAdd bFp
  dsimp only
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod]
  exact cr_rcbAdd_ops (toFp CURVE_B) (toFp a.x) (toFp a.y) (toFp a.z) (toFp b.x) (toFp b.y) (toFp b.z)

private theorem toFp_rcbDbl (a : ProjPoint) :
    (toFp (rcbDbl a).x, toFp (rcbDbl a).y, toFp (rcbDbl a).z) =
    rcbDblR bFp (toFp a.x) (toFp a.y) (toFp a.z) := by
  unfold rcbDbl bFp
  dsimp only
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod]
  exact cr_rcbDbl_ops (toFp CURVE_B) (toFp a.x) (toFp a.y) (toFp a.z)

/-- Jacobian point `(X, Y, Z)` representing affine `(X / Z^2, Y / Z^3)`,
    with `Z % P = 0` representing the point at infinity. -/
structure JacPoint where
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, DecidableEq

/-- Canonical Jacobian point at infinity. -/
def jacInf : JacPoint := ⟨0, 1, 0⟩

/-- Jacobian curve membership check: `Z ≡ 0 (mod P)` or `Y^2 ≡ X^3 - 3 X Z^4 + b Z^6 (mod P)`. -/
def jacOnCurve (p : JacPoint) : Bool :=
  let z2 := fMul p.z p.z
  let z4 := fMul z2 z2
  let z6 := fMul z4 z2
  p.z % P == 0 ||
  (fMul p.y p.y == fAdd (fSub (fMul (fMul p.x p.x) p.x) (fMul 3 (fMul p.x z4))) (fMul CURVE_B z6))

/-- Map Jacobian `(X, Y, Z)` to homogeneous projective `(X*Z : Y : Z^3)` (or `projInf` if `Z ≡ 0`). -/
def jacToProj (p : JacPoint) : ProjPoint :=
  if p.z % P == 0 then projInf
  else ⟨fMul p.x p.z, p.y % P, fMul (fMul p.z p.z) p.z⟩

/-- Jacobian point equivalence without modular inversion. -/
def jacEq (a b : JacPoint) : Bool :=
  (a.z % P == 0 && b.z % P == 0) ||
  (a.z % P != 0 && b.z % P != 0 &&
   fMul a.x (fMul b.z b.z) == fMul b.x (fMul a.z a.z) &&
   fMul a.y (fMul (fMul b.z b.z) b.z) == fMul b.y (fMul (fMul a.z a.z) a.z))

theorem jacOnCurve_iff_Fp (p : JacPoint) :
    jacOnCurve p = true ↔
    toFp p.z = 0 ∨ jacOnCurveR bFp (toFp p.x) (toFp p.y) (toFp p.z) := by
  unfold jacOnCurve bFp
  dsimp only
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · intro h
    rcases h with hz | heq
    · left; exact Fin.ext hz
    · right
      have hfp := congrArg toFp heq
      simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_ofNat_3] at hfp
      exact (cr_jacOnCurveR_reassoc (toFp CURVE_B) (toFp p.x) (toFp p.y) (toFp p.z)).mp hfp
  · intro h
    rcases h with hz | hc
    · left; exact congrArg Fin.val hz
    · right
      have h1 : toFp (fMul p.y p.y) =
          toFp (fAdd (fSub (fMul (fMul p.x p.x) p.x)
                           (fMul 3 (fMul p.x (fMul (fMul p.z p.z) (fMul p.z p.z)))))
                     (fMul CURVE_B (fMul (fMul (fMul p.z p.z) (fMul p.z p.z)) (fMul p.z p.z)))) := by
        simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_ofNat_3]
        exact (cr_jacOnCurveR_reassoc (toFp CURVE_B) (toFp p.x) (toFp p.y) (toFp p.z)).mpr hc
      exact toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) h1

theorem jacEq_iff_Fp (a b : JacPoint) :
    jacEq a b = true ↔
    (toFp a.z = 0 ∧ toFp b.z = 0) ∨
    (toFp a.z ≠ 0 ∧ toFp b.z ≠ 0 ∧
     toFp a.x * (toFp b.z * toFp b.z) = toFp b.x * (toFp a.z * toFp a.z) ∧
     toFp a.y * (toFp b.z * toFp b.z * toFp b.z) = toFp b.y * (toFp a.z * toFp a.z * toFp a.z)) := by
  unfold jacEq
  have hz0 : ∀ p : JacPoint, (p.z % P == 0) = true ↔ toFp p.z = 0 := by
    intro p; rw [beq_iff_eq]; constructor
    · intro h; exact Fin.ext h
    · intro h; exact congrArg Fin.val h
  have hznz : ∀ p : JacPoint, (p.z % P != 0) = true ↔ toFp p.z ≠ 0 := by
    intro p; simp only [bne_iff_ne, ne_eq]; constructor
    · intro h he; exact h (congrArg Fin.val he)
    · intro h he; exact h (Fin.ext he)
  have hfeq2 : ∀ u v w t : Nat,
      (fMul u (fMul v v) == fMul w (fMul t t)) = true ↔
      toFp u * (toFp v * toFp v) = toFp w * (toFp t * toFp t) := by
    intro u v w t; rw [beq_iff_eq]; constructor
    · intro h; have := congrArg toFp h; simp only [toFp_fMul] at this; exact this
    · intro h
      have h1 : toFp (fMul u (fMul v v)) = toFp (fMul w (fMul t t)) := by
        simp only [toFp_fMul]; exact h
      exact toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) h1
  have hfeq3 : ∀ u v w t : Nat,
      (fMul u (fMul (fMul v v) v) == fMul w (fMul (fMul t t) t)) = true ↔
      toFp u * (toFp v * toFp v * toFp v) = toFp w * (toFp t * toFp t * toFp t) := by
    intro u v w t; rw [beq_iff_eq]; constructor
    · intro h; have := congrArg toFp h; simp only [toFp_fMul] at this; exact this
    · intro h
      have h1 : toFp (fMul u (fMul (fMul v v) v)) = toFp (fMul w (fMul (fMul t t) t)) := by
        simp only [toFp_fMul]; exact h
      exact toFp_inj_lt (Nat.mod_lt _ P_pos) (Nat.mod_lt _ P_pos) h1
  simp only [Bool.or_eq_true, Bool.and_eq_true, hz0, hznz, hfeq2, hfeq3]
  constructor
  · intro h; rcases h with h1 | ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨ha, hb, hx, hy⟩
  · intro h; rcases h with h1 | ⟨ha, hb, hx, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨⟨⟨ha, hb⟩, hx⟩, hy⟩

/-- Theorem (Universal Curve Preservation under `jacToProj`):
    Every Jacobian point on NIST P-521 maps to a valid projective point on NIST P-521. -/
theorem jacToProj_onCurve (p : JacPoint) (hp : jacOnCurve p = true) :
    projOnCurve (jacToProj p) = true := by
  rw [jacOnCurve_iff_Fp] at hp
  rw [projOnCurve_iff_onCurveR]
  unfold jacToProj
  by_cases hz : p.z % P = 0
  · simp only [hz, beq_self_eq_true, ↓reduceIte]
    unfold projInf; dsimp only; rw [toFp_zero, toFp_one]
    exact onCurveR_inf bFp 1
  · simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    have hznz : toFp p.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz
    rcases hp with hz0 | hc
    · exact absurd hz0 hznz
    · simp only [toFp_fMul, toFp_mod]
      exact cr_jacToProj_onCurve bFp (toFp p.x) (toFp p.y) (toFp p.z) hc

/-- Theorem (Universal Equivalence Correspondence):
    Jacobian equivalence `jacEq a b` agrees identically with projective equivalence
    `projEq (jacToProj a) (jacToProj b)` for ALL `a, b : JacPoint`. -/
theorem jacEq_iff_projEq (a b : JacPoint) :
    jacEq a b = projEq (jacToProj a) (jacToProj b) := by
  apply Bool.eq_iff_iff.mpr
  rw [jacEq_iff_Fp, projEq_iff_Fp]
  unfold jacToProj
  by_cases hza : a.z % P = 0 <;> by_cases hzb : b.z % P = 0
  · have hfa : toFp a.z = 0 := Fin.ext hza
    have hfb : toFp b.z = 0 := Fin.ext hzb
    simp only [hza, hzb, beq_self_eq_true, ↓reduceIte, projInf, toFp_zero]
    exact ⟨fun _ => Or.inl ⟨trivial, trivial⟩, fun _ => Or.inl ⟨hfa, hfb⟩⟩
  · have hfa : toFp a.z = 0 := Fin.ext hza
    have hfb : toFp b.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hzb
    have hfb3 : toFp b.z * toFp b.z * toFp b.z ≠ 0 := Fp_mul_ne_zero (Fp_mul_ne_zero hfb hfb) hfb
    simp only [hza, beq_self_eq_true, beq_false_of_ne hzb, Bool.false_eq_true, ↓reduceIte,
               projInf, toFp_zero, toFp_fMul]
    constructor
    · rintro (⟨_, hb0⟩ | ⟨ha0, _⟩)
      · exact absurd hb0 hfb
      · exact absurd hfa ha0
    · rintro (⟨_, hb0⟩ | ⟨ha0, _⟩)
      · exact absurd hb0 hfb3
      · exact absurd rfl ha0
  · have hfa : toFp a.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hza
    have hfb : toFp b.z = 0 := Fin.ext hzb
    have hfa3 : toFp a.z * toFp a.z * toFp a.z ≠ 0 := Fp_mul_ne_zero (Fp_mul_ne_zero hfa hfa) hfa
    simp only [hzb, beq_self_eq_true, beq_false_of_ne hza, Bool.false_eq_true, ↓reduceIte,
               projInf, toFp_zero, toFp_fMul]
    constructor
    · rintro (⟨ha0, _⟩ | ⟨_, hb0, _⟩)
      · exact absurd ha0 hfa
      · exact absurd hfb hb0
    · rintro (⟨ha0, _⟩ | ⟨_, hb0, _⟩)
      · exact absurd ha0 hfa3
      · exact absurd rfl hb0
  · have hfa : toFp a.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hza
    have hfb : toFp b.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hzb
    have hfa3 : toFp a.z * toFp a.z * toFp a.z ≠ 0 := Fp_mul_ne_zero (Fp_mul_ne_zero hfa hfa) hfa
    have hfb3 : toFp b.z * toFp b.z * toFp b.z ≠ 0 := Fp_mul_ne_zero (Fp_mul_ne_zero hfb hfb) hfb
    have hzab : toFp a.z * toFp b.z ≠ 0 := Fp_mul_ne_zero hfa hfb
    simp only [beq_false_of_ne hza, beq_false_of_ne hzb, Bool.false_eq_true, ↓reduceIte,
               toFp_fMul, toFp_mod]
    constructor
    · rintro (⟨ha0, _⟩ | ⟨_, _, hx, hy⟩)
      · exact absurd ha0 hfa
      · right
        refine ⟨hfa3, hfb3, ?_, hy⟩
        have hdiff := cr_jacEq_projEq_x (toFp a.x) (toFp a.z) (toFp b.x) (toFp b.z)
        have hx0 : toFp a.x * (toFp b.z * toFp b.z) - toFp b.x * (toFp a.z * toFp a.z) = 0 :=
          (cr_sub_eq_zero_iff _ _).mpr hx
        rw [hx0, cr_mul_zero] at hdiff
        exact (cr_sub_eq_zero_iff _ _).mp hdiff
    · rintro (⟨ha0, _⟩ | ⟨_, _, hx, hy⟩)
      · exact absurd ha0 hfa3
      · right
        refine ⟨hfa, hfb, ?_, hy⟩
        have hdiff := cr_jacEq_projEq_x (toFp a.x) (toFp a.z) (toFp b.x) (toFp b.z)
        have hx0 : (toFp a.x * toFp a.z) * (toFp b.z * toFp b.z * toFp b.z) -
                   (toFp b.x * toFp b.z) * (toFp a.z * toFp a.z * toFp a.z) = 0 :=
          (cr_sub_eq_zero_iff _ _).mpr hx
        rw [hx0] at hdiff
        rcases Fp_mul_eq_zero _ _ hdiff.symm with h0 | hd
        · exact absurd h0 hzab
        · exact (cr_sub_eq_zero_iff _ _).mp hd

/-- Helper: decompose a finite Jacobian point on NIST P-521 into affine `(x, y)` on E with `y ≠ 0`. -/
private theorem jac_onCurve_decomp (p : JacPoint) (hp : jacOnCurve p = true) (hz : toFp p.z ≠ 0) :
    ∃ (x y : Fp),
      toFp p.x = x * (toFp p.z * toFp p.z) ∧
      toFp p.y = y * (toFp p.z * toFp p.z * toFp p.z) ∧
      y * y = x * x * x - 3 * x + bFp ∧
      y ≠ 0 := by
  rw [jacOnCurve_iff_Fp] at hp
  rcases hp with hz0 | hc
  · exact absurd hz0 hz
  · let zi := toFp (feInvNat (toFp p.z).val)
    have hzi : toFp p.z * zi = 1 := Fp_mul_inv (toFp p.z) hz
    have ⟨hX, hY, haff⟩ := cr_jacOnCurveR_to_aff bFp (toFp p.x) (toFp p.y) (toFp p.z) zi hc hzi
    refine ⟨toFp p.x * (zi * zi), toFp p.y * (zi * zi * zi), hX, hY, haff, ?_⟩
    intro hy0
    rw [hy0] at haff
    exact curve_no_2torsion _ (cr_zero_sq_curve bFp _ haff)

/-- Helper: `rcbAddR` denominator is nonzero for any two affine points on NIST P-521 with `x1 ≠ x2`. -/
private theorem rcbAddR_z_ne_zero_distinct (x1 y1 x2 y2 : Fp)
    (hc1 : y1 * y1 = x1 * x1 * x1 - 3 * x1 + bFp)
    (hc2 : y2 * y2 = x2 * x2 * x2 - 3 * x2 + bFp)
    (hne : x2 - x1 ≠ 0) :
    (rcbAddR bFp x1 y1 1 x2 y2 1).2.2 ≠ 0 := by
  let invDx := toFp (feInvNat (x2 - x1).val)
  have hi : (x2 - x1) * invDx = 1 := Fp_mul_inv (x2 - x1) hne
  have ⟨hz_eq, hd_curve⟩ := rcbAddR_z_eq_diff_y bFp x1 y1 x2 y2 invDx hc1 hc2 hi
  rw [hz_eq]
  have hdx3 : (x2 - x1) * (x2 - x1) * (x2 - x1) ≠ 0 :=
    Fp_mul_ne_zero (Fp_mul_ne_zero hne hne) hne
  have hyd_nz : ((-y2 - y1) * invDx * (x1 - (((-y2 - y1) * invDx) * ((-y2 - y1) * invDx) - x1 - x2)) - y1) ≠ 0 := by
    intro hy0
    rw [hy0] at hd_curve
    exact curve_no_2torsion _ (cr_zero_sq_curve bFp _ hd_curve)
  exact Fp_mul_ne_zero hdx3 hyd_nz

/-! ### Part 4: Universal `jacDbl` (EFD `dbl-2001-b`, `a = -3`, `3M + 5S`) -/

/-- EFD `dbl-2001-b` Jacobian point doubling exploiting `a = -3`. -/
def jacDbl (p : JacPoint) : JacPoint :=
  let X1 := p.x % P; let Y1 := p.y % P; let Z1 := p.z % P
  if Z1 == 0 || Y1 == 0 then jacInf
  else
    let delta  := fMul Z1 Z1
    let gamma  := fMul Y1 Y1
    let beta   := fMul X1 gamma
    let alpha  := fMul 3 (fMul (fSub X1 delta) (fAdd X1 delta))
    let X3     := fSub (fMul alpha alpha) (fMul 8 beta)
    let Z3     := fSub (fSub (fMul (fAdd Y1 Z1) (fAdd Y1 Z1)) gamma) delta
    let gamma2 := fMul gamma gamma
    let Y3     := fSub (fMul alpha (fSub (fMul 4 beta) X3)) (fMul 8 gamma2)
    ⟨X3, Y3, Z3⟩

private theorem toFp_jacDbl_body (p : JacPoint) (hz : p.z % P ≠ 0) (hy : p.y % P ≠ 0) :
    (toFp (jacDbl p).x, toFp (jacDbl p).y, toFp (jacDbl p).z) =
    jacDblR (toFp p.x) (toFp p.y) (toFp p.z) := by
  unfold jacDbl
  simp only [beq_false_of_ne hz, beq_false_of_ne hy, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod, toFp_ofNat_3, toFp_ofNat_4, toFp_ofNat_8]
  exact cr_jacDbl_ops (toFp p.x) (toFp p.y) (toFp p.z)

/-- Theorem (Universal Curve Closure for `jacDbl`):
    For EVERY Jacobian point `p` on NIST P-521, `jacDbl p` lies on NIST P-521. -/
theorem jacDbl_onCurve (p : JacPoint) (hp : jacOnCurve p = true) :
    jacOnCurve (jacDbl p) = true := by
  by_cases hzy : p.z % P = 0 ∨ p.y % P = 0
  · rcases hzy with hz | hy
    · unfold jacDbl; simp only [hz, beq_self_eq_true, Bool.true_or, ↓reduceIte]
      unfold jacOnCurve jacInf; dsimp only; rw [Nat.zero_mod]; rfl
    · unfold jacDbl; simp only [hy, beq_self_eq_true, Bool.or_true, ↓reduceIte]
      unfold jacOnCurve jacInf; dsimp only; rw [Nat.zero_mod]; rfl
  · have hz : p.z % P ≠ 0 := fun h => hzy (Or.inl h)
    have hy : p.y % P ≠ 0 := fun h => hzy (Or.inr h)
    have hznz : toFp p.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz
    have ⟨x, y, hX, hY, haff, hynz⟩ := jac_onCurve_decomp p hp hznz
    have h2y_nz : (2 : Fp) * y ≠ 0 := Fp_mul_ne_zero two_ne_zero_Fp hynz
    let inv2y := toFp (feInvNat ((2 : Fp) * y).val)
    have hi : 2 * y * inv2y = 1 := Fp_mul_inv (2 * y) h2y_nz
    have ⟨_, _, _, _, hc3⟩ := jacDblR_matches_affine bFp x y (toFp p.z) inv2y haff hi
    have hfp := toFp_jacDbl_body p hz hy
    have hdx := congrArg Prod.fst hfp
    have hdy := congrArg (fun t => t.2.1) hfp
    have hdz := congrArg (fun t => t.2.2) hfp
    dsimp only at hdx hdy hdz
    rw [jacOnCurve_iff_Fp]
    right
    rw [hdx, hdy, hdz, hX, hY]
    exact hc3

/-- Theorem (Universal Soundness of `jacDbl` against RCB Algorithm 6):
    For EVERY Jacobian point `p` on NIST P-521, `jacToProj (jacDbl p)` is projectively
    equivalent to `rcbDbl (jacToProj p)`. -/
theorem jacDbl_sound (p : JacPoint) (hp : jacOnCurve p = true) :
    projEq (jacToProj (jacDbl p)) (rcbDbl (jacToProj p)) = true := by
  by_cases hz : p.z % P = 0
  · have hd : jacDbl p = jacInf := by
      unfold jacDbl; simp only [hz, beq_self_eq_true, Bool.true_or, ↓reduceIte]
    have htp : jacToProj p = projInf := by
      unfold jacToProj; simp only [hz, beq_self_eq_true, ↓reduceIte]
    have htinf : jacToProj jacInf = projInf := by
      unfold jacToProj jacInf; simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
    rw [hd, htp, htinf, projEq_iff_Fp]
    left
    have hrcb := toFp_rcbDbl projInf
    unfold projInf at hrcb ⊢
    dsimp only at hrcb
    rw [toFp_zero, toFp_one, rcbDblR_inf] at hrcb
    have hdz := congrArg (fun t => t.2.2) hrcb
    dsimp only at hdz
    exact ⟨toFp_zero, hdz⟩
  · have hznz : toFp p.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz
    have ⟨x, y, hX, hY, haff, hynz⟩ := jac_onCurve_decomp p hp hznz
    have hZ3_p_nz : toFp p.z * toFp p.z * toFp p.z ≠ 0 :=
      Fp_mul_ne_zero (Fp_mul_ne_zero hznz hznz) hznz
    have hy_fp_nz : toFp p.y ≠ 0 := by rw [hY]; exact Fp_mul_ne_zero hynz hZ3_p_nz
    have hy : p.y % P ≠ 0 := fun h => hy_fp_nz (Fin.ext h)
    have h2y_nz : (2 : Fp) * y ≠ 0 := Fp_mul_ne_zero two_ne_zero_Fp hynz
    let inv2y := toFp (feInvNat ((2 : Fp) * y).val)
    have hi : 2 * y * inv2y = 1 := Fp_mul_inv (2 * y) h2y_nz
    have ⟨hZj_eq, hXj_eq, hYj_eq, _, _⟩ := jacDblR_matches_affine bFp x y (toFp p.z) inv2y haff hi
    have ⟨_, hZp_inv, hXp_eq, hYp_eq, _⟩ := cr_rcbDblR_affine_matches' bFp x y inv2y haff hi
    have hfp_j := toFp_jacDbl_body p hz hy
    have hxj := congrArg Prod.fst hfp_j
    have hyj := congrArg (fun t => t.2.1) hfp_j
    have hzj := congrArg (fun t => t.2.2) hfp_j
    dsimp only at hxj hyj hzj
    rw [hX, hY] at hxj hyj hzj
    have hZj_nz : toFp (jacDbl p).z ≠ 0 := by
      rw [hzj, hZj_eq]
      exact Fp_mul_ne_zero (Fp_mul_ne_zero two_ne_zero_Fp (Fp_mul_ne_zero hynz hZ3_p_nz)) hznz
    have hZj_mod_nz : (jacDbl p).z % P ≠ 0 := fun h => hZj_nz (Fin.ext h)
    have hZj3_nz : toFp (jacDbl p).z * toFp (jacDbl p).z * toFp (jacDbl p).z ≠ 0 :=
      Fp_mul_ne_zero (Fp_mul_ne_zero hZj_nz hZj_nz) hZj_nz
    have htp_eq : jacToProj p = ⟨fMul p.x p.z, p.y % P, fMul (fMul p.z p.z) p.z⟩ := by
      unfold jacToProj; simp only [beq_false_of_ne hz, Bool.false_eq_true, ↓reduceIte]
    let s : Fp := toFp p.z * toFp p.z * toFp p.z
    have hhom := rcbDblR_homog bFp s x y 1
    dsimp only at hhom
    have hrcb_scaled :
        (toFp (rcbDbl (jacToProj p)).x, toFp (rcbDbl (jacToProj p)).y, toFp (rcbDbl (jacToProj p)).z) =
        (s * s * s * s * (rcbDblR bFp x y 1).1,
         s * s * s * s * (rcbDblR bFp x y 1).2.1,
         s * s * s * s * (rcbDblR bFp x y 1).2.2) := by
      have hfp_r := toFp_rcbDbl (jacToProj p)
      rw [htp_eq] at hfp_r ⊢
      dsimp only at hfp_r
      simp only [toFp_fMul, toFp_mod] at hfp_r
      have ⟨hscX, hscY⟩ := cr_jacToProj_scale x y (toFp p.z)
      rw [hfp_r, hX, hY, hscX, hscY]
      calc rcbDblR bFp (s * x) (s * y) s
          = rcbDblR bFp (s * x) (s * y) (s * 1) := by rw [cr_mul_one]
        _ = _ := hhom
    have hxr := congrArg Prod.fst hrcb_scaled
    have hyr := congrArg (fun t => t.2.1) hrcb_scaled
    have hzr := congrArg (fun t => t.2.2) hrcb_scaled
    dsimp only at hxr hyr hzr
    have hZp_nz : (rcbDblR bFp x y 1).2.2 ≠ 0 := by
      intro h0; rw [h0] at hZp_inv
      exact one_ne_zero_Fp (cr_zero_mul_eq_one_contra _ hZp_inv).symm
    have hs4_nz : s * s * s * s ≠ 0 :=
      Fp_mul_ne_zero (Fp_mul_ne_zero (Fp_mul_ne_zero hZ3_p_nz hZ3_p_nz) hZ3_p_nz) hZ3_p_nz
    have hZr_nz : toFp (rcbDbl (jacToProj p)).z ≠ 0 := by
      rw [hzr]; exact Fp_mul_ne_zero hs4_nz hZp_nz
    rw [projEq_iff_Fp]
    right
    have htj : jacToProj (jacDbl p) =
        ⟨fMul (jacDbl p).x (jacDbl p).z, (jacDbl p).y % P,
         fMul (fMul (jacDbl p).z (jacDbl p).z) (jacDbl p).z⟩ := by
      unfold jacToProj; simp only [beq_false_of_ne hZj_mod_nz, Bool.false_eq_true, ↓reduceIte]
    rw [htj]; dsimp only; simp only [toFp_fMul, toFp_mod]
    refine ⟨hZj3_nz, hZr_nz, ?_, ?_⟩
    · rw [hxj, hXj_eq, ← hzj, hxr, hzr, hXp_eq]
      exact cr_proj_cross_scaled_x (s * s * s * s) _ (toFp (jacDbl p).z) (rcbDblR bFp x y 1).2.2
    · rw [hyj, hYj_eq, ← hzj, hyr, hzr, hYp_eq]
      exact cr_proj_cross_scaled_y (s * s * s * s) _ (toFp (jacDbl p).z) (rcbDblR bFp x y 1).2.2

/-! ### Part 5: Universal `jacScaleZ` (global-Z rescaling for Shamir precomputation) -/

/-- Global-Z rescaling `(X, Y, Z) ↦ (X * s^2, Y * s^3, Z * s)`. -/
def jacScaleZ (p : JacPoint) (s : Nat) : JacPoint :=
  ⟨fMul p.x (fMul s s), fMul p.y (fMul (fMul s s) s), fMul p.z s⟩

/-- Theorem (Universal Equivalence under `jacScaleZ`):
    For EVERY `p : JacPoint` and `s : Nat` with `s % P ≠ 0`, `jacScaleZ p s` is equivalent to `p`. -/
theorem jacScaleZ_eq (p : JacPoint) (s : Nat) (hs : s % P ≠ 0) :
    jacEq (jacScaleZ p s) p = true := by
  rw [jacEq_iff_Fp]
  unfold jacScaleZ; dsimp only; simp only [toFp_fMul]
  have hsnz : toFp s ≠ 0 := toFp_ne_zero_of_mod_ne_zero hs
  by_cases hz : toFp p.z = 0
  · left; rw [hz]; exact ⟨cr_zero_mul _, rfl⟩
  · right
    refine ⟨Fp_mul_ne_zero hz hsnz, hz, ?_, ?_⟩
    · exact (cr_jacScaleZ_cross (toFp p.x) (toFp p.y) (toFp p.z) (toFp s)).1
    · exact (cr_jacScaleZ_cross (toFp p.x) (toFp p.y) (toFp p.z) (toFp s)).2

/-- Theorem (Universal Curve Closure under `jacScaleZ`):
    For EVERY `p : JacPoint` on NIST P-521 and ANY `s : Nat`, `jacScaleZ p s` lies on NIST P-521. -/
theorem jacScaleZ_onCurve (p : JacPoint) (s : Nat) (hp : jacOnCurve p = true) :
    jacOnCurve (jacScaleZ p s) = true := by
  rw [jacOnCurve_iff_Fp] at hp ⊢
  unfold jacScaleZ; dsimp only; simp only [toFp_fMul]
  rcases hp with hz | hc
  · left; rw [hz]; exact cr_zero_mul _
  · right; exact cr_jacScaleZ_onCurve bFp (toFp p.x) (toFp p.y) (toFp p.z) (toFp s) hc

/-! ### Part 6: Universal `jacAdd` (EFD `add-2007-bl`, `11M + 5S`) -/

/-- EFD `add-2007-bl` Jacobian point addition with complete edge-case handling. -/
def jacAdd (p q : JacPoint) : JacPoint :=
  let X1 := p.x % P; let Y1 := p.y % P; let Z1 := p.z % P
  let X2 := q.x % P; let Y2 := q.y % P; let Z2 := q.z % P
  if Z1 == 0 then ⟨X2, Y2, Z2⟩
  else if Z2 == 0 then ⟨X1, Y1, Z1⟩
  else
    let Z1Z1 := fMul Z1 Z1
    let Z2Z2 := fMul Z2 Z2
    let U1   := fMul X1 Z2Z2
    let U2   := fMul X2 Z1Z1
    let S1   := fMul Y1 (fMul Z2 Z2Z2)
    let S2   := fMul Y2 (fMul Z1 Z1Z1)
    let H    := fSub U2 U1
    let r    := fMul 2 (fSub S2 S1)
    if H == 0 then
      if r == 0 then jacDbl p else jacInf
    else
      let H2 := fAdd H H
      let I  := fMul H2 H2
      let J  := fMul H I
      let V  := fMul U1 I
      let X3 := fSub (fSub (fMul r r) J) (fMul 2 V)
      let Y3 := fSub (fMul r (fSub V X3)) (fMul 2 (fMul S1 J))
      let Z3 := fMul (fSub (fSub (fMul (fAdd Z1 Z2) (fAdd Z1 Z2)) Z1Z1) Z2Z2) H
      ⟨X3, Y3, Z3⟩

private theorem jacOnCurve_mod_norm (p : JacPoint) (hp : jacOnCurve p = true) :
    jacOnCurve ⟨p.x % P, p.y % P, p.z % P⟩ = true := by
  rw [jacOnCurve_iff_Fp] at hp ⊢
  dsimp only; simp only [toFp_mod]
  exact hp

private theorem jacToProj_mod_norm (p : JacPoint) :
    jacToProj ⟨p.x % P, p.y % P, p.z % P⟩ = jacToProj p := by
  unfold jacToProj; dsimp only
  simp only [Nat.mod_mod]
  unfold fMul
  simp only [Nat.mul_mod, Nat.mod_mod]

private theorem toFp_jacAdd_general (p q : JacPoint)
    (hz1 : p.z % P ≠ 0) (hz2 : q.z % P ≠ 0)
    (hH : fSub (fMul (q.x % P) (fMul (p.z % P) (p.z % P)))
               (fMul (p.x % P) (fMul (q.z % P) (q.z % P))) ≠ 0) :
    (toFp (jacAdd p q).x, toFp (jacAdd p q).y, toFp (jacAdd p q).z) =
    jacAddR (toFp p.x) (toFp p.y) (toFp p.z) (toFp q.x) (toFp q.y) (toFp q.z) := by
  unfold jacAdd jacAddR
  simp only [beq_false_of_ne hz1, beq_false_of_ne hz2, beq_false_of_ne hH,
             Bool.false_eq_true, ↓reduceIte]
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod, toFp_ofNat_2]

/-- Theorem (Universal Curve Closure for `jacAdd`):
    For EVERY pair of Jacobian points `p, q` on NIST P-521, `jacAdd p q` lies on NIST P-521. -/
theorem jacAdd_onCurve (p q : JacPoint)
    (hp : jacOnCurve p = true) (hq : jacOnCurve q = true) :
    jacOnCurve (jacAdd p q) = true := by
  by_cases hz1 : p.z % P = 0
  · unfold jacAdd; simp only [hz1, beq_self_eq_true, ↓reduceIte]
    exact jacOnCurve_mod_norm q hq
  · by_cases hz2 : q.z % P = 0
    · unfold jacAdd
      simp only [beq_false_of_ne hz1, hz2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      exact jacOnCurve_mod_norm p hp
    · let Z1Z1 := fMul (p.z % P) (p.z % P)
      let Z2Z2 := fMul (q.z % P) (q.z % P)
      let U1   := fMul (p.x % P) Z2Z2
      let U2   := fMul (q.x % P) Z1Z1
      let S1   := fMul (p.y % P) (fMul (q.z % P) Z2Z2)
      let S2   := fMul (q.y % P) (fMul (p.z % P) Z1Z1)
      let H    := fSub U2 U1
      let r    := fMul 2 (fSub S2 S1)
      by_cases hH : H = 0
      · by_cases hr : r = 0
        · have heq : jacAdd p q = jacDbl p := by
            unfold jacAdd
            simp only [beq_false_of_ne hz1, beq_false_of_ne hz2, Bool.false_eq_true, ↓reduceIte]
            change (if H == 0 then if r == 0 then jacDbl p else jacInf else _) = jacDbl p
            simp only [hH, hr, beq_self_eq_true, ↓reduceIte]
          rw [heq]; exact jacDbl_onCurve p hp
        · have heq : jacAdd p q = jacInf := by
            unfold jacAdd
            simp only [beq_false_of_ne hz1, beq_false_of_ne hz2, Bool.false_eq_true, ↓reduceIte]
            change (if H == 0 then if r == 0 then jacDbl p else jacInf else _) = jacInf
            simp only [hH, beq_self_eq_true, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
          rw [heq]; unfold jacOnCurve jacInf; dsimp only; rw [Nat.zero_mod]; rfl
      · have hz1_fp : toFp p.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz1
        have hz2_fp : toFp q.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz2
        have ⟨x1, y1, hX1, hY1, hc1, _⟩ := jac_onCurve_decomp p hp hz1_fp
        have ⟨x2, y2, hX2, hY2, hc2, _⟩ := jac_onCurve_decomp q hq hz2_fp
        have hH_fp_nz : toFp H ≠ 0 := by
          intro h0
          have hHlt : H < P := Nat.mod_lt _ P_pos
          have hv := congrArg Fin.val h0
          rw [toFp_val, Nat.mod_eq_of_lt hHlt] at hv
          exact hH hv
        have hdx_nz : x2 - x1 ≠ 0 := by
          intro h0
          have hHeq : toFp H = (x2 - x1) * (toFp p.z * toFp p.z * (toFp q.z * toFp q.z)) := by
            simp only [H, U2, U1, Z1Z1, Z2Z2, toFp_fSub, toFp_fMul, toFp_mod, hX1, hX2]
            exact cr_H_factor x1 x2 (toFp p.z) (toFp q.z)
          rw [hHeq, h0, cr_zero_mul] at hH_fp_nz
          exact hH_fp_nz rfl
        let invDx := toFp (feInvNat (x2 - x1).val)
        have hi : (x2 - x1) * invDx = 1 := Fp_mul_inv (x2 - x1) hdx_nz
        have ⟨_, _, _, _, hc3⟩ :=
          jacAddR_matches_affine bFp x1 y1 (toFp p.z) x2 y2 (toFp q.z) invDx hc1 hc2 hi
        have hfp := toFp_jacAdd_general p q hz1 hz2 hH
        have hdx := congrArg Prod.fst hfp
        have hdy := congrArg (fun t => t.2.1) hfp
        have hdz := congrArg (fun t => t.2.2) hfp
        dsimp only at hdx hdy hdz
        rw [jacOnCurve_iff_Fp]
        right
        rw [hdx, hdy, hdz, hX1, hY1, hX2, hY2]
        exact hc3

/-- Theorem (Universal Soundness of `jacAdd` against RCB Algorithm 4):
    For EVERY pair of Jacobian points `p, q` on NIST P-521, `jacToProj (jacAdd p q)` is
    projectively equivalent to `rcbAdd (jacToProj p) (jacToProj q)`. -/
theorem jacAdd_sound (p q : JacPoint)
    (hp : jacOnCurve p = true) (hq : jacOnCurve q = true) :
    projEq (jacToProj (jacAdd p q)) (rcbAdd (jacToProj p) (jacToProj q)) = true := by
  have projEq_symm : ∀ a b : ProjPoint, projEq a b = true → projEq b a = true := by
    intro a b hab
    rw [projEq_iff_Fp] at hab ⊢
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb, hx, hy⟩
    · exact Or.inl ⟨hb, ha⟩
    · exact Or.inr ⟨hb, ha, hx.symm, hy.symm⟩
  by_cases hz1 : p.z % P = 0
  · have hadd : jacAdd p q = ⟨q.x % P, q.y % P, q.z % P⟩ := by
      unfold jacAdd; simp only [hz1, beq_self_eq_true, ↓reduceIte]
    have htp : jacToProj p = projInf := by
      unfold jacToProj; simp only [hz1, beq_self_eq_true, ↓reduceIte]
    rw [hadd, jacToProj_mod_norm, htp]
    by_cases hz2 : q.z % P = 0
    · have htq : jacToProj q = projInf := by
        unfold jacToProj; simp only [hz2, beq_self_eq_true, ↓reduceIte]
      rw [htq]; exact projEq_symm _ _ rcbAdd_inf_inf
    · have hz2_fp : toFp q.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz2
      have ⟨_, y2, _, hY2, _, hy2_nz⟩ := jac_onCurve_decomp q hq hz2_fp
      have hZ2_3_nz : toFp q.z * toFp q.z * toFp q.z ≠ 0 :=
        Fp_mul_ne_zero (Fp_mul_ne_zero hz2_fp hz2_fp) hz2_fp
      have hy_tq_nz : (jacToProj q).y % P ≠ 0 := by
        unfold jacToProj; simp only [beq_false_of_ne hz2, Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
        intro h0
        have hfp0 : toFp q.y = 0 := Fin.ext h0
        rw [hY2] at hfp0
        exact Fp_mul_ne_zero hy2_nz hZ2_3_nz hfp0
      exact projEq_symm _ _ (rcbAdd_inf_left (jacToProj q) hy_tq_nz)
  · by_cases hz2 : q.z % P = 0
    · have hadd : jacAdd p q = ⟨p.x % P, p.y % P, p.z % P⟩ := by
        unfold jacAdd
        simp only [beq_false_of_ne hz1, hz2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have htq : jacToProj q = projInf := by
        unfold jacToProj; simp only [hz2, beq_self_eq_true, ↓reduceIte]
      rw [hadd, jacToProj_mod_norm, htq]
      have hz1_fp : toFp p.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz1
      have ⟨_, y1, _, hY1, _, hy1_nz⟩ := jac_onCurve_decomp p hp hz1_fp
      have hZ1_3_nz : toFp p.z * toFp p.z * toFp p.z ≠ 0 :=
        Fp_mul_ne_zero (Fp_mul_ne_zero hz1_fp hz1_fp) hz1_fp
      have hy_tp_nz : (jacToProj p).y % P ≠ 0 := by
        unfold jacToProj; simp only [beq_false_of_ne hz1, Bool.false_eq_true, ↓reduceIte, Nat.mod_mod]
        intro h0
        have hfp0 : toFp p.y = 0 := Fin.ext h0
        rw [hY1] at hfp0
        exact Fp_mul_ne_zero hy1_nz hZ1_3_nz hfp0
      exact projEq_symm _ _ (rcbAdd_inf_right (jacToProj p) hy_tp_nz)
    · have hz1_fp : toFp p.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz1
      have hz2_fp : toFp q.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz2
      have ⟨x1, y1, hX1, hY1, hc1, hy1_nz⟩ := jac_onCurve_decomp p hp hz1_fp
      have ⟨x2, y2, hX2, hY2, hc2, _⟩ := jac_onCurve_decomp q hq hz2_fp
      let Z1Z1 := fMul (p.z % P) (p.z % P)
      let Z2Z2 := fMul (q.z % P) (q.z % P)
      let U1   := fMul (p.x % P) Z2Z2
      let U2   := fMul (q.x % P) Z1Z1
      let S1   := fMul (p.y % P) (fMul (q.z % P) Z2Z2)
      let S2   := fMul (q.y % P) (fMul (p.z % P) Z1Z1)
      let H    := fSub U2 U1
      let r    := fMul 2 (fSub S2 S1)
      have hZ1_3_nz : toFp p.z * toFp p.z * toFp p.z ≠ 0 :=
        Fp_mul_ne_zero (Fp_mul_ne_zero hz1_fp hz1_fp) hz1_fp
      have hZ2_3_nz : toFp q.z * toFp q.z * toFp q.z ≠ 0 :=
        Fp_mul_ne_zero (Fp_mul_ne_zero hz2_fp hz2_fp) hz2_fp
      let s1 : Fp := toFp p.z * toFp p.z * toFp p.z
      let s2 : Fp := toFp q.z * toFp q.z * toFp q.z
      have htp_eq : jacToProj p = ⟨fMul p.x p.z, p.y % P, fMul (fMul p.z p.z) p.z⟩ := by
        unfold jacToProj; simp only [beq_false_of_ne hz1, Bool.false_eq_true, ↓reduceIte]
      have htq_eq : jacToProj q = ⟨fMul q.x q.z, q.y % P, fMul (fMul q.z q.z) q.z⟩ := by
        unfold jacToProj; simp only [beq_false_of_ne hz2, Bool.false_eq_true, ↓reduceIte]
      have hrcb_scaled :
          (toFp (rcbAdd (jacToProj p) (jacToProj q)).x,
           toFp (rcbAdd (jacToProj p) (jacToProj q)).y,
           toFp (rcbAdd (jacToProj p) (jacToProj q)).z) =
          (s1 * s1 * s2 * s2 * (rcbAddR bFp x1 y1 1 x2 y2 1).1,
           s1 * s1 * s2 * s2 * (rcbAddR bFp x1 y1 1 x2 y2 1).2.1,
           s1 * s1 * s2 * s2 * (rcbAddR bFp x1 y1 1 x2 y2 1).2.2) := by
        have hfp := toFp_rcbAdd (jacToProj p) (jacToProj q)
        rw [htp_eq, htq_eq] at hfp ⊢
        dsimp only at hfp
        simp only [toFp_fMul, toFp_mod] at hfp
        have ⟨hscX1, hscY1⟩ := cr_jacToProj_scale x1 y1 (toFp p.z)
        have ⟨hscX2, hscY2⟩ := cr_jacToProj_scale x2 y2 (toFp q.z)
        rw [hfp, hX1, hY1, hX2, hY2, hscX1, hscY1, hscX2, hscY2]
        have hhom := rcbAddR_homog bFp s1 s2 x1 y1 1 x2 y2 1
        dsimp only at hhom
        calc rcbAddR bFp (s1 * x1) (s1 * y1) s1 (s2 * x2) (s2 * y2) s2
            = rcbAddR bFp (s1 * x1) (s1 * y1) (s1 * 1) (s2 * x2) (s2 * y2) (s2 * 1) := by
                rw [cr_mul_one, cr_mul_one]
          _ = _ := hhom
      have hxr := congrArg Prod.fst hrcb_scaled
      have hyr := congrArg (fun t => t.2.1) hrcb_scaled
      have hzr := congrArg (fun t => t.2.2) hrcb_scaled
      dsimp only at hxr hyr hzr
      have hHeq : toFp H = (x2 - x1) * (toFp p.z * toFp p.z * (toFp q.z * toFp q.z)) := by
        simp only [H, U2, U1, Z1Z1, Z2Z2, toFp_fSub, toFp_fMul, toFp_mod, hX1, hX2]
        exact cr_H_factor x1 x2 (toFp p.z) (toFp q.z)
      have hreq : toFp r = (y2 - y1) * (2 * s1 * s2) := by
        simp only [r, S2, S1, Z1Z1, Z2Z2, s1, s2, toFp_fSub, toFp_fMul, toFp_mod, toFp_ofNat_2, hY1, hY2]
        exact cr_r_factor y1 y2 (toFp p.z) (toFp q.z)
      by_cases hH : H = 0
      · have hH0 : toFp H = 0 := by rw [hH]; exact toFp_zero
        rw [hHeq] at hH0
        have hz2sq : toFp p.z * toFp p.z * (toFp q.z * toFp q.z) ≠ 0 :=
          Fp_mul_ne_zero (Fp_mul_ne_zero hz1_fp hz1_fp) (Fp_mul_ne_zero hz2_fp hz2_fp)
        have hx21 : x2 - x1 = 0 := by
          rcases Fp_mul_eq_zero _ _ hH0 with h | h
          · exact h
          · exact absurd h hz2sq
        have hx_eq : x2 = x1 := (cr_sub_eq_zero_iff x2 x1).mp hx21
        rw [hx_eq] at hc2
        have hysq : (y2 - y1) * (y2 + y1) = 0 := cr_y_sq_diff bFp x1 y1 y2 hc1 hc2
        by_cases hr : r = 0
        · have hr0 : toFp r = 0 := by rw [hr]; exact toFp_zero
          rw [hreq] at hr0
          have hy21 : y2 - y1 = 0 := by
            have hfac : 2 * s1 * s2 ≠ 0 :=
              Fp_mul_ne_zero (Fp_mul_ne_zero two_ne_zero_Fp hZ1_3_nz) hZ2_3_nz
            rcases Fp_mul_eq_zero _ _ hr0 with h | h
            · exact h
            · exact absurd h hfac
          have hy_eq : y2 = y1 := (cr_sub_eq_zero_iff y2 y1).mp hy21
          have hadd : jacAdd p q = jacDbl p := by
            unfold jacAdd
            simp only [beq_false_of_ne hz1, beq_false_of_ne hz2, Bool.false_eq_true, ↓reduceIte]
            change (if H == 0 then if r == 0 then jacDbl p else jacInf else _) = jacDbl p
            simp only [hH, hr, beq_self_eq_true, ↓reduceIte]
          rw [hadd]
          have hrcb_dbl_eq : projEq (rcbDbl (jacToProj p)) (rcbAdd (jacToProj p) (jacToProj q)) = true := by
            have hd_scaled :
                (toFp (rcbDbl (jacToProj p)).x, toFp (rcbDbl (jacToProj p)).y, toFp (rcbDbl (jacToProj p)).z) =
                (s1 * s1 * s1 * s1 * (rcbDblR bFp x1 y1 1).1,
                 s1 * s1 * s1 * s1 * (rcbDblR bFp x1 y1 1).2.1,
                 s1 * s1 * s1 * s1 * (rcbDblR bFp x1 y1 1).2.2) := by
              have hfp_d := toFp_rcbDbl (jacToProj p)
              rw [htp_eq] at hfp_d ⊢
              dsimp only at hfp_d; simp only [toFp_fMul, toFp_mod] at hfp_d
              have ⟨hscX1, hscY1⟩ := cr_jacToProj_scale x1 y1 (toFp p.z)
              rw [hfp_d, hX1, hY1, hscX1, hscY1]
              have hhom := rcbDblR_homog bFp s1 x1 y1 1
              dsimp only at hhom
              calc rcbDblR bFp (s1 * x1) (s1 * y1) s1
                  = rcbDblR bFp (s1 * x1) (s1 * y1) (s1 * 1) := by rw [cr_mul_one]
                _ = _ := hhom
            have hxd := congrArg Prod.fst hd_scaled
            have hyd := congrArg (fun t => t.2.1) hd_scaled
            have hzd := congrArg (fun t => t.2.2) hd_scaled
            dsimp only at hxd hyd hzd
            have hself : rcbAddR bFp x1 y1 1 x1 y1 1 = rcbDblR bFp x1 y1 1 :=
              rcbAddR_self_eq_dbl bFp x1 y1 1 (cr_onCurveR_of_aff bFp x1 y1 hc1)
            rw [hx_eq, hy_eq, hself] at hxr hyr hzr
            have h2y_nz : (2 : Fp) * y1 ≠ 0 := Fp_mul_ne_zero two_ne_zero_Fp hy1_nz
            let inv2y := toFp (feInvNat ((2 : Fp) * y1).val)
            have hi : 2 * y1 * inv2y = 1 := Fp_mul_inv (2 * y1) h2y_nz
            have ⟨_, hZ_inv, _, _, _⟩ := cr_rcbDblR_affine_matches' bFp x1 y1 inv2y hc1 hi
            have hZd_base_nz : (rcbDblR bFp x1 y1 1).2.2 ≠ 0 := by
              intro h0; rw [h0] at hZ_inv
              exact one_ne_zero_Fp (cr_zero_mul_eq_one_contra _ hZ_inv).symm
            have hs1_4_nz : s1 * s1 * s1 * s1 ≠ 0 :=
              Fp_mul_ne_zero (Fp_mul_ne_zero (Fp_mul_ne_zero hZ1_3_nz hZ1_3_nz) hZ1_3_nz) hZ1_3_nz
            have hs12_nz : s1 * s1 * s2 * s2 ≠ 0 :=
              Fp_mul_ne_zero (Fp_mul_ne_zero (Fp_mul_ne_zero hZ1_3_nz hZ1_3_nz) hZ2_3_nz) hZ2_3_nz
            rw [projEq_iff_Fp]
            right
            rw [hxd, hyd, hzd, hxr, hyr, hzr]
            exact ⟨Fp_mul_ne_zero hs1_4_nz hZd_base_nz, Fp_mul_ne_zero hs12_nz hZd_base_nz,
                   cr_proj_scale_eq (s1 * s1 * s1 * s1) (s1 * s1 * s2 * s2) _ _,
                   cr_proj_scale_eq (s1 * s1 * s1 * s1) (s1 * s1 * s2 * s2) _ _⟩
          exact projEq_trans _ _ _ (jacDbl_sound p hp) hrcb_dbl_eq
        · have hr_fp_nz : toFp r ≠ 0 := by
            intro h0
            have hrlt : r < P := Nat.mod_lt _ P_pos
            have hv := congrArg Fin.val h0
            rw [toFp_val, Nat.mod_eq_of_lt hrlt] at hv
            exact hr hv
          have hy_ne : y2 - y1 ≠ 0 := by
            intro h0; rw [hreq, h0, cr_zero_mul] at hr_fp_nz; exact hr_fp_nz rfl
          have hy_neg : y2 = -y1 := by
            rcases Fp_mul_eq_zero _ _ hysq with h1 | h2
            · exact absurd h1 hy_ne
            · exact (cr_add_eq_zero_iff y2 y1).mp h2
          have hadd : jacAdd p q = jacInf := by
            unfold jacAdd
            simp only [beq_false_of_ne hz1, beq_false_of_ne hz2, Bool.false_eq_true, ↓reduceIte]
            change (if H == 0 then if r == 0 then jacDbl p else jacInf else _) = jacInf
            simp only [hH, beq_self_eq_true, beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
          have htinf : jacToProj jacInf = projInf := by
            unfold jacToProj jacInf; simp only [Nat.zero_mod, beq_self_eq_true, ↓reduceIte]
          rw [hadd, htinf, projEq_iff_Fp]
          left
          rw [hzr, hx_eq, hy_neg]
          have ⟨_, hz_neg⟩ := cr_rcbAddR_neg_affine' bFp x1 y1
          rw [hz_neg, cr_mul_zero]
          exact ⟨toFp_zero, rfl⟩
      · have hH_fp_nz : toFp H ≠ 0 := by
          intro h0
          have hHlt : H < P := Nat.mod_lt _ P_pos
          have hv := congrArg Fin.val h0
          rw [toFp_val, Nat.mod_eq_of_lt hHlt] at hv
          exact hH hv
        have hdx_nz : x2 - x1 ≠ 0 := by
          intro h0; rw [hHeq, h0, cr_zero_mul] at hH_fp_nz; exact hH_fp_nz rfl
        let invDx := toFp (feInvNat (x2 - x1).val)
        have hi : (x2 - x1) * invDx = 1 := Fp_mul_inv (x2 - x1) hdx_nz
        have ⟨hZj_eq, hXj_eq, hYj_eq, _, _⟩ :=
          jacAddR_matches_affine bFp x1 y1 (toFp p.z) x2 y2 (toFp q.z) invDx hc1 hc2 hi
        have ⟨hXp_eq, hYp_eq, _⟩ := cr_rcbAddR_affine_matches' bFp x1 y1 x2 y2 invDx hc1 hc2 hi
        have hZp_nz : (rcbAddR bFp x1 y1 1 x2 y2 1).2.2 ≠ 0 :=
          rcbAddR_z_ne_zero_distinct x1 y1 x2 y2 hc1 hc2 hdx_nz
        have hfp_j := toFp_jacAdd_general p q hz1 hz2 hH
        have hxj := congrArg Prod.fst hfp_j
        have hyj := congrArg (fun t => t.2.1) hfp_j
        have hzj := congrArg (fun t => t.2.2) hfp_j
        dsimp only at hxj hyj hzj
        rw [hX1, hY1, hX2, hY2] at hxj hyj hzj
        have hZj_nz : toFp (jacAdd p q).z ≠ 0 := by
          rw [hzj, hZj_eq]
          exact Fp_mul_ne_zero
            (Fp_mul_ne_zero (Fp_mul_ne_zero two_ne_zero_Fp hZ1_3_nz) hZ2_3_nz) hdx_nz
        have hZj_mod_nz : (jacAdd p q).z % P ≠ 0 := fun h => hZj_nz (Fin.ext h)
        have hZj3_nz : toFp (jacAdd p q).z * toFp (jacAdd p q).z * toFp (jacAdd p q).z ≠ 0 :=
          Fp_mul_ne_zero (Fp_mul_ne_zero hZj_nz hZj_nz) hZj_nz
        have hs12_nz : s1 * s1 * s2 * s2 ≠ 0 :=
          Fp_mul_ne_zero (Fp_mul_ne_zero (Fp_mul_ne_zero hZ1_3_nz hZ1_3_nz) hZ2_3_nz) hZ2_3_nz
        have hZr_nz : toFp (rcbAdd (jacToProj p) (jacToProj q)).z ≠ 0 := by
          rw [hzr]; exact Fp_mul_ne_zero hs12_nz hZp_nz
        rw [projEq_iff_Fp]
        right
        have htj : jacToProj (jacAdd p q) =
            ⟨fMul (jacAdd p q).x (jacAdd p q).z, (jacAdd p q).y % P,
             fMul (fMul (jacAdd p q).z (jacAdd p q).z) (jacAdd p q).z⟩ := by
          unfold jacToProj; simp only [beq_false_of_ne hZj_mod_nz, Bool.false_eq_true, ↓reduceIte]
        rw [htj]; dsimp only; simp only [toFp_fMul, toFp_mod]
        refine ⟨hZj3_nz, hZr_nz, ?_, ?_⟩
        · rw [hxj, hXj_eq, ← hzj, hxr, hzr, hXp_eq]
          exact cr_proj_cross_scaled_x (s1 * s1 * s2 * s2) _ (toFp (jacAdd p q).z)
            (rcbAddR bFp x1 y1 1 x2 y2 1).2.2
        · rw [hyj, hYj_eq, ← hzj, hyr, hzr, hYp_eq]
          exact cr_proj_cross_scaled_y (s1 * s1 * s2 * s2) _ (toFp (jacAdd p q).z)
            (rcbAddR bFp x1 y1 1 x2 y2 1).2.2

/-! ### Part 7: Universal `jacAddMixed` (EFD `madd-2007-bl`, `7M + 4S`, Jacobian + Affine) -/

/-- EFD `madd-2007-bl` mixed addition of Jacobian point `p` and affine `(x2, y2)` (`Z2 = 1`). -/
def jacAddMixed (p : JacPoint) (x2 y2 : Nat) : JacPoint :=
  let X1 := p.x % P; let Y1 := p.y % P; let Z1 := p.z % P
  let x2 := x2 % P;  let y2 := y2 % P
  if Z1 == 0 then ⟨x2, y2, 1⟩
  else
    let Z1Z1 := fMul Z1 Z1
    let U2   := fMul x2 Z1Z1
    let S2   := fMul y2 (fMul Z1 Z1Z1)
    let H    := fSub U2 X1
    let R    := fMul 2 (fSub S2 Y1)
    if H == 0 then
      if R == 0 then jacDbl p else jacInf
    else
      let HH := fMul H H
      let I  := fMul 4 HH
      let J  := fMul H I
      let V  := fMul X1 I
      let X3 := fSub (fSub (fMul R R) J) (fMul 2 V)
      let Y3 := fSub (fMul R (fSub V X3)) (fMul 2 (fMul Y1 J))
      let Z3 := fSub (fSub (fMul (fAdd Z1 H) (fAdd Z1 H)) Z1Z1) HH
      ⟨X3, Y3, Z3⟩

private theorem toFp_jacAddMixed_general (p : JacPoint) (x2 y2 : Nat)
    (hz1 : p.z % P ≠ 0)
    (hH : fSub (fMul (x2 % P) (fMul (p.z % P) (p.z % P))) (p.x % P) ≠ 0) :
    (toFp (jacAddMixed p x2 y2).x, toFp (jacAddMixed p x2 y2).y, toFp (jacAddMixed p x2 y2).z) =
    jacAddR (toFp p.x) (toFp p.y) (toFp p.z) (toFp x2) (toFp y2) 1 := by
  unfold jacAddMixed
  simp only [beq_false_of_ne hz1, beq_false_of_ne hH, Bool.false_eq_true, ↓reduceIte]
  simp only [toFp_fAdd, toFp_fSub, toFp_fMul, toFp_mod, toFp_ofNat_2, toFp_ofNat_4]
  exact cr_jacAddMixed_eq_jacAddR (toFp p.x) (toFp p.y) (toFp p.z) (toFp x2) (toFp y2)

private theorem fSub_lt (a b : Nat) : fSub a b < P := Nat.mod_lt _ P_pos
private theorem fMul_lt (a b : Nat) : fMul a b < P := Nat.mod_lt _ P_pos

private theorem jacAddMixed_H0 (p : JacPoint) (x2 y2 : Nat)
    (hz1 : p.z % P ≠ 0)
    (hH : fSub (fMul (x2 % P) (fMul (p.z % P) (p.z % P))) (p.x % P) = 0) :
    jacAddMixed p x2 y2 =
      if fMul 2 (fSub (fMul (y2 % P) (fMul (p.z % P) (fMul (p.z % P) (p.z % P)))) (p.y % P)) == 0
      then jacDbl p else jacInf := by
  unfold jacAddMixed
  simp only [beq_false_of_ne hz1, hH, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]

private theorem jacAdd_H0 (p q : JacPoint)
    (hz1 : p.z % P ≠ 0) (hz2 : q.z % P ≠ 0)
    (hH : fSub (fMul (q.x % P) (fMul (p.z % P) (p.z % P)))
               (fMul (p.x % P) (fMul (q.z % P) (q.z % P))) = 0) :
    jacAdd p q =
      if fMul 2 (fSub (fMul (q.y % P) (fMul (p.z % P) (fMul (p.z % P) (p.z % P))))
                      (fMul (p.y % P) (fMul (q.z % P) (fMul (q.z % P) (q.z % P))))) == 0
      then jacDbl p else jacInf := by
  unfold jacAdd
  simp only [beq_false_of_ne hz1, beq_false_of_ne hz2, hH, beq_self_eq_true,
             Bool.false_eq_true, ↓reduceIte]

/-- Theorem (Universal `madd-2007-bl` = `add-2007-bl` with `Z2 = 1`):
    For ALL `p : JacPoint` and `x2 y2 : Nat`, `jacAddMixed p x2 y2 = jacAdd p ⟨x2, y2, 1⟩`. -/
theorem jacAddMixed_eq_jacAdd (p : JacPoint) (x2 y2 : Nat) :
    jacAddMixed p x2 y2 = jacAdd p ⟨x2, y2, 1⟩ := by
  have h1mod : 1 % P = 1 := Nat.mod_eq_of_lt (by unfold P; omega)
  have h1nz : (1 : Nat) % P ≠ 0 := by rw [h1mod]; omega
  by_cases hz1 : p.z % P = 0
  · unfold jacAddMixed jacAdd
    simp only [hz1, beq_self_eq_true, h1mod, ↓reduceIte]
  · have hmul1 : ∀ a : Nat, fMul (a % P) (fMul 1 1) = a % P := by
      intro a; unfold fMul
      rw [Nat.mul_one, h1mod, Nat.mul_one, Nat.mod_mod]
    have hmul1_3 : ∀ a : Nat, fMul (a % P) (fMul 1 (fMul 1 1)) = a % P := by
      intro a; unfold fMul
      rw [Nat.mul_one, h1mod, Nat.mul_one, h1mod, Nat.mul_one, Nat.mod_mod]
    by_cases hH : fSub (fMul (x2 % P) (fMul (p.z % P) (p.z % P))) (p.x % P) = 0
    · have hH_add : fSub (fMul (x2 % P) (fMul (p.z % P) (p.z % P)))
                         (fMul (p.x % P) (fMul (1 % P) (1 % P))) = 0 := by
        rw [h1mod, hmul1]; exact hH
      rw [jacAddMixed_H0 p x2 y2 hz1 hH, jacAdd_H0 p ⟨x2, y2, 1⟩ hz1 h1nz hH_add]
      dsimp only
      rw [h1mod, hmul1_3]
    · have hH_add : fSub (fMul (x2 % P) (fMul (p.z % P) (p.z % P)))
                         (fMul (p.x % P) (fMul (1 % P) (1 % P))) ≠ 0 := by
        rw [h1mod, hmul1]; exact hH
      have h1 := toFp_jacAddMixed_general p x2 y2 hz1 hH
      have h2 := toFp_jacAdd_general p ⟨x2, y2, 1⟩ hz1 h1nz hH_add
      dsimp only at h2
      rw [toFp_one] at h2
      rw [← h2] at h1
      have hlt_m : (jacAddMixed p x2 y2).x < P ∧ (jacAddMixed p x2 y2).y < P ∧ (jacAddMixed p x2 y2).z < P := by
        unfold jacAddMixed
        simp only [beq_false_of_ne hz1, beq_false_of_ne hH, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fSub_lt _ _, fSub_lt _ _, fSub_lt _ _⟩
      have hlt_a : (jacAdd p ⟨x2, y2, 1⟩).x < P ∧ (jacAdd p ⟨x2, y2, 1⟩).y < P ∧ (jacAdd p ⟨x2, y2, 1⟩).z < P := by
        unfold jacAdd
        simp only [beq_false_of_ne hz1, beq_false_of_ne h1nz, beq_false_of_ne hH_add,
                   Bool.false_eq_true, ↓reduceIte]
        exact ⟨fSub_lt _ _, fSub_lt _ _, fMul_lt _ _⟩
      have hx := toFp_inj_lt hlt_m.1 hlt_a.1 (congrArg Prod.fst h1)
      have hy := toFp_inj_lt hlt_m.2.1 hlt_a.2.1 (congrArg (fun t => t.2.1) h1)
      have hz := toFp_inj_lt hlt_m.2.2 hlt_a.2.2 (congrArg (fun t => t.2.2) h1)
      cases hm : jacAddMixed p x2 y2
      cases ha : jacAdd p ⟨x2, y2, 1⟩
      rw [hm, ha] at hx hy hz
      dsimp only at hx hy hz
      subst hx; subst hy; subst hz; rfl

private theorem jacOnCurve_of_aff {x2 y2 : Nat} (h2 : onCurve x2 y2 = true) :
    jacOnCurve ⟨x2, y2, 1⟩ = true := by
  rw [jacOnCurve_iff_Fp]
  right
  dsimp only; rw [toFp_one]
  exact cr_jacOnCurveR_of_aff bFp (toFp x2) (toFp y2) (onCurve_implies_onCurveR x2 y2 h2)

private theorem jacToProj_aff_eq_on_reduced (x2 y2 : Nat) (h2 : onCurve x2 y2 = true) :
    jacToProj ⟨x2, y2, 1⟩ = ⟨x2, y2, 1⟩ := by
  have ⟨hxlt, hylt⟩ : x2 < P ∧ y2 < P := by
    unfold onCurve at h2
    exact ⟨of_decide_eq_true (by cases hh : decide (x2 < P) <;> simp [hh] at h2 ⊢),
           of_decide_eq_true (by cases hh : decide (y2 < P) <;> simp [hh] at h2 ⊢)⟩
  have h1lt : (1 : Nat) < P := by unfold P; omega
  have h1mod : (1 : Nat) % P = 1 := Nat.mod_eq_of_lt h1lt
  have h1nz : (1 : Nat) % P ≠ 0 := by rw [h1mod]; omega
  unfold jacToProj
  simp only [beq_false_of_ne h1nz, Bool.false_eq_true, ↓reduceIte]
  simp only [fMul, Nat.mul_one, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt, h1mod]

/-- Theorem (Universal Curve Closure for `jacAddMixed`):
    For EVERY Jacobian point `p` and affine point `(x2, y2)` on NIST P-521,
    `jacAddMixed p x2 y2` lies on NIST P-521. -/
theorem jacAddMixed_onCurve (p : JacPoint) (x2 y2 : Nat)
    (hp : jacOnCurve p = true) (h2 : onCurve x2 y2 = true) :
    jacOnCurve (jacAddMixed p x2 y2) = true := by
  rw [jacAddMixed_eq_jacAdd]
  exact jacAdd_onCurve p ⟨x2, y2, 1⟩ hp (jacOnCurve_of_aff h2)

/-- Theorem (Universal Soundness of `jacAddMixed` against RCB Algorithm 5):
    For EVERY Jacobian point `p` and affine point `(x2, y2)` on NIST P-521,
    `jacToProj (jacAddMixed p x2 y2)` is projectively equivalent to
    `rcbAddMixed (jacToProj p) x2 y2`. -/
theorem jacAddMixed_sound (p : JacPoint) (x2 y2 : Nat)
    (hp : jacOnCurve p = true) (h2 : onCurve x2 y2 = true) :
    projEq (jacToProj (jacAddMixed p x2 y2)) (rcbAddMixed (jacToProj p) x2 y2) = true := by
  rw [jacAddMixed_eq_jacAdd, rcbAddMixed_eq_rcbAdd, ← jacToProj_aff_eq_on_reduced x2 y2 h2]
  exact jacAdd_sound p ⟨x2, y2, 1⟩ hp (jacOnCurve_of_aff h2)

/-! ### Part 8: Universal Zero-Inversion ECDSA Jacobian X-Coordinate Check -/

theorem N_lt_P : N < P := by unfold N P; omega

theorem P_lt_2N : P < 2 * N := by unfold N P; omega

/-- Theorem (Universal Zero-Inversion ECDSA Jacobian X-Coordinate Verification):
    For EVERY finite Jacobian point `p` (`p.z % P ≠ 0`) and EVERY scalar `r < N`,
    the affine x-coordinate `xAff = X * (Z^2)^{-1} mod P` satisfies `xAff % N = r`
    if and only if either `X % P = (r * Z^2) % P` or (`r + N < P` and `X % P = ((r + N) * Z^2) % P`).
    This eliminates modular inversion from ECDSA signature verification. -/
theorem ecdsa_jac_x_check_iff (p : JacPoint) (hz : p.z % P ≠ 0) (r : Nat) (hr : r < N) :
    let z2 := fMul p.z p.z
    let xAff := fMul p.x (feInvNat z2)
    xAff % N = r ↔ (p.x % P = fMul r z2) ∨ (r + N < P ∧ p.x % P = fMul (r + N) z2) := by
  dsimp only
  generalize hz2_def : fMul p.z p.z = z2
  generalize hxAff_def : fMul p.x (feInvNat z2) = xAff
  have hz_fp : toFp p.z ≠ 0 := toFp_ne_zero_of_mod_ne_zero hz
  have hz2_fp : toFp z2 ≠ 0 := by
    rw [← hz2_def, toFp_fMul]
    exact Fp_mul_ne_zero hz_fp hz_fp
  have hz2_lt : z2 < P := by rw [← hz2_def]; exact Nat.mod_lt _ P_pos
  have hz2_inv : toFp z2 * toFp (feInvNat z2) = 1 := by
    have h := Fp_mul_inv (toFp z2) hz2_fp
    have hval : (toFp z2).val = z2 := by rw [toFp_val, Nat.mod_eq_of_lt hz2_lt]
    rwa [hval] at h
  have hxAff_lt : xAff < P := by rw [← hxAff_def]; exact Nat.mod_lt _ P_pos
  have hmul_iff : ∀ v : Nat, v < P → (xAff = v ↔ p.x % P = fMul v z2) := by
    intro v hv
    have hmul_lt : fMul v z2 < P := Nat.mod_lt _ P_pos
    constructor
    · intro hxv
      have hfp : toFp xAff = toFp v := by rw [hxv]
      have hpx : toFp p.x = toFp (fMul v z2) := by
        have h1 : toFp xAff * toFp z2 = toFp v * toFp z2 := by rw [hfp]
        have h2 : toFp xAff * toFp z2 = toFp p.x := by
          rw [← hxAff_def, toFp_fMul]
          exact cr_ecdsa_cancel_right (toFp p.x) (toFp z2) (toFp (feInvNat z2)) hz2_inv
        rw [h2] at h1
        rw [toFp_fMul]; exact h1
      have hval := congrArg Fin.val hpx
      rw [toFp_val, toFp_val, Nat.mod_eq_of_lt hmul_lt] at hval
      exact hval
    · intro hpx
      have hfp : toFp p.x = toFp (fMul v z2) := by
        apply Fin.ext; rw [toFp_val, toFp_val, Nat.mod_eq_of_lt hmul_lt]; exact hpx
      have hx_fp : toFp xAff = toFp v := by
        rw [← hxAff_def, toFp_fMul, hfp, toFp_fMul]
        exact cr_ecdsa_cancel_left (toFp v) (toFp z2) (toFp (feInvNat z2)) hz2_inv
      exact toFp_inj_lt hxAff_lt hv hx_fp
  have hr_lt_P : r < P := Nat.lt_trans hr N_lt_P
  have hP2N := P_lt_2N
  have hNpos := N_pos
  constructor
  · intro hmod
    have hdm := Nat.div_add_mod xAff N
    have hq_lt : xAff / N < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.lt_trans hxAff_lt hP2N)
    by_cases hq0 : xAff / N = 0
    · left
      rw [hq0, Nat.mul_zero, Nat.zero_add, hmod] at hdm
      exact (hmul_iff r hr_lt_P).mp hdm.symm
    · right
      have hq1 : xAff / N = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hq_lt) (Nat.pos_of_ne_zero hq0)
      rw [hq1, Nat.mul_one, hmod] at hdm
      have hxrN : xAff = r + N := by omega
      have hrN_lt_P : r + N < P := by omega
      exact ⟨hrN_lt_P, (hmul_iff (r + N) hrN_lt_P).mp hxrN⟩
  · intro hdisj
    rcases hdisj with h1 | ⟨hrN_lt_P, h2⟩
    · have hxr : xAff = r := (hmul_iff r hr_lt_P).mpr h1
      rw [hxr, Nat.mod_eq_of_lt hr]
    · have hxrN : xAff = r + N := (hmul_iff (r + N) hrN_lt_P).mpr h2
      rw [hxrN, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

end Secp521r1.Jacobian
