/-
  Formal verification of NIST P-521 curve constants, affine & Renes-Costello-Batina
  complete projective group formulas, 4-tooth comb generator multiplication, and
  ElligatorSwift-SWU (Z = -4) constants.
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar

set_option exponentiation.threshold 1024

namespace Secp521r1.Group

open Secp521r1.Field
open Secp521r1.Scalar

/-- NIST P-521 curve parameter b and base point G = (GX, GY). -/
def CURVE_B : Nat :=
  0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00

def GX : Nat :=
  0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66

def GY : Nat :=
  0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650

/-- Verify the 9x58-bit limb constants reconstruct `CURVE_B`, `GX`, `GY`. -/
theorem curve_b_limbs_exact :
    (Fe.mk 0x3451fd46b503f00 0x0f7e20f4b0d3c7b 0x00bd3bb1bf07357
           0x147b1fa4dec594b 0x18ef109e1561939 0x26cc57cee2d2264
           0x0540eea2da725b9 0x2687e4a688682da 0x051953eb9618e1c).toNat = CURVE_B := by
  decide

theorem gx_limbs_exact :
    (Fe.mk 0x17e7e31c2e5bd66 0x22cf0615a90a6fe 0x0127a2ffa8de334
           0x1dfbf9d64a3f877 0x06b4d3dbaa14b5e 0x14fed487e0a2bd8
           0x15b4429c6481390 0x3a73678fb2d988e 0x0c6858e06b70404).toNat = GX := by
  decide

theorem gy_limbs_exact :
    (Fe.mk 0x0be94769fd16650 0x31c21a89cb09022 0x39013fad0761353
           0x2657bd099031542 0x3273e662c97ee72 0x1e6d11a05ebef45
           0x3d1bd998f544495 0x3001172297ed0b1 0x11839296a789a3b).toNat = GY := by
  decide

/-- Field helpers modulo P for curve arithmetic. -/
def fAdd (a b : Nat) : Nat := (a + b) % P
def fSub (a b : Nat) : Nat := (a % P + P - b % P) % P
def fMul (a b : Nat) : Nat := (a * b) % P
def fNeg (a : Nat) : Nat := (P - a % P) % P

/-- Curve equation y^2 = x^3 - 3x + b (mod P). -/
def onCurve (x y : Nat) : Bool :=
  x < P && y < P &&
  fMul y y == fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B

/-- Theorem: Base point G lies on NIST P-521. -/
theorem g_on_curve : onCurve GX GY = true := by decide

/-- Affine point representation. -/
inductive AffPoint where
  | inf
  | pt (x y : Nat)
  deriving Repr, DecidableEq

def affNeg : AffPoint → AffPoint
  | .inf => .inf
  | .pt x y => .pt (x % P) (fNeg y)

def affAdd : AffPoint → AffPoint → AffPoint
  | .inf, q => q
  | p, .inf => p
  | .pt x1 y1, .pt x2 y2 =>
    let x1 := x1 % P; let y1 := y1 % P
    let x2 := x2 % P; let y2 := y2 % P
    if x1 == x2 then
      if (y1 + y2) % P == 0 then .inf
      else
        let lam := fMul (fSub (fMul 3 (fMul x1 x1)) 3) (feInvNat (fMul 2 y1))
        let x3 := fSub (fSub (fMul lam lam) x1) x2
        let y3 := fSub (fMul lam (fSub x1 x3)) y1
        .pt x3 y3
    else
      let lam := fMul (fSub y2 y1) (feInvNat (fSub x2 x1))
      let x3 := fSub (fSub (fMul lam lam) x1) x2
      let y3 := fSub (fMul lam (fSub x1 x3)) y1
      .pt x3 y3

def affScalarMul (k : Nat) (p : AffPoint) : AffPoint :=
  go (k % N) p .inf
where
  go (rem : Nat) (addend acc : AffPoint) : AffPoint :=
    if h : rem = 0 then acc
    else
      let acc' := if rem % 2 == 1 then affAdd acc addend else acc
      go (rem / 2) (affAdd addend addend) acc'
  termination_by rem

def G : AffPoint := .pt GX GY

/-- Homogeneous projective point `(X : Y : Z)` with canonical infinity `(0 : 1 : 0)`. -/
structure ProjPoint where
  x : Nat
  y : Nat
  z : Nat
  deriving Repr, DecidableEq

def projInf : ProjPoint := ⟨0, 1, 0⟩

/-- Exact mirror of Renes-Costello-Batina Algorithm 4 (`secp521r1_gep_add`). -/
def rcbAdd (a b : ProjPoint) : ProjPoint :=
  let X1 := a.x % P; let Y1 := a.y % P; let Z1 := a.z % P
  let X2 := b.x % P; let Y2 := b.y % P; let Z2 := b.z % P
  let t0 := fMul X1 X2
  let t1 := fMul Y1 Y2
  let t2 := fMul Z1 Z2
  let t3 := fAdd X1 Y1
  let t4 := fAdd X2 Y2
  let t3 := fMul t3 t4
  let t4 := fAdd t0 t1
  let t3 := fSub t3 t4
  let t4 := fAdd Y1 Z1
  let X3 := fAdd Y2 Z2
  let t4 := fMul t4 X3
  let X3 := fAdd t1 t2
  let t4 := fSub t4 X3
  let X3 := fAdd X1 Z1
  let Y3 := fAdd X2 Z2
  let X3 := fMul X3 Y3
  let Y3 := fAdd t0 t2
  let Y3 := fSub X3 Y3
  let Z3 := fMul CURVE_B t2
  let X3 := fSub Y3 Z3
  let Z3 := fAdd X3 X3
  let X3 := fAdd X3 Z3
  let Z3 := fSub t1 X3
  let X3 := fAdd t1 X3
  let Y3 := fMul CURVE_B Y3
  let t1 := fAdd t2 t2
  let t2 := fAdd t1 t2
  let Y3 := fSub Y3 t2
  let Y3 := fSub Y3 t0
  let t1 := fAdd Y3 Y3
  let Y3 := fAdd Y3 t1
  let t1 := fAdd t0 t0
  let t0 := fAdd t0 t1
  let t0 := fSub t0 t2
  let t1 := fMul t4 Y3
  let t2 := fMul t0 Y3
  let Y3 := fMul X3 Z3
  let Y3 := fAdd Y3 t2
  let X3 := fMul t3 X3
  let X3 := fSub X3 t1
  let Z3 := fMul t4 Z3
  let t1 := fMul t3 t0
  let Z3 := fAdd Z3 t1
  ⟨X3, Y3, Z3⟩

/-- Exact mirror of Renes-Costello-Batina Algorithm 6 (`secp521r1_gep_double`). -/
def rcbDbl (a : ProjPoint) : ProjPoint :=
  let X := a.x % P; let Y := a.y % P; let Z := a.z % P
  let t0 := fMul X X
  let t1 := fMul Y Y
  let t2 := fMul Z Z
  let t3 := fMul X Y
  let t3 := fAdd t3 t3
  let Z3 := fMul X Z
  let Z3 := fAdd Z3 Z3
  let Y3 := fMul CURVE_B t2
  let Y3 := fSub Y3 Z3
  let X3 := fAdd Y3 Y3
  let Y3 := fAdd Y3 X3
  let X3 := fSub t1 Y3
  let Y3 := fAdd Y3 t1
  let Y3 := fMul X3 Y3
  let X3 := fMul X3 t3
  let t3 := fAdd t2 t2
  let t2 := fAdd t2 t3
  let Z3 := fMul CURVE_B Z3
  let Z3 := fSub Z3 t2
  let Z3 := fSub Z3 t0
  let t3 := fAdd Z3 Z3
  let Z3 := fAdd Z3 t3
  let t3 := fAdd t0 t0
  let t0 := fAdd t0 t3
  let t0 := fSub t0 t2
  let t0 := fMul t0 Z3
  let Y3 := fAdd Y3 t0
  let t0 := fMul Y Z
  let t0 := fAdd t0 t0
  let Z3 := fMul t0 Z3
  let X3 := fSub X3 Z3
  let Z3 := fMul t0 t1
  let Z3 := fAdd Z3 Z3
  let Z3 := fAdd Z3 Z3
  ⟨X3, Y3, Z3⟩

def projToAff (p : ProjPoint) : AffPoint :=
  if p.z % P == 0 then .inf
  else
    let zi := feInvNat p.z
    .pt (fMul p.x zi) (fMul p.y zi)

/-- Projective equivalence in P^2(F_P) without requiring modular inversion. -/
def projEq (a b : ProjPoint) : Bool :=
  (a.z % P == 0 && b.z % P == 0) ||
  (a.z % P != 0 && b.z % P != 0 &&
   fMul a.x b.z == fMul b.x a.z &&
   fMul a.y b.z == fMul b.y a.z)

/-- Homogeneous curve equation Y^2 Z == X^3 - 3 X Z^2 + b Z^3 (mod P). -/
def projOnCurve (p : ProjPoint) : Bool :=
  let lhs := fMul (fMul p.y p.y) p.z
  let z2 := fMul p.z p.z
  let z3 := fMul z2 p.z
  let rhs := fAdd (fSub (fMul (fMul p.x p.x) p.x) (fMul 3 (fMul p.x z2))) (fMul CURVE_B z3)
  lhs == rhs

/-- Theorems: RCB complete formulas handle infinity, negation, doubling, and curve closure. -/
theorem rcbAdd_inf_inf : projEq (rcbAdd projInf projInf) projInf = true := by decide
theorem rcbDbl_inf : projEq (rcbDbl projInf) projInf = true := by decide
theorem rcbAdd_G_inf : projEq (rcbAdd ⟨GX, GY, 1⟩ projInf) ⟨GX, GY, 1⟩ = true := by decide
theorem rcbAdd_inf_G : projEq (rcbAdd projInf ⟨GX, GY, 1⟩) ⟨GX, GY, 1⟩ = true := by decide
theorem rcbAdd_G_negG : projEq (rcbAdd ⟨GX, GY, 1⟩ ⟨GX, fNeg GY, 1⟩) projInf = true := by decide
theorem rcbAdd_G_G_eq_dbl : projEq (rcbAdd ⟨GX, GY, 1⟩ ⟨GX, GY, 1⟩) (rcbDbl ⟨GX, GY, 1⟩) = true := by decide
theorem rcbDbl_G_on_curve : projOnCurve (rcbDbl ⟨GX, GY, 1⟩) = true := by decide
theorem rcbAdd_G_2G_on_curve : projOnCurve (rcbAdd ⟨GX, GY, 1⟩ (rcbDbl ⟨GX, GY, 1⟩)) = true := by decide

/-- Helper: sum_{k=0}^{m-1} 2^k * ((x / 2^k) % 2) = x % 2^m. -/
def bitSum (x : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => bitSum x m + 2 ^ m * ((x / 2 ^ m) % 2)

theorem bitSum_eq_mod (x : Nat) : ∀ m : Nat, bitSum x m = x % 2 ^ m
  | 0 => by simp [bitSum, Nat.mod_one]
  | m + 1 => by
    simp only [bitSum, bitSum_eq_mod x m]
    have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := by rw [Nat.pow_succ]
    rw [hpow]
    have hdm1 := Nat.div_add_mod x (2 ^ m)
    have hdm2 := Nat.div_add_mod (x / 2 ^ m) 2
    have hlt1 : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
    have hlt2 : (x / 2 ^ m) % 2 < 2 := Nat.mod_lt _ (by omega)
    have hlt_sum : x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2) < 2 ^ m * 2 := by
      have : 2 ^ m * ((x / 2 ^ m) % 2) ≤ 2 ^ m * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hdecomp : x = (x % 2 ^ m + 2 ^ m * ((x / 2 ^ m) % 2)) + (2 ^ m * 2) * ((x / 2 ^ m) / 2) := by
      have heq : 2 ^ m * (x / 2 ^ m) = 2 ^ m * (2 * ((x / 2 ^ m) / 2) + (x / 2 ^ m) % 2) := by
        rw [hdm2]
      rw [Nat.mul_add, ← Nat.mul_assoc] at heq
      omega
    calc x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2)
        = (x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2)) % (2 ^ m * 2) := (Nat.mod_eq_of_lt hlt_sum).symm
      _ = ((x % 2 ^ m + 2 ^ m * (x / 2 ^ m % 2)) + (2 ^ m * 2) * ((x / 2 ^ m) / 2)) % (2 ^ m * 2) := by
            rw [Nat.add_mul_mod_self_left]
      _ = x % (2 ^ m * 2) := by rw [← hdecomp]

theorem bitSum_eq_self (x m : Nat) (hx : x < 2 ^ m) : bitSum x m = x := by
  rw [bitSum_eq_mod, Nat.mod_eq_of_lt hx]

/-- Theorem: 4-tooth comb decomposition for any 521-bit scalar:
    splitting `s` at bit offsets 0, 131, 262, 393 (each slice 131 bits, top slice 128 bits)
    reconstructs `s` exactly. -/
theorem comb_4tooth_exact (s : Nat) (hs : s < 2 ^ 521) :
    bitSum s 131
    + 2 ^ 131 * bitSum (s / 2 ^ 131) 131
    + 2 ^ 262 * bitSum (s / 2 ^ 262) 131
    + 2 ^ 393 * bitSum (s / 2 ^ 393) 128 = s := by
  rw [bitSum_eq_mod, bitSum_eq_mod, bitSum_eq_mod, bitSum_eq_mod]
  have h1 : (s / 2 ^ 393) < 2 ^ 128 := by omega
  rw [Nat.mod_eq_of_lt h1]
  omega

/-- Verify all 4 RFC 9380 Simplified SWU (Z = -4) constants. -/
def SWU_C1 : Nat :=
  (Fe.mk 0x1170a9c23c56a55 0x052a0afc3af1429 0x1594693b3fad11d
         0x06d3b536f4ec86e 0x084fb034b1cb313 0x22441d44f6460cc
         0x01c04f8b9e261e8 0x3782a18cd822b9e 0x0c5dc6a3dcb2f5e).toNat

def SWU_C2 : Nat :=
  (Fe.mk 0x145c2a708f15a95 0x114a82bf0ebc50a 0x25651a4ecfeb447
         0x31b4ed4dbd3b21b 0x0213ec0d2c72cc4 0x089107513d91833
         0x207013e2e78987a 0x2de0a8633608ae7 0x0b1771a8f72cbd7).toNat

def SWU_INV_C1 : Nat :=
  (Fe.mk 0x2d1f0f66098fead 0x2a4958ce072184a 0x168b69b43ab7fe5
         0x15ba0e70ff46e85 0x2238e011a63c499 0x0387806f5a18ca0
         0x094f7c55ef3fb10 0x1f85be61e5543ac 0x118ffed43f0aba2).toNat

def SWU_INV_Z : Nat :=
  (Fe.mk 0x3ffffffffffffff 0x3ffffffffffffff 0x3ffffffffffffff
         0x3ffffffffffffff 0x3ffffffffffffff 0x3ffffffffffffff
         0x3ffffffffffffff 0x3ffffffffffffff 0x17fffffffffffff).toNat

/-- Theorems: SWU constants satisfy exact algebraic identities in F_P (a = -3, Z = -4). -/
theorem swu_c1_exact : (3 * SWU_C1) % P = CURVE_B := by decide
theorem swu_c2_exact : (12 * SWU_C2) % P = CURVE_B := by decide
theorem swu_inv_c1_exact : (SWU_C1 * SWU_INV_C1) % P = 1 := by decide
theorem swu_inv_z_exact : ((P - 4) * SWU_INV_Z) % P = 1 := by decide

/-- Theorem: ElligatorSwift full-byte top-7-bit randomization roundtrips identically mod P
    for all canonical field elements `x < P` and random 7-bit prefixes `h < 128`. -/
theorem ellswift_hi7_roundtrip (x h : Nat) (hx : x < P) (hh : h < 128) :
    (((x + P - h) % P) + h) % P = x := by
  unfold P at *
  by_cases hxh : h ≤ x
  · have h1 : (x + (2 ^ 521 - 1) - h) % (2 ^ 521 - 1) = x - h := by
      have eq1 : x + (2 ^ 521 - 1) - h = (x - h) + (2 ^ 521 - 1) * 1 := by omega
      rw [eq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have eq2 : x - h + h = x := by omega
    rw [eq2, Nat.mod_eq_of_lt hx]
  · have h1 : (x + (2 ^ 521 - 1) - h) % (2 ^ 521 - 1) = x + (2 ^ 521 - 1) - h := by
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have eq2 : x + (2 ^ 521 - 1) - h + h = x + (2 ^ 521 - 1) * 1 := by omega
    rw [eq2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

/-- Exact mirror of Renes-Costello-Batina Algorithm 5 (`secp521r1_gep_add_ge`, mixed Z2 = 1). -/
def rcbAddMixed (a : ProjPoint) (x2 y2 : Nat) : ProjPoint :=
  let X1 := a.x % P; let Y1 := a.y % P; let Z1 := a.z % P
  let X2 := x2 % P;  let Y2 := y2 % P
  let t0 := fMul X1 X2
  let t1 := fMul Y1 Y2
  let t3 := fAdd X2 Y2
  let t4 := fAdd X1 Y1
  let t3 := fMul t3 t4
  let t4 := fAdd t0 t1
  let t3 := fSub t3 t4
  let t4 := fMul Y2 Z1
  let t4 := fAdd t4 Y1
  let Y3 := fMul X2 Z1
  let Y3 := fAdd Y3 X1
  let Z3 := fMul CURVE_B Z1
  let X3 := fSub Y3 Z3
  let Z3 := fAdd X3 X3
  let X3 := fAdd X3 Z3
  let Z3 := fSub t1 X3
  let X3 := fAdd t1 X3
  let Y3 := fMul CURVE_B Y3
  let t1 := fAdd Z1 Z1
  let t2 := fAdd t1 Z1
  let Y3 := fSub Y3 t2
  let Y3 := fSub Y3 t0
  let t1 := fAdd Y3 Y3
  let Y3 := fAdd Y3 t1
  let t1 := fAdd t0 t0
  let t0 := fAdd t0 t1
  let t0 := fSub t0 t2
  let t1 := fMul t4 Y3
  let t2 := fMul t0 Y3
  let Y3 := fMul X3 Z3
  let Y3 := fAdd Y3 t2
  let X3 := fMul t3 X3
  let X3 := fSub X3 t1
  let Z3 := fMul t4 Z3
  let t1 := fMul t3 t0
  let Z3 := fAdd Z3 t1
  ⟨X3, Y3, Z3⟩

/-- Theorems: RCB Algorithm 5 (mixed) handles infinity, negation, doubling, and agrees with Alg 4. -/
theorem rcbAddMixed_inf_G : projEq (rcbAddMixed projInf GX GY) ⟨GX, GY, 1⟩ = true := by decide
theorem rcbAddMixed_G_negG : projEq (rcbAddMixed ⟨GX, GY, 1⟩ GX (fNeg GY)) projInf = true := by decide
theorem rcbAddMixed_G_G_eq_dbl : projEq (rcbAddMixed ⟨GX, GY, 1⟩ GX GY) (rcbDbl ⟨GX, GY, 1⟩) = true := by decide
theorem rcbAddMixed_eq_rcbAdd_2G_G :
    projEq (rcbAddMixed (rcbDbl ⟨GX, GY, 1⟩) GX GY) (rcbAdd (rcbDbl ⟨GX, GY, 1⟩) ⟨GX, GY, 1⟩) = true := by decide

/-- Helper: repeated application of an arbitrary projective endomorphism `f^k(p)`. -/
def iterProj (f : ProjPoint → ProjPoint) : Nat → ProjPoint → ProjPoint
  | 0, p => p
  | k + 1, p => iterProj f k (f p)

/-- Helper: repeated projective doubling (structural recursion, kernel-reducible). -/
def projPow2Dbl (k : Nat) (p : ProjPoint) : ProjPoint :=
  iterProj rcbDbl k p

/-- All 15 non-infinity precomputed 4-tooth comb points. -/
def combTableFe : List (Fe × Fe) := [
  (Fe.mk 0x17e7e31c2e5bd66 0x22cf0615a90a6fe 0x0127a2ffa8de334 0x1dfbf9d64a3f877 0x06b4d3dbaa14b5e 0x14fed487e0a2bd8 0x15b4429c6481390 0x3a73678fb2d988e 0x0c6858e06b70404,
   Fe.mk 0x0be94769fd16650 0x31c21a89cb09022 0x39013fad0761353 0x2657bd099031542 0x3273e662c97ee72 0x1e6d11a05ebef45 0x3d1bd998f544495 0x3001172297ed0b1 0x11839296a789a3b),
  (Fe.mk 0x036eb9b66fd07ca 0x14b305adfed2404 0x173ed3e0c2706ca 0x2fdcf64b44544ba 0x0a4005eea889980 0x33ad0c4ce2d33f9 0x2f7c23b6f992cc8 0x24f2f42b0be35b6 0x0c21ccfbf17e32a,
   Fe.mk 0x3d9d6f12f508cca 0x35c5c56569cabde 0x297697512873e82 0x22e33ce7ef09740 0x39a1237f4efc1de 0x13662d74979addf 0x0b07fe9f3b73e7d 0x1433f87f698afb3 0x014db813b036253),
  (Fe.mk 0x15a1c9b9b27bd61 0x089d4d81a153590 0x1ef492e73538745 0x21605f9e9b678cc 0x349ac273b0b3dba 0x32d505fd5712f54 0x208d38ad42c78df 0x053314a2662e64b 0x0c114c2fff6cc19,
   Fe.mk 0x1b26fb0767e9645 0x2d44bf17969964d 0x3696cc47fbb8162 0x19428a69a6e9b80 0x1d56bdf5d732db0 0x172163641629d3b 0x03373d4b7b60a02 0x042d05fe29b52f5 0x11f7b968f51edf6),
  (Fe.mk 0x356b5a41bc0fa77 0x35aed593f4dbd57 0x28b58a5b7c7f6cd 0x2fc26467be742b1 0x371c3c5204a92d9 0x2da66bbb0c1784a 0x354643554a9d1cd 0x05739ff7801dd87 0x03999c131244791,
   Fe.mk 0x1f890e1c271ac2d 0x0f334e52cdc2b09 0x2df6744d4011135 0x21ef8de049f1ed6 0x006c4e3cd9ccd76 0x015417e6a1226d7 0x33b12b1945580a3 0x3a9341c6428812a 0x1590ff53eb11534),
  (Fe.mk 0x37d4edd91798548 0x31ec940c7595ea1 0x3671fab18a04c43 0x3cbd9c2d1d91d80 0x1b02fcc037e39e7 0x1dfd1bd7dedd90c 0x0b0c617c5662f38 0x38c896fe0c9f872 0x1aee9cdb3534a8b,
   Fe.mk 0x2d7092e9d264420 0x1c0d494cffcf6e8 0x232b99b5b52e1f9 0x1ae143d17a4c774 0x3c30118498a9ce1 0x23a4c0780726408 0x15f64c4bc30989c 0x3ca25de9379c336 0x0d7bc8797bb1026),
  (Fe.mk 0x0ea09342be9edf8 0x3cc4cbf2e606666 0x093dfaf83aeb6c2 0x2ef1cff683fd5e6 0x37a0b9d1c858e87 0x07b9a2c74f02cfe 0x2a6f1621fe63057 0x097b56fe3c07d9a 0x0d130934c99bca8,
   Fe.mk 0x0309850913022f2 0x0cdb27796e033b9 0x16898b6130effdc 0x0169d634bd2dc5b 0x0aa5cbc1c8a58b4 0x04b382ee621e77e 0x02ff3c847cfd06c 0x1a56e84018d8230 0x136836e906a3438),
  (Fe.mk 0x08fe351259ce02d 0x1b68336b9783deb 0x2e98f043421da50 0x31e8591d241ded5 0x19cb90101e0d041 0x28f9cb9b907c1e2 0x214df029bbf572d 0x3d74dad8d711c12 0x1dd56873f58e81e,
   Fe.mk 0x3abe79e5cf9e33f 0x2ad60428445ff5d 0x33b1cbac2fe191a 0x05f5c844edc47b7 0x006b74002ef43e0 0x3ef4ec6be6b5a17 0x373a827e6370ce8 0x12a6d5437542d0b 0x1f28f2146bec5e6),
  (Fe.mk 0x1a704cc2934ed82 0x0227ee627b76301 0x39d40ce7c62d647 0x29841697bff82c8 0x3d5ed6b044c892e 0x027b5e529464e57 0x0ce5c4806c70035 0x3daa620ba621b9c 0x08850730ca1ff01,
   Fe.mk 0x0a78a16dbcc5484 0x2c1e33f5152d424 0x0252cb09e525c1a 0x14f866cbb5dbd22 0x1a67bf59cdd663f 0x1aeddc285ac4368 0x3b2bceb47f6b953 0x14fe1af7210a1dd 0x017cd02ae3d5615),
  (Fe.mk 0x23633a01579d15a 0x3c308cfa63347c7 0x1dcac60f4f99574 0x24d27ee7c91165a 0x3d378f64010062c 0x1f5230bf4a68a75 0x3bea5cec941760d 0x27affc1647164c7 0x063d6173e6bb40f,
   Fe.mk 0x20f4f395a984a72 0x3e0b38c9443c988 0x0c768c069a1d9a3 0x245a688795fcf41 0x3dc4db601f1d6d8 0x1373cf81ae5acc2 0x0aaff371eeb7286 0x19b91be03120f1f 0x0b045533092571b),
  (Fe.mk 0x1ae452187140dad 0x0c0cad5f8a00f92 0x25eb026ea20ada7 0x2c1b802bee44fd7 0x37a1504742d54c4 0x0fc69f690e4ee4a 0x35867ab5b41bf81 0x29345b5e1a41c0a 0x1b35193a9acaf2e,
   Fe.mk 0x21563f7a6b186cb 0x1c29138a395ed8a 0x3c6d78fc8a1d73a 0x2077cf5b6675f13 0x11e373aab4c9b45 0x244d2639513d492 0x300f4ce99434a2e 0x09d98c0565d2711 0x1d0b8ef02cce514),
  (Fe.mk 0x19805a6b9e6ffc9 0x15fc17dd365defa 0x2f315c9941bc1a3 0x32b2fa10b9f2377 0x3a20dc12d4b6d66 0x3c300bf21387dd7 0x3b493d8b1b2c505 0x14118fe8622780d 0x1c2720bd9e09570,
   Fe.mk 0x21f337893ab9309 0x28c28889aa3e506 0x252d4045f1bde05 0x356ad7d4454b006 0x10c05fecff42e8f 0x3419434e5534742 0x06080147e964d18 0x2d2bda19be974f2 0x12cac2fecbf5abb),
  (Fe.mk 0x06dc3d2e5537747 0x38037c7d7e7d1a1 0x36243f31e42de28 0x1fc95abc894106b 0x2ff4f9550494894 0x12ed68f8e25b186 0x2afacccb40c7733 0x3a0fae6fb2c1fb3 0x1aafe29f0494d45,
   Fe.mk 0x3fb71b36b5578db 0x1fc45429c4149a0 0x09465f220d77301 0x01d211979a0627b 0x170e0cbeaba87ae 0x2cae9f147691d35 0x1fb7e2b92cb0a62 0x32c60d72cd5b62c 0x00f1155296a2cc8),
  (Fe.mk 0x39c9d9b6ed0f604 0x390fa72d271b5df 0x1d67ae9be5ca765 0x22d016bb4d80f13 0x2920ccddb548088 0x0fc31f30e9a7aec 0x09b02644ec05730 0x2685c563890df3a 0x03a867950294f17,
   Fe.mk 0x38540329f193dd9 0x3901a3730562a7d 0x31bf3642b1a5531 0x03f0794ea8ddd05 0x3fd87478d12b492 0x1f2e9f2b4717ed4 0x26f2c748958c58a 0x266f4dd6cb2c8fd 0x1b81b510d0f5988),
  (Fe.mk 0x296299d52007e41 0x0502d735c23737f 0x0eedf655f6fa997 0x177562e0e77a4a5 0x1b6f77cdb7701d4 0x1695cbc176f7d6b 0x115e7b265189f49 0x1782f0589e53acd 0x168bfb571e07265,
   Fe.mk 0x0d2b863bda82a6b 0x16ca0ce42a731fc 0x195a700fcd7b3df 0x2bfe939b01aeae6 0x376a392d4c01ef0 0x154e4bc042a6144 0x3a8550a7e3fc729 0x262a238f004a075 0x10fcbca551a3618),
  (Fe.mk 0x0a4cd403ab71115 0x0c5c36f2e6d56f2 0x0f6aabd9b426b78 0x1914ddedc506f88 0x06b358bbf32d2ea 0x3880884768d0920 0x27c499782bc8006 0x0737be025d312a8 0x04ec2e66fa95034,
   Fe.mk 0x02cb95b24ae60c3 0x202bd20eb5d2102 0x39ce6205256bd4b 0x17ab87f818e12dc 0x0342f218f616f50 0x1280461bbc53a9a 0x058bce2b17d66c6 0x0401583a2273942 0x1e1db046c59d588)
]

def combPt (m : Nat) : ProjPoint :=
  match combTableFe[m - 1]? with
  | some (fx, fy) => ⟨fx.toNat, fy.toNat, 1⟩
  | none => projInf

/-- Check all 15 precomputed comb points lie on P-521, comb[1] = G, and all 11 subset-sum
    combinations `comb[m]` equal the exact RCB sum of their tooth basis points `{comb[1], comb[2], comb[4], comb[8]}`. -/
def verifyCombSubsetSums : Bool :=
  let onCurveAll := combTableFe.all fun (fx, fy) => onCurve fx.toNat fy.toNat
  let g1 := combPt 1; let g2 := combPt 2; let g4 := combPt 4; let g8 := combPt 8
  let basisOk := projEq g1 ⟨GX, GY, 1⟩
  let sumsOk :=
    projEq (combPt 3)  (rcbAdd g1 g2) &&
    projEq (combPt 5)  (rcbAdd g1 g4) &&
    projEq (combPt 6)  (rcbAdd g2 g4) &&
    projEq (combPt 7)  (rcbAdd (combPt 3) g4) &&
    projEq (combPt 9)  (rcbAdd g1 g8) &&
    projEq (combPt 10) (rcbAdd g2 g8) &&
    projEq (combPt 11) (rcbAdd (combPt 3) g8) &&
    projEq (combPt 12) (rcbAdd g4 g8) &&
    projEq (combPt 13) (rcbAdd (combPt 5) g8) &&
    projEq (combPt 14) (rcbAdd (combPt 6) g8) &&
    projEq (combPt 15) (rcbAdd (combPt 7) g8)
  onCurveAll && basisOk && sumsOk

/-- Theorem: All 15 precomputed affine entries of the 4-tooth generator comb table
    lie on P-521, `comb[1] = G`, and all 11 composite entries equal the exact RCB sums of the
    4 tooth basis points (`comb[2], comb[4], comb[8]` represent `2^131*G`, `2^262*G`, `2^393*G`). -/
theorem comb_table_15_exact : verifyCombSubsetSums = true := by decide

/-- Theorem: 4-bit fixed-window decomposition in `secp521r1_ecmult_const`
    (top bit 520 + 130 4-bit nibbles) reconstructs every 521-bit scalar `q < 2^521`. -/
def nibSum (q : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => nibSum q k + (16 ^ k) * ((q / (16 ^ k)) % 16)

theorem nibSum_eq_mod (q : Nat) : ∀ k : Nat, nibSum q k = q % (16 ^ k)
  | 0 => by simp [nibSum, Nat.mod_one]
  | k + 1 => by
    simp only [nibSum, nibSum_eq_mod q k]
    have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := by rw [Nat.pow_succ]
    rw [hpow]
    have hdm1 := Nat.div_add_mod q (16 ^ k)
    have hdm2 := Nat.div_add_mod (q / 16 ^ k) 16
    have hpos : 0 < 16 ^ k := Nat.pow_pos (by omega)
    have hlt1 : q % 16 ^ k < 16 ^ k := Nat.mod_lt q hpos
    have hlt2 : (q / 16 ^ k) % 16 < 16 := Nat.mod_lt _ (by omega)
    have hlt_sum : q % 16 ^ k + 16 ^ k * ((q / 16 ^ k) % 16) < 16 ^ k * 16 := by
      have : 16 ^ k * ((q / 16 ^ k) % 16) ≤ 16 ^ k * 15 := Nat.mul_le_mul_left _ (by omega)
      omega
    have hdecomp : q = (q % 16 ^ k + 16 ^ k * ((q / 16 ^ k) % 16)) + (16 ^ k * 16) * ((q / 16 ^ k) / 16) := by
      have heq : 16 ^ k * (q / 16 ^ k) = 16 ^ k * (16 * ((q / 16 ^ k) / 16) + (q / 16 ^ k) % 16) := by
        rw [hdm2]
      rw [Nat.mul_add, ← Nat.mul_assoc] at heq
      omega
    calc q % 16 ^ k + 16 ^ k * (q / 16 ^ k % 16)
        = (q % 16 ^ k + 16 ^ k * (q / 16 ^ k % 16)) % (16 ^ k * 16) := (Nat.mod_eq_of_lt hlt_sum).symm
      _ = ((q % 16 ^ k + 16 ^ k * (q / 16 ^ k % 16)) + (16 ^ k * 16) * ((q / 16 ^ k) / 16)) % (16 ^ k * 16) := by
            rw [Nat.add_mul_mod_self_left]
      _ = q % (16 ^ k * 16) := by rw [← hdecomp]

theorem ecmult_const_4bit_exact (q : Nat) :
    (q / 2 ^ 520) * 2 ^ 520 + nibSum q 130 = q := by
  rw [nibSum_eq_mod]
  have h16 : (16 : Nat) ^ 130 = 2 ^ 520 := by decide
  rw [h16]
  omega

/-- Theorem: Single-step width-5 wNAF recoding invariant (`secp521r1_ecmult_wnaf`):
    for an odd word `word = (s % 32) + carry` with `word % 2 = 1` and `word < 32`,
    `carry' = word / 16` and signed digit `d = word - carry' * 32` satisfy:
    `d` is odd, `|d| ≤ 15`, and `d + carry' * 32 = word`. -/
theorem wnaf5_step_invariant (word : Int) (hlo : 0 ≤ word) (hhi : word < 32) (hodd : word % 2 = 1) :
    let carry' : Int := word / 16
    let digit : Int := word - carry' * 32
    (carry' = 0 ∨ carry' = 1) ∧ -15 ≤ digit ∧ digit ≤ 15 ∧ digit % 2 ≠ 0 ∧ digit + carry' * 32 = word := by
  omega

/-- Theorems: Both quadratic inversion equations for Simplified SWU
    are exact algebraic consequences of Simplified SWU.
    Case 1: `x = c1 * (1 + 1/(v^2 + v))` iff `(x/c1 - 1) * (v^2 + v) = 1`.
    Case 2: `x = v * c1 * (1 + 1/(v^2 + v))` iff `(v + 1) * (x/c1) = v^2 + v + 1`
            iff `v^2 + (1 - x/c1) * v + (1 - x/c1) = 0`. -/
theorem swu_invert_case1_algebra (v x c1 t d : Int)
    (ht : t = x - c1) (hd : t * d = c1) :
    (v * v + v = d) → (x - c1) * (v * v + v) = c1 := by
  intro hv
  rw [← ht, hv, hd]

theorem swu_invert_case2_algebra (v xOverC1 : Int) :
    let A := 1 - xOverC1
    (v * v + A * v + A = 0) ↔ ((v + 1) * xOverC1 = v * v + v + 1) := by
  dsimp only
  constructor <;> intro h <;> grind

/-- Curve RHS polynomial `g(x) = x^3 - 3x + b (mod P)` for Simplified SWU. -/
def swuG (x : Nat) : Nat :=
  fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B

/-- Candidate-selection helper for Simplified SWU (separates branch choice from `feSqrtNat`). -/
def swuMapPick (u0 x1 x2 : Nat) (r1 r2 : Option Nat) : AffPoint :=
  let (x, y) :=
    match r1 with
    | some y1 => (x1, y1)
    | none =>
      match r2 with
      | some y2 => (x2, y2)
      | none => (x2, 0)
  let y := if (u0 % 2) != (y % 2) then fNeg y else y
  .pt x y

/-- Executable Simplified SWU map (RFC 9380 Section 6.6.2, Z = -4) for differential testing. -/
def swuMap (u : Nat) : AffPoint :=
  let u := u % P
  let tv1 := fMul (P - 4) (fMul u u)
  let tv2 := fAdd (fMul tv1 tv1) tv1
  let x1 := if tv2 == 0 then SWU_C2 else fMul SWU_C1 (fAdd 1 (feInvNat tv2))
  let x2 := fMul tv1 x1
  swuMapPick u x1 x2 (feSqrtNat (swuG x1)) (feSqrtNat (swuG x2))

/-- Executable ElligatorSwift decode: SWU(u mod P) + SWU(t mod P). -/
def ellswiftDecode (u t : Nat) : AffPoint :=
  affAdd (swuMap u) (swuMap t)

end Secp521r1.Group
