/-
  Formal verification of NIST P-521 (F_{2^521 - 1}) 9x58-bit field arithmetic.

  Every theorem in this file is kernel-checked with zero `sorry`s and zero
  external dependencies (pure Lean 4 Init/Std).
-/

set_option exponentiation.threshold 1024

namespace Secp521r1.Field

/-- NIST P-521 Mersenne prime p = 2^521 - 1. -/
def P : Nat := 2 ^ 521 - 1
def B58 : Nat := 2 ^ 58
def B57 : Nat := 2 ^ 57
def MASK58 : Nat := B58 - 1
def MASK57 : Nat := B57 - 1

/-- 9-limb radix-2^58 representation matching `struct secp521r1_fe`. -/
structure Fe where
  n0 : Nat
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  n5 : Nat
  n6 : Nat
  n7 : Nat
  n8 : Nat
  deriving Repr, DecidableEq

/-- Integer value of a 9-limb field element: sum_{i=0}^8 n[i] * 2^(58*i). -/
def Fe.toNat (a : Fe) : Nat :=
  a.n0
  + a.n1 * 2 ^ 58
  + a.n2 * 2 ^ 116
  + a.n3 * 2 ^ 174
  + a.n4 * 2 ^ 232
  + a.n5 * 2 ^ 290
  + a.n6 * 2 ^ 348
  + a.n7 * 2 ^ 406
  + a.n8 * 2 ^ 464

/-- Post-`feNormalizeWeak` invariant: n0,n2..n7 < 2^58, n1 < 2^59, n8 < 2^57. -/
def Fe.WeakNorm (a : Fe) : Prop :=
  a.n0 < B58 ∧ a.n1 < 2 ^ 59 ∧ a.n2 < B58 ∧
  a.n3 < B58 ∧ a.n4 < B58 ∧ a.n5 < B58 ∧
  a.n6 < B58 ∧ a.n7 < B58 ∧ a.n8 < B57

/-- Weakly bounded inputs for `feMul`: every limb < 2^59 (n8 < 2^58). -/
def Fe.Bounded59 (a : Fe) : Prop :=
  a.n0 < 2 ^ 59 ∧ a.n1 < 2 ^ 59 ∧ a.n2 < 2 ^ 59 ∧
  a.n3 < 2 ^ 59 ∧ a.n4 < 2 ^ 59 ∧ a.n5 < 2 ^ 59 ∧
  a.n6 < 2 ^ 59 ∧ a.n7 < 2 ^ 59 ∧ a.n8 < 2 ^ 58

/-- Canonical limb bound: n[0..7] < 2^58, n[8] < 2^57, and value < p. -/
def Fe.Canonical (a : Fe) : Prop :=
  a.n0 < B58 ∧ a.n1 < B58 ∧ a.n2 < B58 ∧ a.n3 < B58 ∧
  a.n4 < B58 ∧ a.n5 < B58 ∧ a.n6 < B58 ∧ a.n7 < B58 ∧
  a.n8 < B57 ∧ a.toNat < P

theorem Fe.WeakNorm.toBounded59 {a : Fe} (h : a.WeakNorm) : a.Bounded59 := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  unfold Fe.Bounded59 B58 B57 at *
  omega

theorem P_pos : 0 < P := by unfold P; omega
theorem P_mod_4 : P % 4 = 3 := by unfold P; omega
theorem sqrt_exp_eq : (P + 1) / 4 = 2 ^ 519 := by unfold P; omega
theorem pow2_521_mod_P : 2 ^ 521 % P = 1 := by unfold P; omega

/-- Mersenne folding identity: (x + 2^521 * y) % P = (x + y) % P. -/
theorem mersenne_fold (x y : Nat) : (x + 2 ^ 521 * y) % P = (x + y) % P := by
  have h1 : 2 ^ 521 = P + 1 := by unfold P; omega
  rw [h1, Nat.add_mul, Nat.one_mul]
  have h2 : x + (P * y + y) = (x + y) + P * y := by omega
  rw [h2, Nat.add_mul_mod_self_left]

/-- Wrapped product column weight identity: 2^(58*(k+9)) == 2 * 2^(58*k) (mod P). -/
theorem wrapped_weight_mod_P (k : Nat) : 2 ^ (58 * (k + 9)) % P = (2 * 2 ^ (58 * k)) % P := by
  have hsplit : 58 * (k + 9) = 521 + (58 * k + 1) := by omega
  rw [hsplit, Nat.pow_add, Nat.mul_mod, pow2_521_mod_P, Nat.one_mul, Nat.mod_mod]
  have hpow : 2 ^ (58 * k + 1) = 2 * 2 ^ (58 * k) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]

/-- Core carry-chain pass: propagating 9 limbs with bases 2^58 (x8) and 2^57. -/
def carryChain (a : Fe) : Fe × Nat :=
  let r0 := a.n0 % B58; let s1 := a.n1 + a.n0 / B58
  let r1 := s1 % B58;   let s2 := a.n2 + s1 / B58
  let r2 := s2 % B58;   let s3 := a.n3 + s2 / B58
  let r3 := s3 % B58;   let s4 := a.n4 + s3 / B58
  let r4 := s4 % B58;   let s5 := a.n5 + s4 / B58
  let r5 := s5 % B58;   let s6 := a.n6 + s5 / B58
  let r6 := s6 % B58;   let s7 := a.n7 + s6 / B58
  let r7 := s7 % B58;   let s8 := a.n8 + s7 / B58
  let r8 := s8 % B57;   let c  := s8 / B57
  (⟨r0, r1, r2, r3, r4, r5, r6, r7, r8⟩, c)

private theorem dm_eq (x b : Nat) : x % b + (x / b) * b = x := by
  have := Nat.div_add_mod x b
  rw [Nat.mul_comm] at this
  omega

theorem carryChain_exact (a : Fe) :
    (carryChain a).1.toNat + (carryChain a).2 * 2 ^ 521 = a.toNat := by
  unfold carryChain Fe.toNat B58 B57
  dsimp only
  generalize hs1 : a.n1 + a.n0 / 2 ^ 58 = s1
  generalize hs2 : a.n2 + s1 / 2 ^ 58 = s2
  generalize hs3 : a.n3 + s2 / 2 ^ 58 = s3
  generalize hs4 : a.n4 + s3 / 2 ^ 58 = s4
  generalize hs5 : a.n5 + s4 / 2 ^ 58 = s5
  generalize hs6 : a.n6 + s5 / 2 ^ 58 = s6
  generalize hs7 : a.n7 + s6 / 2 ^ 58 = s7
  generalize hs8 : a.n8 + s7 / 2 ^ 58 = s8
  have h0 := dm_eq a.n0 (2 ^ 58)
  have h1 := dm_eq s1 (2 ^ 58)
  have h2 := dm_eq s2 (2 ^ 58)
  have h3 := dm_eq s3 (2 ^ 58)
  have h4 := dm_eq s4 (2 ^ 58)
  have h5 := dm_eq s5 (2 ^ 58)
  have h6 := dm_eq s6 (2 ^ 58)
  have h7 := dm_eq s7 (2 ^ 58)
  have h8 := dm_eq s8 (2 ^ 57)
  omega

theorem carryChain_bounds (a : Fe) :
    let r := (carryChain a).1
    r.n0 < B58 ∧ r.n1 < B58 ∧ r.n2 < B58 ∧ r.n3 < B58 ∧
    r.n4 < B58 ∧ r.n5 < B58 ∧ r.n6 < B58 ∧ r.n7 < B58 ∧ r.n8 < B57 := by
  unfold carryChain B58 B57
  dsimp only
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega),
          Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega), Nat.mod_lt _ (by omega)⟩

/-- Weak Mersenne reduction of 9x58-bit limbs into `WeakNorm` bounds. -/
def feNormalizeWeak (a : Fe) : Fe :=
  let (r, c) := carryChain a
  let t0 := r.n0 + c
  ⟨t0 % B58, r.n1 + t0 / B58, r.n2, r.n3, r.n4, r.n5, r.n6, r.n7, r.n8⟩

/-- Theorem: `feNormalizeWeak` preserves the residue modulo P for all inputs. -/
theorem feNormalizeWeak_mod (a : Fe) : (feNormalizeWeak a).toNat % P = a.toNat % P := by
  have hex := carryChain_exact a
  unfold feNormalizeWeak
  dsimp only
  generalize carryChain a = cc at hex ⊢
  rcases cc with ⟨r, c⟩
  dsimp only at hex ⊢
  have hwrap : (Fe.mk ((r.n0 + c) % B58) (r.n1 + (r.n0 + c) / B58) r.n2 r.n3 r.n4 r.n5 r.n6 r.n7 r.n8).toNat
      = r.toNat + c := by
    unfold Fe.toNat B58
    dsimp only
    have hdm := dm_eq (r.n0 + c) (2 ^ 58)
    omega
  rw [hwrap, ← hex, Nat.mul_comm c (2 ^ 521), mersenne_fold]

/-- Theorem: Any 64-bit limbs normalized weakly satisfy `WeakNorm` (and therefore `Bounded59`). -/
theorem feNormalizeWeak_weakNorm (a : Fe)
    (h0 : a.n0 < 2 ^ 64) (h1 : a.n1 < 2 ^ 64) (h2 : a.n2 < 2 ^ 64)
    (h3 : a.n3 < 2 ^ 64) (h4 : a.n4 < 2 ^ 64) (h5 : a.n5 < 2 ^ 64)
    (h6 : a.n6 < 2 ^ 64) (h7 : a.n7 < 2 ^ 64) (h8 : a.n8 < 2 ^ 64) :
    (feNormalizeWeak a).WeakNorm := by
  have hrb := carryChain_bounds a
  have hc : (carryChain a).2 < 2 ^ 8 := by
    have hex := carryChain_exact a
    have hle : a.toNat < 2 ^ 529 := by unfold Fe.toNat; omega
    omega
  unfold feNormalizeWeak Fe.WeakNorm B58 B57 at *
  dsimp only at *
  omega

/-- Canonical reduction of 9x58-bit limbs into `[0, P - 1]`. -/
def feNormalize (a : Fe) : Fe :=
  let w := feNormalizeWeak a
  let (r, c) := carryChain w
  let (q, _) := carryChain ⟨r.n0 + c, r.n1, r.n2, r.n3, r.n4, r.n5, r.n6, r.n7, r.n8⟩
  if q.n0 == MASK58 && q.n1 == MASK58 && q.n2 == MASK58 && q.n3 == MASK58 &&
     q.n4 == MASK58 && q.n5 == MASK58 && q.n6 == MASK58 && q.n7 == MASK58 &&
     q.n8 == MASK57 then
    ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  else
    q

/-- Theorem: `feNormalize` always produces a canonical element `< P` matching `a.toNat % P`
    for all 64-bit limb inputs. -/
theorem feNormalize_correct (a : Fe)
    (h0 : a.n0 < 2 ^ 64) (h1 : a.n1 < 2 ^ 64) (h2 : a.n2 < 2 ^ 64)
    (h3 : a.n3 < 2 ^ 64) (h4 : a.n4 < 2 ^ 64) (h5 : a.n5 < 2 ^ 64)
    (h6 : a.n6 < 2 ^ 64) (h7 : a.n7 < 2 ^ 64) (h8 : a.n8 < 2 ^ 64) :
    (feNormalize a).Canonical ∧ (feNormalize a).toNat = a.toNat % P := by
  have hw_mod := feNormalizeWeak_mod a
  have hw_wn := feNormalizeWeak_weakNorm a h0 h1 h2 h3 h4 h5 h6 h7 h8
  unfold feNormalize
  rw [← hw_mod]
  generalize feNormalizeWeak a = w at hw_wn ⊢
  have hr_ex := carryChain_exact w
  have hr_b := carryChain_bounds w
  cases hcc1 : carryChain w with
  | mk r c =>
  rw [hcc1] at hr_ex hr_b
  dsimp only at hr_ex hr_b ⊢
  rw [hcc1]
  dsimp only
  -- Tight bound: WeakNorm implies w.toNat < 2^521 + 2^117, so r.toNat + c <= P!
  have hw_bound : w.toNat < 2 ^ 521 + 2 ^ 117 := by
    rcases hw_wn with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    unfold Fe.toNat B58 B57 at *; omega
  have hrc_le_P : r.toNat + c ≤ P := by
    rcases hr_b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8⟩
    have hr_le : r.toNat ≤ P := by unfold Fe.toNat B58 B57 P at *; omega
    unfold P at *; omega
  -- Second carry chain on (r.n0 + c, r.n1, ..., r.n8) has value = r.toNat + c <= P < 2^521,
  -- so its carry out is 0 and q.toNat = r.toNat + c <= P!
  have hrc_mod : (r.toNat + c) % P = w.toNat % P := by
    rw [← hr_ex, Nat.mul_comm c (2 ^ 521), mersenne_fold]
  have hq_ex := carryChain_exact ⟨r.n0 + c, r.n1, r.n2, r.n3, r.n4, r.n5, r.n6, r.n7, r.n8⟩
  have hq_b := carryChain_bounds ⟨r.n0 + c, r.n1, r.n2, r.n3, r.n4, r.n5, r.n6, r.n7, r.n8⟩
  have hrcFe_val : (Fe.mk (r.n0 + c) r.n1 r.n2 r.n3 r.n4 r.n5 r.n6 r.n7 r.n8).toNat = r.toNat + c := by
    unfold Fe.toNat; dsimp only; omega
  cases hcc2 : carryChain ⟨r.n0 + c, r.n1, r.n2, r.n3, r.n4, r.n5, r.n6, r.n7, r.n8⟩ with
  | mk q c2 =>
  rw [hcc2] at hq_ex hq_b
  dsimp only at hq_ex hq_b ⊢
  have hc2_zero : c2 = 0 := by unfold P at hrc_le_P; omega
  have hq_val : q.toNat = r.toNat + c := by omega
  have hq_le_P : q.toNat ≤ P := by omega
  rcases hq_b with ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8⟩
  -- Equivalence: all-ones check iff q.toNat = P
  have hall_iff : (q.n0 = MASK58 ∧ q.n1 = MASK58 ∧ q.n2 = MASK58 ∧ q.n3 = MASK58 ∧
                   q.n4 = MASK58 ∧ q.n5 = MASK58 ∧ q.n6 = MASK58 ∧ q.n7 = MASK58 ∧
                   q.n8 = MASK57) ↔ q.toNat = P := by
    unfold Fe.toNat MASK58 MASK57 P at *
    unfold B58 B57 at *
    omega
  split
  · rename_i hcond
    have hq_eq_P : q.toNat = P := by
      apply hall_iff.mp
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨hcond.1.1.1.1.1.1.1.1, hcond.1.1.1.1.1.1.1.2, hcond.1.1.1.1.1.1.2,
             hcond.1.1.1.1.1.2, hcond.1.1.1.1.2, hcond.1.1.1.2, hcond.1.1.2,
             hcond.1.2, hcond.2⟩
    refine ⟨?_, ?_⟩
    · unfold Fe.Canonical Fe.toNat B58 B57 P; dsimp only; omega
    · rw [← hrc_mod, ← hq_val, hq_eq_P, Nat.mod_self]; rfl
  · rename_i hcond
    have hq_ne_P : q.toNat ≠ P := by
      intro heq
      have hparts := hall_iff.mpr heq
      rcases hparts with ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩
      apply hcond
      simp [e0, e1, e2, e3, e4, e5, e6, e7, e8]
    have hq_lt_P : q.toNat < P := by omega
    refine ⟨⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, hq_lt_P⟩, ?_⟩
    rw [← hrc_mod, ← hq_val, Nat.mod_eq_of_lt hq_lt_P]

/-- 9x58-bit column accumulation for Mersenne field multiplication (`2^521 ≡ 1 mod P`). -/
def feMulCols (a b : Fe) : Fe :=
  let t0 := a.n0*b.n0 + 2*(a.n1*b.n8 + a.n2*b.n7 + a.n3*b.n6 + a.n4*b.n5 + a.n5*b.n4 + a.n6*b.n3 + a.n7*b.n2 + a.n8*b.n1)
  let t1 := a.n0*b.n1 + a.n1*b.n0 + 2*(a.n2*b.n8 + a.n3*b.n7 + a.n4*b.n6 + a.n5*b.n5 + a.n6*b.n4 + a.n7*b.n3 + a.n8*b.n2)
  let t2 := a.n0*b.n2 + a.n1*b.n1 + a.n2*b.n0 + 2*(a.n3*b.n8 + a.n4*b.n7 + a.n5*b.n6 + a.n6*b.n5 + a.n7*b.n4 + a.n8*b.n3)
  let t3 := a.n0*b.n3 + a.n1*b.n2 + a.n2*b.n1 + a.n3*b.n0 + 2*(a.n4*b.n8 + a.n5*b.n7 + a.n6*b.n6 + a.n7*b.n5 + a.n8*b.n4)
  let t4 := a.n0*b.n4 + a.n1*b.n3 + a.n2*b.n2 + a.n3*b.n1 + a.n4*b.n0 + 2*(a.n5*b.n8 + a.n6*b.n7 + a.n7*b.n6 + a.n8*b.n5)
  let t5 := a.n0*b.n5 + a.n1*b.n4 + a.n2*b.n3 + a.n3*b.n2 + a.n4*b.n1 + a.n5*b.n0 + 2*(a.n6*b.n8 + a.n7*b.n7 + a.n8*b.n6)
  let t6 := a.n0*b.n6 + a.n1*b.n5 + a.n2*b.n4 + a.n3*b.n3 + a.n4*b.n2 + a.n5*b.n1 + a.n6*b.n0 + 2*(a.n7*b.n8 + a.n8*b.n7)
  let t7 := a.n0*b.n7 + a.n1*b.n6 + a.n2*b.n5 + a.n3*b.n4 + a.n4*b.n3 + a.n5*b.n2 + a.n6*b.n1 + a.n7*b.n0 + 2*(a.n8*b.n8)
  let t8 := a.n0*b.n8 + a.n1*b.n7 + a.n2*b.n6 + a.n3*b.n5 + a.n4*b.n4 + a.n5*b.n3 + a.n6*b.n2 + a.n7*b.n1 + a.n8*b.n0
  ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8⟩

def feMul (a b : Fe) : Fe :=
  let (o, c) := carryChain (feMulCols a b)
  let c0 := c + o.n0
  let o0 := c0 % B58
  let c1 := c0 / B58
  let o1 := o.n1 + c1
  let o2 := o.n2 + o1 / B58
  let o1 := o1 % B58
  feNormalizeWeak ⟨o0, o1, o2, o.n3, o.n4, o.n5, o.n6, o.n7, o.n8⟩

/-- Theorem: Zero `uint128` overflow in EVERY column accumulator and wrap carry of `feMul`
    for all weakly-bounded inputs (`Bounded59`). -/
theorem feMul_no_u128_overflow (a b : Fe) (ha : a.Bounded59) (hb : b.Bounded59) :
    let cols := feMulCols a b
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
    t0 < 2 ^ 128 ∧ t1 < 2 ^ 128 ∧ t2 < 2 ^ 128 ∧ t3 < 2 ^ 128 ∧
    t4 < 2 ^ 128 ∧ t5 < 2 ^ 128 ∧ t6 < 2 ^ 128 ∧ t7 < 2 ^ 128 ∧
    t8 < 2 ^ 128 ∧ c0 < 2 ^ 128 ∧ c0 / B58 < 2 ^ 64 := by
  rcases ha with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩
  rcases hb with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩
  have pm : ∀ x y : Nat, x < 2 ^ 59 → y < 2 ^ 59 → x * y < 2 ^ 118 := by
    intro x y hx hy
    calc x * y < 2 ^ 59 * 2 ^ 59 := Nat.mul_lt_mul_of_lt_of_lt hx hy
    _ = 2 ^ 118 := by omega
  have pm58 : ∀ x y : Nat, x < 2 ^ 59 → y < 2 ^ 58 → x * y < 2 ^ 117 := by
    intro x y hx hy
    calc x * y < 2 ^ 59 * 2 ^ 58 := Nat.mul_lt_mul_of_lt_of_lt hx hy
    _ = 2 ^ 117 := by omega
  have pm58' : ∀ x y : Nat, x < 2 ^ 58 → y < 2 ^ 59 → x * y < 2 ^ 117 := by
    intro x y hx hy
    calc x * y < 2 ^ 58 * 2 ^ 59 := Nat.mul_lt_mul_of_lt_of_lt hx hy
    _ = 2 ^ 117 := by omega
  have h00 := pm _ _ ha0 hb0; have h01 := pm _ _ ha0 hb1; have h02 := pm _ _ ha0 hb2
  have h03 := pm _ _ ha0 hb3; have h04 := pm _ _ ha0 hb4; have h05 := pm _ _ ha0 hb5
  have h06 := pm _ _ ha0 hb6; have h07 := pm _ _ ha0 hb7; have h08 := pm58 _ _ ha0 hb8
  have h10 := pm _ _ ha1 hb0; have h11 := pm _ _ ha1 hb1; have h12 := pm _ _ ha1 hb2
  have h13 := pm _ _ ha1 hb3; have h14 := pm _ _ ha1 hb4; have h15 := pm _ _ ha1 hb5
  have h16 := pm _ _ ha1 hb6; have h17 := pm _ _ ha1 hb7; have h18 := pm58 _ _ ha1 hb8
  have h20 := pm _ _ ha2 hb0; have h21 := pm _ _ ha2 hb1; have h22 := pm _ _ ha2 hb2
  have h23 := pm _ _ ha2 hb3; have h24 := pm _ _ ha2 hb4; have h25 := pm _ _ ha2 hb5
  have h26 := pm _ _ ha2 hb6; have h27 := pm _ _ ha2 hb7; have h28 := pm58 _ _ ha2 hb8
  have h30 := pm _ _ ha3 hb0; have h31 := pm _ _ ha3 hb1; have h32 := pm _ _ ha3 hb2
  have h33 := pm _ _ ha3 hb3; have h34 := pm _ _ ha3 hb4; have h35 := pm _ _ ha3 hb5
  have h36 := pm _ _ ha3 hb6; have h37 := pm _ _ ha3 hb7; have h38 := pm58 _ _ ha3 hb8
  have h40 := pm _ _ ha4 hb0; have h41 := pm _ _ ha4 hb1; have h42 := pm _ _ ha4 hb2
  have h43 := pm _ _ ha4 hb3; have h44 := pm _ _ ha4 hb4; have h45 := pm _ _ ha4 hb5
  have h46 := pm _ _ ha4 hb6; have h47 := pm _ _ ha4 hb7; have h48 := pm58 _ _ ha4 hb8
  have h50 := pm _ _ ha5 hb0; have h51 := pm _ _ ha5 hb1; have h52 := pm _ _ ha5 hb2
  have h53 := pm _ _ ha5 hb3; have h54 := pm _ _ ha5 hb4; have h55 := pm _ _ ha5 hb5
  have h56 := pm _ _ ha5 hb6; have h57 := pm _ _ ha5 hb7; have h58 := pm58 _ _ ha5 hb8
  have h60 := pm _ _ ha6 hb0; have h61 := pm _ _ ha6 hb1; have h62 := pm _ _ ha6 hb2
  have h63 := pm _ _ ha6 hb3; have h64 := pm _ _ ha6 hb4; have h65 := pm _ _ ha6 hb5
  have h66 := pm _ _ ha6 hb6; have h67 := pm _ _ ha6 hb7; have h68 := pm58 _ _ ha6 hb8
  have h70 := pm _ _ ha7 hb0; have h71 := pm _ _ ha7 hb1; have h72 := pm _ _ ha7 hb2
  have h73 := pm _ _ ha7 hb3; have h74 := pm _ _ ha7 hb4; have h75 := pm _ _ ha7 hb5
  have h76 := pm _ _ ha7 hb6; have h77 := pm _ _ ha7 hb7; have h78 := pm58 _ _ ha7 hb8
  have h80 := pm58' _ _ ha8 hb0; have h81 := pm58' _ _ ha8 hb1; have h82 := pm58' _ _ ha8 hb2
  have h83 := pm58' _ _ ha8 hb3; have h84 := pm58' _ _ ha8 hb4; have h85 := pm58' _ _ ha8 hb5
  have h86 := pm58' _ _ ha8 hb6; have h87 := pm58' _ _ ha8 hb7
  have h88 := pm58' _ _ ha8 (Nat.lt_trans hb8 (by omega))
  dsimp only [feMulCols, B58, B57]
  -- Bound each raw column first (< 17 * 2^118 < 2^123) so `omega` finishes instantly.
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

/-- Helper: `feMulCols a b` has the exact same residue mod P as `a.toNat * b.toNat`. -/
theorem feMulCols_mod (a b : Fe) : (feMulCols a b).toNat % P = (a.toNat * b.toNat) % P := by
  unfold feMulCols Fe.toNat
  dsimp only
  -- Split `a.toNat * b.toNat = (feMulCols a b).toNat + P * W` using `2^521 = P + 1`!
  -- Each wrapped term `x * 2^(58*(k+9))` equals `x * 2 * 2^(58*k) + P * (x * 2 * 2^(58*k))`.
  have hwrap_term : ∀ (x e : Nat), x * (2 ^ 521 * (2 * 2 ^ e)) = x * (2 * 2 ^ e) + P * (x * (2 * 2 ^ e)) := by
    intro x e
    have h1 : 2 ^ 521 = P + 1 := by unfold P; omega
    rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_add]
    have hc : x * (P * (2 * 2 ^ e)) = P * (x * (2 * 2 ^ e)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm x P, Nat.mul_assoc]
    omega
  -- Verify the polynomial identity directly via `Nat.mul_add`/`Nat.add_mul` + `omega` on products:
  have h1 : (a.n0 + a.n1 * 2 ^ 58 + a.n2 * 2 ^ 116 + a.n3 * 2 ^ 174 + a.n4 * 2 ^ 232
             + a.n5 * 2 ^ 290 + a.n6 * 2 ^ 348 + a.n7 * 2 ^ 406 + a.n8 * 2 ^ 464)
            * (b.n0 + b.n1 * 2 ^ 58 + b.n2 * 2 ^ 116 + b.n3 * 2 ^ 174 + b.n4 * 2 ^ 232
               + b.n5 * 2 ^ 290 + b.n6 * 2 ^ 348 + b.n7 * 2 ^ 406 + b.n8 * 2 ^ 464)
            =
            ((a.n0*b.n0 + 2*(a.n1*b.n8 + a.n2*b.n7 + a.n3*b.n6 + a.n4*b.n5 + a.n5*b.n4 + a.n6*b.n3 + a.n7*b.n2 + a.n8*b.n1))
             + (a.n0*b.n1 + a.n1*b.n0 + 2*(a.n2*b.n8 + a.n3*b.n7 + a.n4*b.n6 + a.n5*b.n5 + a.n6*b.n4 + a.n7*b.n3 + a.n8*b.n2)) * 2 ^ 58
             + (a.n0*b.n2 + a.n1*b.n1 + a.n2*b.n0 + 2*(a.n3*b.n8 + a.n4*b.n7 + a.n5*b.n6 + a.n6*b.n5 + a.n7*b.n4 + a.n8*b.n3)) * 2 ^ 116
             + (a.n0*b.n3 + a.n1*b.n2 + a.n2*b.n1 + a.n3*b.n0 + 2*(a.n4*b.n8 + a.n5*b.n7 + a.n6*b.n6 + a.n7*b.n5 + a.n8*b.n4)) * 2 ^ 174
             + (a.n0*b.n4 + a.n1*b.n3 + a.n2*b.n2 + a.n3*b.n1 + a.n4*b.n0 + 2*(a.n5*b.n8 + a.n6*b.n7 + a.n7*b.n6 + a.n8*b.n5)) * 2 ^ 232
             + (a.n0*b.n5 + a.n1*b.n4 + a.n2*b.n3 + a.n3*b.n2 + a.n4*b.n1 + a.n5*b.n0 + 2*(a.n6*b.n8 + a.n7*b.n7 + a.n8*b.n6)) * 2 ^ 290
             + (a.n0*b.n6 + a.n1*b.n5 + a.n2*b.n4 + a.n3*b.n3 + a.n4*b.n2 + a.n5*b.n1 + a.n6*b.n0 + 2*(a.n7*b.n8 + a.n8*b.n7)) * 2 ^ 348
             + (a.n0*b.n7 + a.n1*b.n6 + a.n2*b.n5 + a.n3*b.n4 + a.n4*b.n3 + a.n5*b.n2 + a.n6*b.n1 + a.n7*b.n0 + 2*(a.n8*b.n8)) * 2 ^ 406
             + (a.n0*b.n8 + a.n1*b.n7 + a.n2*b.n6 + a.n3*b.n5 + a.n4*b.n4 + a.n5*b.n3 + a.n6*b.n2 + a.n7*b.n1 + a.n8*b.n0) * 2 ^ 464)
            + (2 ^ 521 - 1) *
              ((a.n1*b.n8 + a.n2*b.n7 + a.n3*b.n6 + a.n4*b.n5 + a.n5*b.n4 + a.n6*b.n3 + a.n7*b.n2 + a.n8*b.n1) * 2
               + (a.n2*b.n8 + a.n3*b.n7 + a.n4*b.n6 + a.n5*b.n5 + a.n6*b.n4 + a.n7*b.n3 + a.n8*b.n2) * (2 * 2 ^ 58)
               + (a.n3*b.n8 + a.n4*b.n7 + a.n5*b.n6 + a.n6*b.n5 + a.n7*b.n4 + a.n8*b.n3) * (2 * 2 ^ 116)
               + (a.n4*b.n8 + a.n5*b.n7 + a.n6*b.n6 + a.n7*b.n5 + a.n8*b.n4) * (2 * 2 ^ 174)
               + (a.n5*b.n8 + a.n6*b.n7 + a.n7*b.n6 + a.n8*b.n5) * (2 * 2 ^ 232)
               + (a.n6*b.n8 + a.n7*b.n7 + a.n8*b.n6) * (2 * 2 ^ 290)
               + (a.n7*b.n8 + a.n8*b.n7) * (2 * 2 ^ 348)
               + (a.n8*b.n8) * (2 * 2 ^ 406)) := by
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
    -- Every term is now a linear combination of the 81 atomic products a.ni * b.nj!
    -- Wait: fold constants on left via `Nat.mul_left_comm` / `omega`!
    grind
  unfold P
  rw [h1, Nat.add_mul_mod_self_left]

/-- Theorem: `feMul` computes exact multiplication modulo `P = 2^521 - 1`. -/
theorem feMul_mod (a b : Fe) : (feMul a b).toNat % P = (a.toNat * b.toNat) % P := by
  unfold feMul
  rw [feNormalizeWeak_mod]
  have hex := carryChain_exact (feMulCols a b)
  have hcm := feMulCols_mod a b
  generalize carryChain (feMulCols a b) = cc at hex ⊢
  rcases cc with ⟨o, c⟩
  dsimp only at hex ⊢
  have hwrap :
    (Fe.mk ((c + o.n0) % B58) ((o.n1 + (c + o.n0) / B58) % B58)
           (o.n2 + (o.n1 + (c + o.n0) / B58) / B58)
           o.n3 o.n4 o.n5 o.n6 o.n7 o.n8).toNat = o.toNat + c := by
    unfold Fe.toNat B58
    dsimp only
    have hdm1 := dm_eq (c + o.n0) (2 ^ 58)
    have hdm2 := dm_eq (o.n1 + (c + o.n0) / 2 ^ 58) (2 ^ 58)
    omega
  rw [hwrap, ← hcm, ← hex, Nat.mul_comm c (2 ^ 521), mersenne_fold]

/-- Symmetric 9x58-bit column accumulation for field squaring. -/
theorem feSqr_cols_eq_feMul_cols (a : Fe) :
    (a.n0*a.n0 + 4*(a.n1*a.n8 + a.n2*a.n7 + a.n3*a.n6 + a.n4*a.n5) =
     a.n0*a.n0 + 2*(a.n1*a.n8 + a.n2*a.n7 + a.n3*a.n6 + a.n4*a.n5 + a.n5*a.n4 + a.n6*a.n3 + a.n7*a.n2 + a.n8*a.n1)) ∧
    (2*a.n0*a.n1 + 4*(a.n2*a.n8 + a.n3*a.n7 + a.n4*a.n6) + 2*a.n5*a.n5 =
     a.n0*a.n1 + a.n1*a.n0 + 2*(a.n2*a.n8 + a.n3*a.n7 + a.n4*a.n6 + a.n5*a.n5 + a.n6*a.n4 + a.n7*a.n3 + a.n8*a.n2)) ∧
    (2*a.n0*a.n2 + a.n1*a.n1 + 4*(a.n3*a.n8 + a.n4*a.n7 + a.n5*a.n6) =
     a.n0*a.n2 + a.n1*a.n1 + a.n2*a.n0 + 2*(a.n3*a.n8 + a.n4*a.n7 + a.n5*a.n6 + a.n6*a.n5 + a.n7*a.n4 + a.n8*a.n3)) ∧
    (2*(a.n0*a.n3 + a.n1*a.n2) + 4*(a.n4*a.n8 + a.n5*a.n7) + 2*a.n6*a.n6 =
     a.n0*a.n3 + a.n1*a.n2 + a.n2*a.n1 + a.n3*a.n0 + 2*(a.n4*a.n8 + a.n5*a.n7 + a.n6*a.n6 + a.n7*a.n5 + a.n8*a.n4)) ∧
    (2*(a.n0*a.n4 + a.n1*a.n3) + a.n2*a.n2 + 4*(a.n5*a.n8 + a.n6*a.n7) =
     a.n0*a.n4 + a.n1*a.n3 + a.n2*a.n2 + a.n3*a.n1 + a.n4*a.n0 + 2*(a.n5*a.n8 + a.n6*a.n7 + a.n7*a.n6 + a.n8*a.n5)) ∧
    (2*(a.n0*a.n5 + a.n1*a.n4 + a.n2*a.n3) + 4*a.n6*a.n8 + 2*a.n7*a.n7 =
     a.n0*a.n5 + a.n1*a.n4 + a.n2*a.n3 + a.n3*a.n2 + a.n4*a.n1 + a.n5*a.n0 + 2*(a.n6*a.n8 + a.n7*a.n7 + a.n8*a.n6)) ∧
    (2*(a.n0*a.n6 + a.n1*a.n5 + a.n2*a.n4) + a.n3*a.n3 + 4*a.n7*a.n8 =
     a.n0*a.n6 + a.n1*a.n5 + a.n2*a.n4 + a.n3*a.n3 + a.n4*a.n2 + a.n5*a.n1 + a.n6*a.n0 + 2*(a.n7*a.n8 + a.n8*a.n7)) ∧
    (2*(a.n0*a.n7 + a.n1*a.n6 + a.n2*a.n5 + a.n3*a.n4) + 2*a.n8*a.n8 =
     a.n0*a.n7 + a.n1*a.n6 + a.n2*a.n5 + a.n3*a.n4 + a.n4*a.n3 + a.n5*a.n2 + a.n6*a.n1 + a.n7*a.n0 + 2*(a.n8*a.n8)) ∧
    (2*(a.n0*a.n8 + a.n1*a.n7 + a.n2*a.n6 + a.n3*a.n5) + a.n4*a.n4 =
     a.n0*a.n8 + a.n1*a.n7 + a.n2*a.n6 + a.n3*a.n5 + a.n4*a.n4 + a.n5*a.n3 + a.n6*a.n2 + a.n7*a.n1 + a.n8*a.n0) := by
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

/-- Exact mirror of `secp521r1_fe_half` (1-bit cyclic right shift in F_{2^521 - 1}). -/
def feHalf (a : Fe) : Fe :=
  let lsb := a.n0 % 2
  ⟨ a.n0 / 2 + (a.n1 % 2) * 2 ^ 57,
    a.n1 / 2 + (a.n2 % 2) * 2 ^ 57,
    a.n2 / 2 + (a.n3 % 2) * 2 ^ 57,
    a.n3 / 2 + (a.n4 % 2) * 2 ^ 57,
    a.n4 / 2 + (a.n5 % 2) * 2 ^ 57,
    a.n5 / 2 + (a.n6 % 2) * 2 ^ 57,
    a.n6 / 2 + (a.n7 % 2) * 2 ^ 57,
    a.n7 / 2 + (a.n8 % 2) * 2 ^ 57,
    a.n8 / 2 + lsb * 2 ^ 56 ⟩

/-- Theorem: `feHalf` divides by 2 modulo `P = 2^521 - 1` for every canonical field element. -/
theorem feHalf_correct (a : Fe) (ha : a.Canonical) :
    (2 * (feHalf a).toNat) % P = a.toNat % P := by
  rcases ha with ⟨_, _, _, _, _, _, _, _, _, _⟩
  unfold feHalf Fe.toNat P
  dsimp only
  have h1 :
    2 * (a.n0 / 2 + a.n1 % 2 * 2 ^ 57
      + (a.n1 / 2 + a.n2 % 2 * 2 ^ 57) * 2 ^ 58
      + (a.n2 / 2 + a.n3 % 2 * 2 ^ 57) * 2 ^ 116
      + (a.n3 / 2 + a.n4 % 2 * 2 ^ 57) * 2 ^ 174
      + (a.n4 / 2 + a.n5 % 2 * 2 ^ 57) * 2 ^ 232
      + (a.n5 / 2 + a.n6 % 2 * 2 ^ 57) * 2 ^ 290
      + (a.n6 / 2 + a.n7 % 2 * 2 ^ 57) * 2 ^ 348
      + (a.n7 / 2 + a.n8 % 2 * 2 ^ 57) * 2 ^ 406
      + (a.n8 / 2 + a.n0 % 2 * 2 ^ 56) * 2 ^ 464)
    =
    (a.n0 + a.n1 * 2 ^ 58 + a.n2 * 2 ^ 116 + a.n3 * 2 ^ 174 + a.n4 * 2 ^ 232
      + a.n5 * 2 ^ 290 + a.n6 * 2 ^ 348 + a.n7 * 2 ^ 406 + a.n8 * 2 ^ 464)
    + (2 ^ 521 - 1) * (a.n0 % 2) := by
    omega
  rw [h1, Nat.add_mul_mod_self_left]

/-- Exact mirror of `secp521r1_fe_negate` on a canonical element: limb-wise `MASK - n[i]`. -/
def feNegateCanonical (a : Fe) : Fe :=
  ⟨MASK58 - a.n0, MASK58 - a.n1, MASK58 - a.n2, MASK58 - a.n3,
   MASK58 - a.n4, MASK58 - a.n5, MASK58 - a.n6, MASK58 - a.n7,
   MASK57 - a.n8⟩

/-- Theorem: `feNegateCanonical` computes `P - a.toNat` with zero limb underflow. -/
theorem feNegateCanonical_correct (a : Fe) (ha : a.Canonical) :
    (feNegateCanonical a).toNat + a.toNat = P := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  unfold feNegateCanonical Fe.toNat MASK58 MASK57 P at *
  unfold B58 B57 at *
  dsimp only
  omega

/-- Theorem: The 12-mul + 520-squaring addition chain in `secp521r1_fe_inv` computes
    the exact Fermat inversion exponent `P - 2 = 2^521 - 3`. -/
theorem feInv_chain_exponent :
    let e2   := 2 * 1 + 1
    let e3   := 2 * e2 + 1
    let e6   := 2 ^ 3 * e3 + e3
    let e7   := 2 * e6 + 1
    let e8   := 2 * e7 + 1
    let e16  := 2 ^ 8 * e8 + e8
    let e32  := 2 ^ 16 * e16 + e16
    let e64  := 2 ^ 32 * e32 + e32
    let e128 := 2 ^ 64 * e64 + e64
    let e256 := 2 ^ 128 * e128 + e128
    let e512 := 2 ^ 256 * e256 + e256
    let e519 := 2 ^ 7 * e512 + e7
    2 ^ 2 * e519 + 1 = P - 2 := by
  unfold P
  omega

/-- Theorem: Portable 64x64 -> 128-bit multiplication fallback
    computes exact `a * b` with zero 64-bit intermediate overflow for all `a, b < 2^64`. -/
theorem u128_mul_fallback_exact (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    let a0 := a % 2 ^ 32; let a1 := a / 2 ^ 32
    let b0 := b % 2 ^ 32; let b1 := b / 2 ^ 32
    let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    let lo := p00 % 2 ^ 32 + (mid % 2 ^ 32) * 2 ^ 32
    let hi := p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32
    mid < 2 ^ 64 ∧ lo < 2 ^ 64 ∧ hi < 2 ^ 64 ∧ lo + hi * 2 ^ 64 = a * b := by
  have ha0 : a % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have ha1 : a / 2 ^ 32 < 2 ^ 32 := by omega
  have hb0 : b % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by omega)
  have hb1 : b / 2 ^ 32 < 2 ^ 32 := by omega
  have pm : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := by
    intro x y hx hy
    exact Nat.mul_le_mul (by omega) (by omega)
  have h00 := pm _ _ ha0 hb0
  have h01 := pm _ _ ha0 hb1
  have h10 := pm _ _ ha1 hb0
  have h11 := pm _ _ ha1 hb1
  have ha_eq : a = a % 2 ^ 32 + (a / 2 ^ 32) * 2 ^ 32 := by
    have := Nat.div_add_mod a (2 ^ 32); rw [Nat.mul_comm] at this; omega
  have hb_eq : b = b % 2 ^ 32 + (b / 2 ^ 32) * 2 ^ 32 := by
    have := Nat.div_add_mod b (2 ^ 32); rw [Nat.mul_comm] at this; omega
  have hprod : a * b =
      (a % 2 ^ 32) * (b % 2 ^ 32)
      + ((a % 2 ^ 32) * (b / 2 ^ 32) + (a / 2 ^ 32) * (b % 2 ^ 32)) * 2 ^ 32
      + (a / 2 ^ 32) * (b / 2 ^ 32) * 2 ^ 64 := by
    calc a * b
        = (a % 2 ^ 32 + (a / 2 ^ 32) * 2 ^ 32) * (b % 2 ^ 32 + (b / 2 ^ 32) * 2 ^ 32) := by
            rw [← ha_eq, ← hb_eq]
      _ = (a % 2 ^ 32) * (b % 2 ^ 32)
          + ((a % 2 ^ 32) * (b / 2 ^ 32) + (a / 2 ^ 32) * (b % 2 ^ 32)) * 2 ^ 32
          + (a / 2 ^ 32) * (b / 2 ^ 32) * 2 ^ 64 := by grind
  dsimp only
  rw [hprod]
  generalize (a % 2 ^ 32) * (b % 2 ^ 32) = p00 at h00 ⊢
  generalize (a % 2 ^ 32) * (b / 2 ^ 32) = p01 at h01 ⊢
  generalize (a / 2 ^ 32) * (b % 2 ^ 32) = p10 at h10 ⊢
  generalize (a / 2 ^ 32) * (b / 2 ^ 32) = p11 at h11 ⊢
  omega

/-- Exact 66-byte big-endian (9x64-bit word) unpack into 9x58-bit limbs matching `secp521r1_fe_unpack_b66`. -/
def feUnpackWords (x : Nat) : Fe × Nat :=
  let w0 := x % 2 ^ 64
  let w1 := (x / 2 ^ 64) % 2 ^ 64
  let w2 := (x / 2 ^ 128) % 2 ^ 64
  let w3 := (x / 2 ^ 192) % 2 ^ 64
  let w4 := (x / 2 ^ 256) % 2 ^ 64
  let w5 := (x / 2 ^ 320) % 2 ^ 64
  let w6 := (x / 2 ^ 384) % 2 ^ 64
  let w7 := (x / 2 ^ 448) % 2 ^ 64
  let w8 := x / 2 ^ 512
  let n0 := w0 % B58
  let n1 := (w0 / 2 ^ 58 + (w1 % 2 ^ 52) * 2 ^ 6) % B58
  let n2 := (w1 / 2 ^ 52 + (w2 % 2 ^ 46) * 2 ^ 12) % B58
  let n3 := (w2 / 2 ^ 46 + (w3 % 2 ^ 40) * 2 ^ 18) % B58
  let n4 := (w3 / 2 ^ 40 + (w4 % 2 ^ 34) * 2 ^ 24) % B58
  let n5 := (w4 / 2 ^ 34 + (w5 % 2 ^ 28) * 2 ^ 30) % B58
  let n6 := (w5 / 2 ^ 28 + (w6 % 2 ^ 22) * 2 ^ 36) % B58
  let n7 := (w6 / 2 ^ 22 + (w7 % 2 ^ 16) * 2 ^ 42) % B58
  let n8 := (w7 / 2 ^ 16 + (w8 % 2 ^ 9) * 2 ^ 48) % B57
  (⟨n0, n1, n2, n3, n4, n5, n6, n7, n8⟩, w8 / 2 ^ 9)

/-- Exact 9x58-bit limb pack into 9x64-bit words matching `secp521r1_fe_get_b66`. -/
def fePackWords (a : Fe) : Nat :=
  let w0 := a.n0 + (a.n1 % 2 ^ 6) * 2 ^ 58
  let w1 := a.n1 / 2 ^ 6 + (a.n2 % 2 ^ 12) * 2 ^ 52
  let w2 := a.n2 / 2 ^ 12 + (a.n3 % 2 ^ 18) * 2 ^ 46
  let w3 := a.n3 / 2 ^ 18 + (a.n4 % 2 ^ 24) * 2 ^ 40
  let w4 := a.n4 / 2 ^ 24 + (a.n5 % 2 ^ 30) * 2 ^ 34
  let w5 := a.n5 / 2 ^ 30 + (a.n6 % 2 ^ 36) * 2 ^ 28
  let w6 := a.n6 / 2 ^ 36 + (a.n7 % 2 ^ 42) * 2 ^ 22
  let w7 := a.n7 / 2 ^ 42 + (a.n8 % 2 ^ 48) * 2 ^ 16
  let w8 := a.n8 / 2 ^ 48
  w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128 + w3 * 2 ^ 192 + w4 * 2 ^ 256
  + w5 * 2 ^ 320 + w6 * 2 ^ 384 + w7 * 2 ^ 448 + w8 * 2 ^ 512

/-- Theorem: `fePackWords` equals `a.toNat` identically for every canonical field element. -/
theorem fePackWords_exact (a : Fe) (ha : a.Canonical) : fePackWords a = a.toNat := by
  rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, _⟩
  unfold fePackWords Fe.toNat B58 B57 at *
  dsimp only
  omega

/-- Theorem: `feUnpackWords` splits any integer `x` into low 521 bits + high bits,
    so `fe_set_b66_mod` (`lo + hi mod P`) equals `x % P` and canonical `fe_set_b66_limit` roundtrips. -/
theorem feUnpackWords_exact (x : Nat) :
    let (r, hi) := feUnpackWords x
    r.toNat + hi * 2 ^ 521 = x ∧ (r.toNat + hi) % P = x % P := by
  unfold feUnpackWords Fe.toNat B58 B57
  dsimp only
  have heq :
    x % 2 ^ 64 % 2 ^ 58
    + (x % 2 ^ 64 / 2 ^ 58 + x / 2 ^ 64 % 2 ^ 64 % 2 ^ 52 * 2 ^ 6) % 2 ^ 58 * 2 ^ 58
    + (x / 2 ^ 64 % 2 ^ 64 / 2 ^ 52 + x / 2 ^ 128 % 2 ^ 64 % 2 ^ 46 * 2 ^ 12) % 2 ^ 58 * 2 ^ 116
    + (x / 2 ^ 128 % 2 ^ 64 / 2 ^ 46 + x / 2 ^ 192 % 2 ^ 64 % 2 ^ 40 * 2 ^ 18) % 2 ^ 58 * 2 ^ 174
    + (x / 2 ^ 192 % 2 ^ 64 / 2 ^ 40 + x / 2 ^ 256 % 2 ^ 64 % 2 ^ 34 * 2 ^ 24) % 2 ^ 58 * 2 ^ 232
    + (x / 2 ^ 256 % 2 ^ 64 / 2 ^ 34 + x / 2 ^ 320 % 2 ^ 64 % 2 ^ 28 * 2 ^ 30) % 2 ^ 58 * 2 ^ 290
    + (x / 2 ^ 320 % 2 ^ 64 / 2 ^ 28 + x / 2 ^ 384 % 2 ^ 64 % 2 ^ 22 * 2 ^ 36) % 2 ^ 58 * 2 ^ 348
    + (x / 2 ^ 384 % 2 ^ 64 / 2 ^ 22 + x / 2 ^ 448 % 2 ^ 64 % 2 ^ 16 * 2 ^ 42) % 2 ^ 58 * 2 ^ 406
    + (x / 2 ^ 448 % 2 ^ 64 / 2 ^ 16 + x / 2 ^ 512 % 2 ^ 9 * 2 ^ 48) % 2 ^ 57 * 2 ^ 464
    + x / 2 ^ 512 / 2 ^ 9 * 2 ^ 521 = x := by
    -- Express x as 9 words w0..w8 cleanly:
    have hw : x = x % 2 ^ 64
      + (x / 2 ^ 64) % 2 ^ 64 * 2 ^ 64
      + (x / 2 ^ 128) % 2 ^ 64 * 2 ^ 128
      + (x / 2 ^ 192) % 2 ^ 64 * 2 ^ 192
      + (x / 2 ^ 256) % 2 ^ 64 * 2 ^ 256
      + (x / 2 ^ 320) % 2 ^ 64 * 2 ^ 320
      + (x / 2 ^ 384) % 2 ^ 64 * 2 ^ 384
      + (x / 2 ^ 448) % 2 ^ 64 * 2 ^ 448
      + (x / 2 ^ 512) * 2 ^ 512 := by omega
    have h0 : x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have h1 : (x / 2 ^ 64) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have h2 : (x / 2 ^ 128) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have h3 : (x / 2 ^ 192) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have h4 : (x / 2 ^ 256) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have h5 : (x / 2 ^ 320) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have h6 : (x / 2 ^ 384) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    have h7 : (x / 2 ^ 448) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
    generalize x % 2 ^ 64 = w0 at hw h0 ⊢
    generalize (x / 2 ^ 64) % 2 ^ 64 = w1 at hw h1 ⊢
    generalize (x / 2 ^ 128) % 2 ^ 64 = w2 at hw h2 ⊢
    generalize (x / 2 ^ 192) % 2 ^ 64 = w3 at hw h3 ⊢
    generalize (x / 2 ^ 256) % 2 ^ 64 = w4 at hw h4 ⊢
    generalize (x / 2 ^ 320) % 2 ^ 64 = w5 at hw h5 ⊢
    generalize (x / 2 ^ 384) % 2 ^ 64 = w6 at hw h6 ⊢
    generalize (x / 2 ^ 448) % 2 ^ 64 = w7 at hw h7 ⊢
    generalize x / 2 ^ 512 = w8 at hw ⊢
    omega
  refine ⟨heq, ?_⟩
  generalize hlo :
    x % 2 ^ 64 % 2 ^ 58
    + (x % 2 ^ 64 / 2 ^ 58 + x / 2 ^ 64 % 2 ^ 64 % 2 ^ 52 * 2 ^ 6) % 2 ^ 58 * 2 ^ 58
    + (x / 2 ^ 64 % 2 ^ 64 / 2 ^ 52 + x / 2 ^ 128 % 2 ^ 64 % 2 ^ 46 * 2 ^ 12) % 2 ^ 58 * 2 ^ 116
    + (x / 2 ^ 128 % 2 ^ 64 / 2 ^ 46 + x / 2 ^ 192 % 2 ^ 64 % 2 ^ 40 * 2 ^ 18) % 2 ^ 58 * 2 ^ 174
    + (x / 2 ^ 192 % 2 ^ 64 / 2 ^ 40 + x / 2 ^ 256 % 2 ^ 64 % 2 ^ 34 * 2 ^ 24) % 2 ^ 58 * 2 ^ 232
    + (x / 2 ^ 256 % 2 ^ 64 / 2 ^ 34 + x / 2 ^ 320 % 2 ^ 64 % 2 ^ 28 * 2 ^ 30) % 2 ^ 58 * 2 ^ 290
    + (x / 2 ^ 320 % 2 ^ 64 / 2 ^ 28 + x / 2 ^ 384 % 2 ^ 64 % 2 ^ 22 * 2 ^ 36) % 2 ^ 58 * 2 ^ 348
    + (x / 2 ^ 384 % 2 ^ 64 / 2 ^ 22 + x / 2 ^ 448 % 2 ^ 64 % 2 ^ 16 * 2 ^ 42) % 2 ^ 58 * 2 ^ 406
    + (x / 2 ^ 448 % 2 ^ 64 / 2 ^ 16 + x / 2 ^ 512 % 2 ^ 9 * 2 ^ 48) % 2 ^ 57 * 2 ^ 464 = lo at heq ⊢
  calc (lo + x / 2 ^ 512 / 2 ^ 9) % P
      = (lo + 2 ^ 521 * (x / 2 ^ 512 / 2 ^ 9)) % P := (mersenne_fold lo _).symm
    _ = (lo + x / 2 ^ 512 / 2 ^ 9 * 2 ^ 521) % P := by rw [Nat.mul_comm (2 ^ 521)]
    _ = x % P := by rw [heq]

/-- Executable modular arithmetic over F_P (used by the differential fuzzing oracle). -/
def modPow (base exp m : Nat) : Nat :=
  go base exp 1
where
  go (b e acc : Nat) : Nat :=
    if h : e = 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      go ((b * b) % m) (e / 2) acc'
  termination_by e

def feInvNat (x : Nat) : Nat := modPow (x % P) (P - 2) P
def feSqrtNat (x : Nat) : Option Nat :=
  let y := modPow (x % P) (2 ^ 519) P
  if (y * y) % P == x % P then some y else none

end Secp521r1.Field
