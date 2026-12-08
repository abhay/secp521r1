/-
  Formal verification of variable-time Binary Extended GCD (Stein's modular
  inversion) modulo the NIST P-521 group order N (`secp521r1_scalar_inverse_var`).

  Used exclusively on the public signature scalar `s` during ECDSA verification.
  All theorems are universally quantified over arbitrary inputs with zero `sorry`,
  zero custom axioms, and zero `native_decide`.
-/

import Secp521r1Proofs.Scalar

set_option exponentiation.threshold 1024

namespace Secp521r1.ScalarInvVar

open Secp521r1.Scalar

/-! ### Part 1: Basic arithmetic properties of N -/

/-- The NIST P-521 group order N is odd. -/
theorem N_odd : N % 2 = 1 := by unfold N; omega

/-- The NIST P-521 group order N is strictly greater than 1. -/
theorem N_gt_one : 1 < N := by unfold N; omega

/-! ### Part 2: Modular arithmetic helpers mod N -/

private theorem two_mul_cancel_mod_N (y z : Nat) (h : (2 * y) % N = (2 * z) % N) :
    y % N = z % N := by
  let k := (N + 1) / 2
  have hk : 2 * k = N + 1 := by
    have := N_odd
    omega
  have hcancel : ∀ w : Nat, (k * (2 * w)) % N = w % N := by
    intro w
    have heq : k * (2 * w) = w + N * w := by
      calc k * (2 * w)
          = (k * 2) * w := by rw [Nat.mul_assoc]
        _ = (2 * k) * w := by rw [Nat.mul_comm k 2]
        _ = (N + 1) * w := by rw [hk]
        _ = N * w + 1 * w := Nat.add_mul N 1 w
        _ = w + N * w := by rw [Nat.one_mul, Nat.add_comm]
    rw [heq, Nat.add_mul_mod_self_left]
  calc y % N
      = (k * (2 * y)) % N := (hcancel y).symm
    _ = ((k % N) * ((2 * y) % N)) % N := Nat.mul_mod k (2 * y) N
    _ = ((k % N) * ((2 * z) % N)) % N := by rw [h]
    _ = (k * (2 * z)) % N := (Nat.mul_mod k (2 * z) N).symm
    _ = z % N := hcancel z

private theorem add_cancel_right_mod_N (X Y Z W : Nat)
    (hsum : (X + Y) % N = (Z + W) % N) (hYW : Y % N = W % N) :
    X % N = Z % N := by
  have hYlt : Y % N < N := Nat.mod_lt Y N_pos
  let c := N - Y % N
  have hYc : (Y + c) % N = 0 := by
    have h2 : Y % N + c = N := by omega
    calc (Y + c) % N
        = (Y % N + c % N) % N := Nat.add_mod Y c N
      _ = (Y % N + c) % N := by rw [← Nat.add_mod, Nat.mod_add_mod]
      _ = N % N := by rw [h2]
      _ = 0 := Nat.mod_self N
  have hWc : (W + c) % N = 0 := by
    calc (W + c) % N
        = (W % N + c % N) % N := Nat.add_mod W c N
      _ = (Y % N + c % N) % N := by rw [← hYW]
      _ = (Y + c) % N := (Nat.add_mod Y c N).symm
      _ = 0 := hYc
  have h1 : (X + Y + c) % N = X % N := by
    calc (X + Y + c) % N
        = (X + (Y + c)) % N := by rw [Nat.add_assoc]
      _ = (X % N + (Y + c) % N) % N := Nat.add_mod X (Y + c) N
      _ = (X % N + 0) % N := by rw [hYc]
      _ = X % N := by rw [Nat.add_zero, Nat.mod_mod]
  have h2 : (Z + W + c) % N = Z % N := by
    calc (Z + W + c) % N
        = (Z + (W + c)) % N := by rw [Nat.add_assoc]
      _ = (Z % N + (W + c) % N) % N := Nat.add_mod Z (W + c) N
      _ = (Z % N + 0) % N := by rw [hWc]
      _ = Z % N := by rw [Nat.add_zero, Nat.mod_mod]
  calc X % N
      = (X + Y + c) % N := h1.symm
    _ = ((X + Y) % N + c % N) % N := Nat.add_mod (X + Y) c N
    _ = ((Z + W) % N + c % N) % N := by rw [hsum]
    _ = (Z + W + c) % N := (Nat.add_mod (Z + W) c N).symm
    _ = Z % N := h2

/-! ### Part 3: Modular halving and subtraction mod N -/

/-- Halving modulo odd `N` (matches the 9x64-bit limb shift-right / conditional add-N). -/
def modHalfN (x : Nat) : Nat :=
  if x % 2 == 0 then x / 2 else (x + N) / 2

theorem modHalfN_lt (x : Nat) (hx : x < N) : modHalfN x < N := by
  unfold modHalfN
  by_cases h : x % 2 = 0
  · simp [h]; omega
  · have hne : (x % 2 == 0) = false := beq_false_of_ne h
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    omega

theorem two_mul_modHalfN (x : Nat) : (2 * modHalfN x) % N = x % N := by
  unfold modHalfN
  by_cases h : x % 2 = 0
  · simp only [h, beq_self_eq_true, ↓reduceIte]
    have heq : 2 * (x / 2) = x := by omega
    rw [heq]
  · have hne : (x % 2 == 0) = false := beq_false_of_ne h
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hNodd := N_odd
    have heq : 2 * ((x + N) / 2) = x + N := by omega
    rw [heq, Nat.add_mod_right]

theorem modHalfN_mul_eq (a x u : Nat) (hu_even : u % 2 = 0) (hinv : (a * x) % N = u % N) :
    (a * modHalfN x) % N = (u / 2) % N := by
  apply two_mul_cancel_mod_N
  have h2u : 2 * (u / 2) = u := by omega
  calc (2 * (a * modHalfN x)) % N
      = (a * (2 * modHalfN x)) % N := by rw [← Nat.mul_assoc, Nat.mul_comm 2 a, Nat.mul_assoc]
    _ = ((a % N) * ((2 * modHalfN x) % N)) % N := Nat.mul_mod a (2 * modHalfN x) N
    _ = ((a % N) * (x % N)) % N := by rw [two_mul_modHalfN]
    _ = (a * x) % N := (Nat.mul_mod a x N).symm
    _ = u % N := hinv
    _ = (2 * (u / 2)) % N := by rw [h2u]

/-- Subtraction modulo `N` (matches the 9x64-bit limb borrow-conditional add-N). -/
def modSubN (x y : Nat) : Nat :=
  if x ≥ y then x - y else x + N - y

theorem modSubN_lt (x y : Nat) (hx : x < N) (hy : y < N) : modSubN x y < N := by
  unfold modSubN
  by_cases h : x ≥ y
  · simp only [h, ↓reduceIte]; omega
  · simp only [h, ↓reduceIte]; omega

private theorem modSubN_add_mod (x1 x2 : Nat) (hx2 : x2 < N) :
    (modSubN x1 x2 + x2) % N = x1 % N := by
  unfold modSubN
  by_cases h : x1 ≥ x2
  · simp only [h, ↓reduceIte]
    have heq : x1 - x2 + x2 = x1 := by omega
    rw [heq]
  · simp only [h, ↓reduceIte]
    have heq : x1 + N - x2 + x2 = x1 + N := by omega
    rw [heq, Nat.add_mod_right]

theorem modSubN_mul_eq (a x1 x2 u v : Nat)
    (huv : v ≤ u) (_hx1 : x1 < N) (hx2 : x2 < N)
    (h1 : (a * x1) % N = u % N) (h2 : (a * x2) % N = v % N) :
    (a * modSubN x1 x2) % N = (u - v) % N := by
  apply add_cancel_right_mod_N (a * modSubN x1 x2) (a * x2) (u - v) v _ h2
  have huv_eq : u - v + v = u := by omega
  calc (a * modSubN x1 x2 + a * x2) % N
      = (a * (modSubN x1 x2 + x2)) % N := by rw [← Nat.mul_add]
    _ = ((a % N) * ((modSubN x1 x2 + x2) % N)) % N := Nat.mul_mod a (modSubN x1 x2 + x2) N
    _ = ((a % N) * (x1 % N)) % N := by rw [modSubN_add_mod x1 x2 hx2]
    _ = (a * x1) % N := (Nat.mul_mod a x1 N).symm
    _ = u % N := h1
    _ = (u - v + v) % N := by rw [huv_eq]

/-! ### Part 4: Multi-bit trailing-zero shift lemma -/

/-- Iterated modular halving `x * 2^(-k) mod N`, matching a `k = ctz(u)` shift step. -/
def modHalfNIter : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => modHalfNIter k (modHalfN x)

theorem modHalfNIter_sound :
    ∀ k a x u,
      u % (2 ^ k) = 0 →
      (a * x) % N = u % N →
      (a * modHalfNIter k x) % N = (u / 2 ^ k) % N ∧ (x < N → modHalfNIter k x < N) := by
  intro k
  induction k with
  | zero =>
    intro a x u _ hinv
    simp only [modHalfNIter, Nat.pow_zero, Nat.div_one]
    exact ⟨hinv, id⟩
  | succ k ih =>
    intro a x u hdiv hinv
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hu_eq : u = 2 * (2 ^ k * (u / 2 ^ (k + 1))) := by
      have hdm := Nat.div_add_mod u (2 ^ (k + 1))
      rw [hdiv, Nat.add_zero] at hdm
      calc u = 2 ^ (k + 1) * (u / 2 ^ (k + 1)) := hdm.symm
        _ = (2 * 2 ^ k) * (u / 2 ^ (k + 1)) := by rw [hpow]
        _ = 2 * (2 ^ k * (u / 2 ^ (k + 1))) := Nat.mul_assoc 2 (2 ^ k) _
    have hu_even : u % 2 = 0 := by omega
    have hu_div2 : u / 2 = 2 ^ k * (u / 2 ^ (k + 1)) := by omega
    have hu_div2_mod : (u / 2) % (2 ^ k) = 0 := by
      rw [hu_div2, Nat.mul_mod_right]
    have hinv' : (a * modHalfN x) % N = (u / 2) % N :=
      modHalfN_mul_eq a x u hu_even hinv
    have ⟨hmod, hlt⟩ := ih a (modHalfN x) (u / 2) hu_div2_mod hinv'
    have hdiv_eq : (u / 2) / 2 ^ k = u / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, ← hpow]
    rw [hdiv_eq] at hmod
    exact ⟨hmod, fun hx => hlt (modHalfN_lt x hx)⟩

/-! ### Part 5: GCD preservation lemmas -/

theorem gcd_div2_left (u v : Nat) (hu : u % 2 = 0) (hv_odd : v % 2 = 1) :
    Nat.gcd (u / 2) v = Nat.gcd u v := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left (u / 2) v with ⟨k, hk⟩
      refine ⟨2 * k, ?_⟩
      have h2u : u = 2 * (u / 2) := by omega
      calc u = 2 * (u / 2) := h2u
        _ = 2 * (Nat.gcd (u / 2) v * k) := congrArg (2 * ·) hk
        _ = (2 * Nat.gcd (u / 2) v) * k := (Nat.mul_assoc _ _ _).symm
        _ = (Nat.gcd (u / 2) v * 2) * k := by rw [Nat.mul_comm 2 _]
        _ = Nat.gcd (u / 2) v * (2 * k) := Nat.mul_assoc _ _ _
    · exact Nat.gcd_dvd_right (u / 2) v
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left u v with ⟨m, hm⟩
      rcases Nat.gcd_dvd_right u v with ⟨k, hk⟩
      have hg_odd : Nat.gcd u v % 2 = 1 := by
        have h1 : (Nat.gcd u v * k) % 2 = 1 := by rw [← hk]; exact hv_odd
        rw [Nat.mul_mod] at h1
        by_cases hg0 : Nat.gcd u v % 2 = 0
        · rw [hg0, Nat.zero_mul] at h1; omega
        · omega
      have hm_even : m % 2 = 0 := by
        have h2 : (Nat.gcd u v * m) % 2 = 0 := by rw [← hm]; exact hu
        rw [Nat.mul_mod, hg_odd] at h2
        omega
      refine ⟨m / 2, ?_⟩
      have h2m : m = 2 * (m / 2) := by omega
      have h2u : u = 2 * (u / 2) := by omega
      have hmul : 2 * (u / 2) = 2 * (Nat.gcd u v * (m / 2)) := by
        calc 2 * (u / 2) = u := h2u.symm
          _ = Nat.gcd u v * m := hm
          _ = Nat.gcd u v * (2 * (m / 2)) := congrArg (Nat.gcd u v * ·) h2m
          _ = (Nat.gcd u v * 2) * (m / 2) := (Nat.mul_assoc _ _ _).symm
          _ = (2 * Nat.gcd u v) * (m / 2) := by rw [Nat.mul_comm (Nat.gcd u v) 2]
          _ = 2 * (Nat.gcd u v * (m / 2)) := Nat.mul_assoc _ _ _
      omega
    · exact Nat.gcd_dvd_right u v

theorem gcd_div2_right (u v : Nat) (hu_odd : u % 2 = 1) (hv : v % 2 = 0) :
    Nat.gcd u (v / 2) = Nat.gcd u v := by
  rw [Nat.gcd_comm u (v / 2), Nat.gcd_comm u v]
  exact gcd_div2_left v u hv hu_odd

theorem gcd_div2_pow_left (k u v : Nat) (hu : u % (2 ^ k) = 0) (hv_odd : v % 2 = 1) :
    Nat.gcd (u / 2 ^ k) v = Nat.gcd u v := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hu_eq : u = 2 * (2 ^ k * (u / 2 ^ (k + 1))) := by
      have hdm := Nat.div_add_mod u (2 ^ (k + 1))
      rw [hu, Nat.add_zero] at hdm
      calc u = 2 ^ (k + 1) * (u / 2 ^ (k + 1)) := hdm.symm
        _ = (2 * 2 ^ k) * (u / 2 ^ (k + 1)) := by rw [hpow]
        _ = 2 * (2 ^ k * (u / 2 ^ (k + 1))) := Nat.mul_assoc 2 (2 ^ k) _
    have hu_even : u % 2 = 0 := by omega
    have hu_div2_mod : (u / 2) % (2 ^ k) = 0 := by
      have hdiv2 : u / 2 = 2 ^ k * (u / 2 ^ (k + 1)) := by omega
      rw [hdiv2, Nat.mul_mod_right]
    have hstep := ih (u / 2) hu_div2_mod
    rw [Nat.div_div_eq_div_mul, ← hpow] at hstep
    rw [hstep, gcd_div2_left u v hu_even hv_odd]

theorem gcd_sub_left (u v : Nat) (hvu : v ≤ u) :
    Nat.gcd (u - v) v = Nat.gcd u v := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left (u - v) v with ⟨k, hk⟩
      rcases Nat.gcd_dvd_right (u - v) v with ⟨m, hm⟩
      refine ⟨k + m, ?_⟩
      rw [Nat.mul_add, ← hk, ← hm]
      omega
    · exact Nat.gcd_dvd_right (u - v) v
  · apply Nat.dvd_gcd
    · rcases Nat.gcd_dvd_left u v with ⟨k, hk⟩
      rcases Nat.gcd_dvd_right u v with ⟨m, hm⟩
      refine ⟨k - m, ?_⟩
      rw [Nat.mul_sub_left_distrib, ← hk, ← hm]
    · exact Nat.gcd_dvd_right u v

theorem gcd_sub_right (u v : Nat) (huv : u ≤ v) :
    Nat.gcd u (v - u) = Nat.gcd u v := by
  rw [Nat.gcd_comm u (v - u), Nat.gcd_comm u v]
  exact gcd_sub_left v u huv

/-! ### Part 6: Binary Extended GCD loop and top-level modular inverse -/

/-- Variable-time Binary Extended GCD (Stein's algorithm) loop computing `a^(-1) mod N`.
    Maintains `(a * x1) % N = u % N` and `(a * x2) % N = v % N` with `u` or `v` odd. -/
def binGcdInvLoop (u v x1 x2 : Nat) : Nat :=
  if u = 0 ∨ v = 0 then 0
  else if u = 1 then x1
  else if v = 1 then x2
  else if u % 2 = 0 then
    binGcdInvLoop (u / 2) v (modHalfN x1) x2
  else if v % 2 = 0 then
    binGcdInvLoop u (v / 2) x1 (modHalfN x2)
  else if v ≤ u then
    binGcdInvLoop (u - v) v (modSubN x1 x2) x2
  else
    binGcdInvLoop u (v - u) x1 (modSubN x2 x1)
termination_by u + v

/-- Top-level variable-time scalar modular inversion mod `N`, returning `0` when `a ≡ 0 (mod N)`. -/
def scalarInvVar (a : Nat) : Nat :=
  if a % N == 0 then 0 else binGcdInvLoop (a % N) N 1 0

/-! ### Part 7: Universal loop invariant, soundness, and uniqueness -/

/-- Full inductive soundness theorem for `binGcdInvLoop`. -/
theorem binGcdInvLoop_sound (a u v x1 x2 : Nat)
    (hu_pos : 0 < u) (hv_pos : 0 < v)
    (hodd : u % 2 = 1 ∨ v % 2 = 1)
    (hgcd : Nat.gcd u v = 1)
    (hx1 : x1 < N) (hx2 : x2 < N)
    (hinv1 : (a * x1) % N = u % N)
    (hinv2 : (a * x2) % N = v % N) :
    binGcdInvLoop u v x1 x2 < N ∧ (a * binGcdInvLoop u v x1 x2) % N = 1 := by
  rw [binGcdInvLoop]
  by_cases h0 : u = 0 ∨ v = 0
  · omega
  · simp only [h0, ↓reduceIte]
    by_cases h1 : u = 1
    · simp only [h1, ↓reduceIte]
      refine ⟨hx1, ?_⟩
      rw [hinv1, h1, Nat.mod_eq_of_lt N_gt_one]
    · simp only [h1, ↓reduceIte]
      by_cases h2 : v = 1
      · simp only [h2, ↓reduceIte]
        refine ⟨hx2, ?_⟩
        rw [hinv2, h2, Nat.mod_eq_of_lt N_gt_one]
      · simp only [h2, ↓reduceIte]
        by_cases hu : u % 2 = 0
        · simp only [hu, ↓reduceIte]
          have hv_odd : v % 2 = 1 := by omega
          exact binGcdInvLoop_sound a (u / 2) v (modHalfN x1) x2
            (by omega) hv_pos
            (Or.inr hv_odd)
            (by rw [gcd_div2_left u v hu hv_odd, hgcd])
            (modHalfN_lt x1 hx1) hx2
            (modHalfN_mul_eq a x1 u hu hinv1) hinv2
        · simp only [hu, ↓reduceIte]
          have hu_odd : u % 2 = 1 := by omega
          by_cases hv : v % 2 = 0
          · simp only [hv, ↓reduceIte]
            exact binGcdInvLoop_sound a u (v / 2) x1 (modHalfN x2)
              hu_pos (by omega)
              (Or.inl hu_odd)
              (by rw [gcd_div2_right u v hu_odd hv, hgcd])
              hx1 (modHalfN_lt x2 hx2)
              hinv1 (modHalfN_mul_eq a x2 v hv hinv2)
          · simp only [hv, ↓reduceIte]
            have hv_odd : v % 2 = 1 := by omega
            by_cases hge : v ≤ u
            · simp only [hge, ↓reduceIte]
              have hne : u ≠ v := by
                intro heq
                rw [heq, Nat.gcd_self] at hgcd
                exact h2 hgcd
              exact binGcdInvLoop_sound a (u - v) v (modSubN x1 x2) x2
                (by omega) hv_pos
                (Or.inr hv_odd)
                (by rw [gcd_sub_left u v hge, hgcd])
                (modSubN_lt x1 x2 hx1 hx2) hx2
                (modSubN_mul_eq a x1 x2 u v hge hx1 hx2 hinv1 hinv2) hinv2
            · simp only [hge, ↓reduceIte]
              have huv : u ≤ v := by omega
              exact binGcdInvLoop_sound a u (v - u) x1 (modSubN x2 x1)
                hu_pos (by omega)
                (Or.inl hu_odd)
                (by rw [gcd_sub_right u v huv, hgcd])
                hx1 (modSubN_lt x2 x1 hx2 hx1)
                hinv1 (modSubN_mul_eq a x2 x1 v u huv hx2 hx1 hinv2 hinv1)
termination_by u + v

theorem scalarInvVar_zero : scalarInvVar 0 = 0 := by
  unfold scalarInvVar
  simp

/-- Main soundness theorem: for any `0 < a < N` coprime to `N`, `scalarInvVar a` is canonical
    (`< N`) and satisfies `(a * scalarInvVar a) % N = 1`. -/
theorem scalarInvVar_sound (a : Nat) (ha_pos : 0 < a) (ha_lt : a < N) (hcop : Nat.gcd a N = 1) :
    scalarInvVar a < N ∧ (a * scalarInvVar a) % N = 1 := by
  unfold scalarInvVar
  have hmod : a % N = a := Nat.mod_eq_of_lt ha_lt
  have hne : (a == 0) = false := beq_false_of_ne (by omega)
  simp only [hmod, hne, Bool.false_eq_true, ↓reduceIte]
  exact binGcdInvLoop_sound a a N 1 0
    ha_pos N_pos
    (Or.inr N_odd)
    hcop
    N_gt_one N_pos
    (by rw [Nat.mul_one])
    (by rw [Nat.mul_zero, Nat.zero_mod, Nat.mod_self])

/-- Uniqueness theorem: any canonical inverse `y < N` with `(a * y) % N = 1` equals `scalarInvVar a`.
    In particular, `scalarInvVar a` matches the constant-time Fermat inverse `a^(N-2) mod N`. -/
theorem scalarInvVar_unique (a y : Nat)
    (ha_pos : 0 < a) (ha_lt : a < N) (hcop : Nat.gcd a N = 1)
    (hy_lt : y < N) (hy : (a * y) % N = 1) :
    y = scalarInvVar a := by
  have ⟨hx_lt, hx_inv⟩ := scalarInvVar_sound a ha_pos ha_lt hcop
  let x := scalarInvVar a
  change y = x
  calc y
      = y % N := (Nat.mod_eq_of_lt hy_lt).symm
    _ = (y * 1) % N := by rw [Nat.mul_one]
    _ = ((y % N) * (1 % N)) % N := by rw [Nat.mul_mod]
    _ = ((y % N) * (((a * x) % N) % N)) % N := by rw [hx_inv]
    _ = ((y % N) * ((a * x) % N)) % N := by rw [Nat.mod_mod]
    _ = (y * (a * x)) % N := (Nat.mul_mod y (a * x) N).symm
    _ = ((a * y) * x) % N := by
          rw [← Nat.mul_assoc, Nat.mul_comm y a]
    _ = (((a * y) % N) * (x % N)) % N := Nat.mul_mod (a * y) x N
    _ = (1 * (x % N)) % N := by rw [hy]
    _ = (x % N) % N := by rw [Nat.one_mul]
    _ = x % N := Nat.mod_mod x N
    _ = x := Nat.mod_eq_of_lt hx_lt

/-- Any element with a modular inverse mod `N` is coprime to `N`. -/
theorem gcd_eq_one_of_mul_mod_eq_one (a y : Nat) (h : (a * y) % N = 1) :
    Nat.gcd a N = 1 := by
  have hdvd1 : Nat.gcd a N ∣ 1 := by
    have hda : Nat.gcd a N ∣ a * y := by
      rcases Nat.gcd_dvd_left a N with ⟨k, hk⟩
      exact ⟨k * y, by calc a * y = (Nat.gcd a N * k) * y := congrArg (· * y) hk
                          _ = Nat.gcd a N * (k * y) := Nat.mul_assoc _ _ _⟩
    have hdN : Nat.gcd a N ∣ N * (a * y / N) := by
      rcases Nat.gcd_dvd_right a N with ⟨m, hm⟩
      exact ⟨m * (a * y / N), by calc N * (a * y / N) = (Nat.gcd a N * m) * (a * y / N) := congrArg (· * (a * y / N)) hm
                                    _ = Nat.gcd a N * (m * (a * y / N)) := Nat.mul_assoc _ _ _⟩
    have hdm : N * (a * y / N) + 1 = a * y := by
      have := Nat.div_add_mod (a * y) N
      omega
    rcases hda with ⟨p, hp⟩
    rcases hdN with ⟨q, hq⟩
    refine ⟨p - q, ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hp, ← hq]
    omega
  exact Nat.dvd_one.mp hdvd1

/-- Convenience corollary: proving `scalarInvVar a = y` requires only range checks and `(a * y) % N = 1`. -/
theorem scalarInvVar_eq_of_mul_mod_one (a y : Nat)
    (ha_pos : 0 < a) (ha_lt : a < N) (hy_lt : y < N) (hy : (a * y) % N = 1) :
    scalarInvVar a = y :=
  (scalarInvVar_unique a y ha_pos ha_lt (gcd_eq_one_of_mul_mod_eq_one a y hy) hy_lt hy).symm

/-! ### Part 8: Concrete kernel-checked vectors -/

theorem scalarInvVar_one : scalarInvVar 1 = 1 := by
  apply scalarInvVar_eq_of_mul_mod_one 1 1 (by omega) N_gt_one N_gt_one
  rw [Nat.mul_one, Nat.mod_eq_of_lt N_gt_one]

theorem scalarInvVar_two : scalarInvVar 2 = (N + 1) / 2 := by
  have h2lt : 2 < N := by unfold N; omega
  have hylt : (N + 1) / 2 < N := by unfold N; omega
  have hmul : (2 * ((N + 1) / 2)) % N = 1 := by
    have hodd := N_odd
    have heq : 2 * ((N + 1) / 2) = 1 + N * 1 := by omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt N_gt_one]
  exact scalarInvVar_eq_of_mul_mod_one 2 ((N + 1) / 2) (by omega) h2lt hylt hmul

theorem scalarInvVar_neg_one : scalarInvVar (N - 1) = N - 1 := by
  have hpos : 0 < N - 1 := by have := N_gt_one; omega
  have hlt : N - 1 < N := by have := N_pos; omega
  have hmul : ((N - 1) * (N - 1)) % N = 1 := by
    have hgt := N_gt_one
    have heq : (N - 1) * (N - 1) = 1 + N * (N - 2) := by
      have hN1 : (N - 1) + 1 = N := by omega
      have hN2 : (N - 2) + 2 = N := by omega
      have h1 : (N - 1) * (N - 1) + 2 * N = N * N + 1 := by
        have hstep : (N - 1) * (N - 1) + (N - 1) = (N - 1) * N := by
          calc (N - 1) * (N - 1) + (N - 1)
              = (N - 1) * ((N - 1) + 1) := (Nat.mul_succ (N - 1) (N - 1)).symm
            _ = (N - 1) * N := congrArg ((N - 1) * ·) hN1
        have hstep2 : (N - 1) * N + N = N * N := by
          calc (N - 1) * N + N
              = ((N - 1) + 1) * N := (Nat.succ_mul (N - 1) N).symm
            _ = N * N := congrArg (· * N) hN1
        omega
      have h2 : N * (N - 2) + 2 * N = N * N := by
        calc N * (N - 2) + 2 * N
            = N * (N - 2) + N * 2 := by rw [Nat.mul_comm 2 N]
          _ = N * ((N - 2) + 2) := (Nat.mul_add N (N - 2) 2).symm
          _ = N * N := congrArg (N * ·) hN2
      omega
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt N_gt_one]
  exact scalarInvVar_eq_of_mul_mod_one (N - 1) (N - 1) hpos hlt hlt hmul

/-- Non-trivial 521-bit scalar inversion vector verified by the Lean kernel. -/
theorem scalarInvVar_vec521 :
    scalarInvVar
      0x0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123
      =
      0x01c30d1ac83263154d5740660bbd56ad32e25d79af0605af575b008b4c0a54d64e9747b537fbbc1cd11e3725c1d80cfe5da8d3e416ab463a04c6e43217b9c6f4c323 := by
  apply scalarInvVar_eq_of_mul_mod_one
  · omega
  · unfold N; omega
  · unfold N; omega
  · unfold N; decide

end Secp521r1.ScalarInvVar
