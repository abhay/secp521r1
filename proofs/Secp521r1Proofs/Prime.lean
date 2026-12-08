/-
  Formal primality proof of the NIST P-521 Mersenne prime P = 2^521 - 1
  via the Lucas-Lehmer test, together with the resulting field theorems:
    - P_prime: P = 2^521 - 1 is prime (zero sorry, zero axioms, zero native_decide)
    - P_dvd_mul: integral domain property mod P
    - fermat_little_P: a % P ≠ 0 → modPow a (P - 1) P = 1
    - feInvNat_mul_self: a % P ≠ 0 → (a * feInvNat a) % P = 1
    - euler_criterion_P: a % P ≠ 0 → modPow a ((P - 1) / 2) P ∈ {1, P - 1}
    - non_sq_neg4: modPow (P - 4) ((P - 1) / 2) P = P - 1
    - feSqrtNat_sound & feSqrtNat_complete
-/

import Secp521r1Proofs.Field

set_option exponentiation.threshold 1024

namespace Secp521r1.Prime

open Secp521r1.Field

/-! ### Part 1: Lucas-Lehmer sequence and kernel-verified 519-step evaluation -/

/-- Hex literal for `P = 2^521 - 1` for fast kernel evaluation. -/
private def P_HEX : Nat :=
  0x01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff

private theorem P_eq_hex : P = P_HEX := by decide

/-- Generic iteration helper (keeps `llStep`'s 521-bit modulus opaque to `isDefEq`). -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

theorem iterN_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterN f (m + n) x = iterN f n (iterN f m x) := by
  induction m generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; exact ih (f x)

/-- Lucas-Lehmer step mod P, avoiding Nat underflow via `P_HEX + x * x - 2`. -/
def llStep (x : Nat) : Nat := (P_HEX + x * x - 2) % P_HEX

/-- Iterate `llStep` `n` times starting from `x`. -/
abbrev llIter (n x : Nat) : Nat := iterN llStep n x

/-- The k-th Lucas-Lehmer residue modulo P = 2^521 - 1. -/
def llSeq (k : Nat) : Nat := llIter k 4

theorem llIter_add (m n x : Nat) : llIter (m + n) x = llIter n (llIter m x) :=
  iterN_add llStep m n x

private def llCk0  : Nat := 0x4
private def llCk1  : Nat := 0x1ce9668afcfafe463e8095727f298a54c53373b5439b55d98d3d1966281e95f44d6fc7d2a0cf927c75b1cc80e7beee4148a3019ec34533c23fb99ef3f952b5936a
private def llCk2  : Nat := 0x165993092680ee629594bb6238560fa11beed37750c66661c58df4c65d382aa265e6e75ed2337d2b376180eff1af071d530d56c2fd7ee89a0fef2cc2ffc68f80495
private def llCk3  : Nat := 0x5fc1dbb9b95d6a8fa739f13462107831dfaf2e287a07eefbd05bd85a554445e1e1e0ca8db6ce56cb579d89180ccbb634092ea96bd9b4ba954963c4f8a3aaa237bb
private def llCk4  : Nat := 0x5d5a05763477eecbfe2d0b4f67ef218b4d58806336b7ae2f5587467958be89b36a4873d24b7cda3887a7e13ba14b0346efab0cd3509ca04169b31bb0e8d6ba5429
private def llCk5  : Nat := 0x17dd37f611f6937ec85312e3949e151708b4ca2758bafddbad946318210861362ba311e43ca9ddee4ad255a2858ff003f69687f6d9d43bbb95d995f569ab786f8d8
private def llCk6  : Nat := 0x13feee5c539bcaf07dbc4fbed596c61d8cca29510806cc3920ebcd87568679ccf72f7c69a12039a9bbfb1d5ee046eebd455e84a7e6a146b88b006f5c172b40c3e3d
private def llCk7  : Nat := 0x14ef6b9c2027df6da69bab24317545974e3ae343caea1a8ff2d9d4fea052bb2ddd0f1921b96eaaa4889aee9ec81de84a89f4d68ad12384ce0164b38986691da76de
private def llCk8  : Nat := 0x9f725b3c88e1aac36836c9fdd6c41bf2b846d181b24bba2532b35ac21a675fae914324ebb1b3b639d1d2901e6ac10f9ae107cbf94149f048c5d0c182db350e389f
private def llCk9  : Nat := 0x7ae98ad3214999d7cc88569cc18c35d2a101d84e165b27d860ea26d78e552e219432232e2110f158c59f2a1a671d44bfe680eacbb89591ecf9fdc6547e47aee1ee
private def llCk10 : Nat := 0x1157310f6084cde7c9a9067462cb58014de661ea7cced688c09a459d3ca49a750f4117399204a2982a9450f154b3fe53301654bd8e568803f18d8c178716ec64a4
private def llCk11 : Nat := 0x5376ca6a745df62ce2ae5e47647b916f02067feb7ec7bcfc8ee42e814495c112a79609ce3c45d7d4c3cea1524e8eadaecaebdf034fea9ee8898beb238c575f6fa3
private def llCk12 : Nat := 0x1b24c05822cfb7224e9aaa1b366dc96d92ff0edcdfdd20297627e50fcb009d7147b4ae8be2cadb7659b2fcff8622f4a3bad25071f75e6402aaaf3c943abea5ccf55
private def llCk13 : Nat := 0x9e37b01889cf9187ed872e2f25b6c3aa495a649d1f8b3d6a2e4211a0955b16be13e52bf8fdc7a040d7acfb9f5763e9e4cea3276402b6a8234080f08765bff9ce82
private def llCk14 : Nat := 0x42e2cd971056ab0c62e70a827ac4cf700982d81e3aa1bdcd17aa0f25837a13fd9b492ac3583f36ab4927769651a2e33ecfd556d920a41381a47f448c142f4dd73d
private def llCk15 : Nat := 0x150d84330ba5c4f101fa361436d3cc114c6b93d244908a4f8f18c25817920898d33ffaa70abf60cb810f992b37f170ca511683ca651b5a560bdc855eef4d4e73244
private def llCk16 : Nat := 0x4fc51c6f86439f070b9022ee883ae4b769997aa6da82028a9e224a93e8e5a60bd73db0a97a15959eae355391850509c10c6be17b72ccde72d66dad5e87e6fe452b

private theorem ll_step_1  : llIter 32 llCk0  = llCk1  := rfl
private theorem ll_step_2  : llIter 32 llCk1  = llCk2  := rfl
private theorem ll_step_3  : llIter 32 llCk2  = llCk3  := rfl
private theorem ll_step_4  : llIter 32 llCk3  = llCk4  := rfl
private theorem ll_step_5  : llIter 32 llCk4  = llCk5  := rfl
private theorem ll_step_6  : llIter 32 llCk5  = llCk6  := rfl
private theorem ll_step_7  : llIter 32 llCk6  = llCk7  := rfl
private theorem ll_step_8  : llIter 32 llCk7  = llCk8  := rfl
private theorem ll_step_9  : llIter 32 llCk8  = llCk9  := rfl
private theorem ll_step_10 : llIter 32 llCk9  = llCk10 := rfl
private theorem ll_step_11 : llIter 32 llCk10 = llCk11 := rfl
private theorem ll_step_12 : llIter 32 llCk11 = llCk12 := rfl
private theorem ll_step_13 : llIter 32 llCk12 = llCk13 := rfl
private theorem ll_step_14 : llIter 32 llCk13 = llCk14 := rfl
private theorem ll_step_15 : llIter 32 llCk14 = llCk15 := rfl
private theorem ll_step_16 : llIter 32 llCk15 = llCk16 := rfl
private theorem ll_step_17 : llIter 7  llCk16 = 0      := rfl

/-- Kernel-verified Lucas-Lehmer residue: s_519 ≡ 0 (mod 2^521 - 1). -/
theorem llSeq_519_eq_zero : llSeq 519 = 0 := by
  unfold llSeq
  have h1  : llIter 32  4 = llCk1  := ll_step_1
  have h2  : llIter 64  4 = llCk2  := by rw [show (64  : Nat) = 32  + 32 by rfl, llIter_add, h1]; exact ll_step_2
  have h3  : llIter 96  4 = llCk3  := by rw [show (96  : Nat) = 64  + 32 by rfl, llIter_add, h2]; exact ll_step_3
  have h4  : llIter 128 4 = llCk4  := by rw [show (128 : Nat) = 96  + 32 by rfl, llIter_add, h3]; exact ll_step_4
  have h5  : llIter 160 4 = llCk5  := by rw [show (160 : Nat) = 128 + 32 by rfl, llIter_add, h4]; exact ll_step_5
  have h6  : llIter 192 4 = llCk6  := by rw [show (192 : Nat) = 160 + 32 by rfl, llIter_add, h5]; exact ll_step_6
  have h7  : llIter 224 4 = llCk7  := by rw [show (224 : Nat) = 192 + 32 by rfl, llIter_add, h6]; exact ll_step_7
  have h8  : llIter 256 4 = llCk8  := by rw [show (256 : Nat) = 224 + 32 by rfl, llIter_add, h7]; exact ll_step_8
  have h9  : llIter 288 4 = llCk9  := by rw [show (288 : Nat) = 256 + 32 by rfl, llIter_add, h8]; exact ll_step_9
  have h10 : llIter 320 4 = llCk10 := by rw [show (320 : Nat) = 288 + 32 by rfl, llIter_add, h9]; exact ll_step_10
  have h11 : llIter 352 4 = llCk11 := by rw [show (352 : Nat) = 320 + 32 by rfl, llIter_add, h10]; exact ll_step_11
  have h12 : llIter 384 4 = llCk12 := by rw [show (384 : Nat) = 352 + 32 by rfl, llIter_add, h11]; exact ll_step_12
  have h13 : llIter 416 4 = llCk13 := by rw [show (416 : Nat) = 384 + 32 by rfl, llIter_add, h12]; exact ll_step_13
  have h14 : llIter 448 4 = llCk14 := by rw [show (448 : Nat) = 416 + 32 by rfl, llIter_add, h13]; exact ll_step_14
  have h15 : llIter 480 4 = llCk15 := by rw [show (480 : Nat) = 448 + 32 by rfl, llIter_add, h14]; exact ll_step_15
  have h16 : llIter 512 4 = llCk16 := by rw [show (512 : Nat) = 480 + 32 by rfl, llIter_add, h15]; exact ll_step_16
  rw [show (519 : Nat) = 512 + 7 by rfl, llIter_add, h16]
  exact ll_step_17

/-! ### Part 2: Elementary Lucas-Lehmer soundness via Z_q[sqrt(3)] + pigeonhole -/

/-- Ring Z_q[sqrt(3)] represented as pairs `(a, b)` reduced modulo `q`. -/
private def qAdd (q : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 + y.1) % q, (x.2 + y.2) % q)

private def qMul (q : Nat) (x y : Nat × Nat) : Nat × Nat :=
  ((x.1 * y.1 + 3 * x.2 * y.2) % q, (x.1 * y.2 + x.2 * y.1) % q)

private def qOne (q : Nat) : Nat × Nat := (1 % q, 0)

private def qPow (q : Nat) (x : Nat × Nat) : Nat → Nat × Nat
  | 0 => qOne q
  | n + 1 => qMul q x (qPow q x n)

private theorem qAdd_comm (q : Nat) (x y : Nat × Nat) : qAdd q x y = qAdd q y x := by
  unfold qAdd; congr 1 <;> rw [Nat.add_comm]

private theorem qMul_comm (q : Nat) (x y : Nat × Nat) : qMul q x y = qMul q y x := by
  unfold qMul
  refine Prod.ext ?_ ?_ <;> (congr 1; grind)

private theorem qMul_mod_left (q : Nat) (x y : Nat × Nat) :
    qMul q (x.1 % q, x.2 % q) y = qMul q x y := by
  unfold qMul
  refine Prod.ext ?_ ?_
  · simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  · simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]

private theorem qMul_mod_right (q : Nat) (x y : Nat × Nat) :
    qMul q x (y.1 % q, y.2 % q) = qMul q x y := by
  rw [qMul_comm, qMul_mod_left, qMul_comm]

private theorem qAdd_mod_left (q : Nat) (x y : Nat × Nat) :
    qAdd q (x.1 % q, x.2 % q) y = qAdd q x y := by
  unfold qAdd
  refine Prod.ext ?_ ?_ <;> simp [Nat.add_mod]

private theorem qAdd_mod_right (q : Nat) (x y : Nat × Nat) :
    qAdd q x (y.1 % q, y.2 % q) = qAdd q x y := by
  rw [qAdd_comm, qAdd_mod_left, qAdd_comm]

private theorem qMul_assoc (q : Nat) (x y z : Nat × Nat) :
    qMul q (qMul q x y) z = qMul q x (qMul q y z) := by
  have h1 : qMul q (qMul q x y) z =
      qMul q (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1) z :=
    qMul_mod_left q (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1) z
  have h2 : qMul q x (qMul q y z) =
      qMul q x (y.1 * z.1 + 3 * y.2 * z.2, y.1 * z.2 + y.2 * z.1) :=
    qMul_mod_right q x (y.1 * z.1 + 3 * y.2 * z.2, y.1 * z.2 + y.2 * z.1)
  rw [h1, h2]
  unfold qMul
  refine Prod.ext ?_ ?_ <;> (congr 1; grind)

private theorem qMul_add_left (q : Nat) (x y z : Nat × Nat) :
    qMul q x (qAdd q y z) = qAdd q (qMul q x y) (qMul q x z) := by
  have h1 : qMul q x (qAdd q y z) = qMul q x (y.1 + z.1, y.2 + z.2) :=
    qMul_mod_right q x (y.1 + z.1, y.2 + z.2)
  have h2 : qAdd q (qMul q x y) (qMul q x z) =
      qAdd q (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
             (x.1 * z.1 + 3 * x.2 * z.2, x.1 * z.2 + x.2 * z.1) := by
    have ha := qAdd_mod_left q (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1) (qMul q x z)
    have hb := qAdd_mod_right q (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
                                (x.1 * z.1 + 3 * x.2 * z.2, x.1 * z.2 + x.2 * z.1)
    exact ha.trans hb
  rw [h1, h2]
  unfold qMul qAdd
  refine Prod.ext ?_ ?_ <;> (congr 1; grind)

private theorem qMul_add_right (q : Nat) (x y z : Nat × Nat) :
    qMul q (qAdd q x y) z = qAdd q (qMul q x z) (qMul q y z) := by
  rw [qMul_comm, qMul_add_left, qMul_comm q z x, qMul_comm q z y]

private theorem qMul_one_left (q : Nat) (x : Nat × Nat) (hx1 : x.1 < q) (hx2 : x.2 < q) :
    qMul q (qOne q) x = x := by
  have h1 : qMul q (qOne q) x = qMul q (1, 0) x := by
    unfold qOne
    have := qMul_mod_left q (1, 0) x
    simpa [Nat.zero_mod] using this
  rw [h1]
  unfold qMul
  simp [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2]

private theorem qMul_one_right (q : Nat) (x : Nat × Nat) (hx1 : x.1 < q) (hx2 : x.2 < q) :
    qMul q x (qOne q) = x := by
  rw [qMul_comm]; exact qMul_one_left q x hx1 hx2

private theorem qPow_lt (q : Nat) (hq : 0 < q) (x : Nat × Nat) (n : Nat) :
    (qPow q x n).1 < q ∧ (qPow q x n).2 < q := by
  cases n with
  | zero => unfold qPow qOne; exact ⟨Nat.mod_lt 1 hq, hq⟩
  | succ n => unfold qPow qMul; exact ⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩

private theorem qPow_add (q : Nat) (hq : 0 < q) (x : Nat × Nat) (m n : Nat) :
    qPow q x (m + n) = qMul q (qPow q x m) (qPow q x n) := by
  induction m with
  | zero =>
    simp only [Nat.zero_add, qPow]
    have ⟨h1, h2⟩ := qPow_lt q hq x n
    exact (qMul_one_left q (qPow q x n) h1 h2).symm
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [qPow]
    rw [ih, qMul_assoc]

private theorem qPow_one_pow (q : Nat) (hq : 0 < q) (n : Nat) :
    qPow q (qOne q) n = qOne q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [qPow, ih]
    exact qMul_one_left q (qOne q) (Nat.mod_lt 1 hq) hq

private theorem qPow_mul_base (q : Nat) (hq : 0 < q) (x y : Nat × Nat) (n : Nat) :
    qPow q (qMul q x y) n = qMul q (qPow q x n) (qPow q y n) := by
  induction n with
  | zero =>
    simp only [qPow]
    exact (qMul_one_left q (qOne q) (Nat.mod_lt 1 hq) hq).symm
  | succ n ih =>
    simp only [qPow, ih]
    rw [qMul_assoc, ← qMul_assoc q y, qMul_comm q y (qPow q x n), qMul_assoc q (qPow q x n), ← qMul_assoc]

private theorem qPow_mul (q : Nat) (hq : 0 < q) (x : Nat × Nat) (m n : Nat) :
    qPow q x (m * n) = qPow q (qPow q x m) n := by
  induction n with
  | zero => simp [qPow]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm, qPow_add q hq, ih]
    rfl

private theorem qPow_neg_one_odd (q : Nat) (hq : 3 ≤ q) (k : Nat) :
    qPow q (q - 1, 0) (2 * k + 1) = (q - 1, 0) := by
  induction k with
  | zero =>
    simp only [qPow]
    exact qMul_one_right q (q - 1, 0) (by omega) (by omega)
  | succ k ih =>
    have hstep : 2 * (k + 1) + 1 = 2 + (2 * k + 1) := by omega
    rw [hstep, qPow_add q (by omega), ih]
    have hsq : qPow q (q - 1, 0) 2 = qOne q := by
      simp only [qPow]
      rw [qMul_one_right q (q - 1, 0) (by omega) (by omega)]
      unfold qMul qOne
      refine Prod.ext ?_ (by simp)
      have heq : (q - 1) * (q - 1) + 3 * 0 * 0 = 1 + q * (q - 2) := by
        have hq2 : q = (q - 2) + 2 := by omega
        have hq1 : q - 1 = (q - 2) + 1 := by omega
        rw [hq1, hq2]; grind
      rw [heq, Nat.add_mul_mod_self_left]
    rw [hsq]
    exact qMul_one_left q (q - 1, 0) (by omega) (by omega)

/-- Every positive natural decomposes as `r = 2^e * m` with `m` odd. -/
private def factor2 (r : Nat) : Nat × Nat :=
  if r = 0 then (0, 0)
  else if r % 2 = 1 then (0, r)
  else
    let (e, m) := factor2 (r / 2)
    (e + 1, m)
termination_by r

private theorem factor2_spec (r : Nat) (hr : 0 < r) :
    let (e, m) := factor2 r
    2 ^ e * m = r ∧ m % 2 = 1 := by
  unfold factor2
  have hne : r ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  split
  · rename_i hodd
    simp [hodd]
  · rename_i heven
    have hhalf : 0 < r / 2 := by omega
    have ih := factor2_spec (r / 2) hhalf
    rcases heq : factor2 (r / 2) with ⟨e, m⟩
    rw [heq] at ih
    dsimp only at ih ⊢
    refine ⟨?_, ih.2⟩
    rw [Nat.pow_succ, Nat.mul_right_comm, ih.1]
    omega
termination_by r

/-- Elementary pigeonhole principle: an injection from `[0, n)` into `[0, m)` implies `n ≤ m`. -/
private theorem pigeonhole : ∀ (n m : Nat) (f : Nat → Nat),
    (∀ i < n, f i < m) →
    (∀ i j, i < j → j < n → f i ≠ f j) →
    n ≤ m
  | 0, _, _, _, _ => Nat.zero_le _
  | n + 1, 0, f, hlt, _ => absurd (hlt 0 (by omega)) (by omega)
  | n + 1, m + 1, f, hlt, hinj => by
    let last := f n
    let g : Nat → Nat := fun i => if f i < last then f i else f i - 1
    have hlt_g : ∀ i < n, g i < m := by
      intro i hi
      have hfi := hlt i (by omega)
      have hlast := hlt n (by omega)
      have hne : f i ≠ last := hinj i n hi (by omega)
      dsimp only [g]
      split <;> omega
    have hinj_g : ∀ i j, i < j → j < n → g i ≠ g j := by
      intro i j hij hj
      have hne_ij : f i ≠ f j := hinj i j hij (by omega)
      have hne_i : f i ≠ last := hinj i n (by omega) (by omega)
      have hne_j : f j ≠ last := hinj j n hj (by omega)
      dsimp only [g]
      split <;> split <;> omega
    have hle := pigeonhole n m g hlt_g hinj_g
    omega

private theorem mod_add_cancel_ge (x y c q : Nat) (hx : x < q) (hxy : y ≤ x)
    (h : (x + c) % q = (y + c) % q) : x = y := by
  have hI : ((x : Int) - (y : Int)) % (q : Int) = 0 := by
    have h1 : (((x + c : Nat) : Int)) % (q : Int) = (((y + c : Nat) : Int)) % (q : Int) := by
      rw [← Int.natCast_emod, ← Int.natCast_emod, h]
    have h2 : (((x : Int) + (c : Int)) - ((y : Int) + (c : Int))) % (q : Int) = 0 := by
      rw [Int.sub_emod]
      rw [Int.natCast_add, Int.natCast_add] at h1
      rw [h1, Int.sub_self, Int.zero_emod]
    have heq : ((x : Int) + (c : Int)) - ((y : Int) + (c : Int)) = (x : Int) - (y : Int) := by omega
    rw [heq] at h2
    exact h2
  have hlt : (x : Int) - (y : Int) < (q : Int) := by omega
  have hnn : 0 ≤ (x : Int) - (y : Int) := by omega
  rw [Int.emod_eq_of_lt hnn hlt] at hI
  omega

/-- Cancel `+ c` modulo `q` for residues `x, y < q`. -/
private theorem mod_add_cancel (x y c q : Nat) (hx : x < q) (hy : y < q)
    (h : (x + c) % q = (y + c) % q) : x = y := by
  by_cases hxy : y ≤ x
  · exact mod_add_cancel_ge x y c q hx hxy h
  · exact (mod_add_cancel_ge y x c q hy (by omega) h.symm).symm

/-- Fundamental Lucas-Lehmer invariant in Z_q[sqrt(3)] for any divisor `q ∣ P` with `q ≥ 3`. -/
private theorem ll_ring_invariant (q : Nat) (hq : 3 ≤ q) (hdvd : P % q = 0) :
    ∀ k : Nat,
      qAdd q (qPow q (2, 1) (2 ^ k)) (qPow q (2, q - 1) (2 ^ k)) = (llSeq k % q, 0) := by
  have huv : qMul q (2, 1) (2, q - 1) = qOne q := by
    unfold qMul qOne
    refine Prod.ext ?_ ?_
    · have heq : 2 * 2 + 3 * 1 * (q - 1) = 1 + q * 3 := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    · have heq : 2 * (q - 1) + 1 * 2 = q * 2 := by omega
      rw [heq, Nat.mul_mod_right]
  intro k
  induction k with
  | zero =>
    simp only [Nat.pow_zero, qPow, llSeq, llIter, iterN]
    rw [qMul_one_right q (2, 1) (by omega) (by omega),
        qMul_one_right q (2, q - 1) (by omega) (by omega)]
    unfold qAdd
    refine Prod.ext (by rfl) ?_
    have heq : 1 + (q - 1) = q := by omega
    rw [heq, Nat.mod_self]
  | succ k ih =>
    have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    let U := qPow q (2, 1) (2 ^ k)
    let V := qPow q (2, q - 1) (2 ^ k)
    have hUV : qMul q U V = qOne q := by
      dsimp only [U, V]
      rw [← qPow_mul_base q (by omega), huv, qPow_one_pow q (by omega)]
    have hsq_lhs : qMul q (qAdd q U V) (qAdd q U V) =
        qAdd q (qAdd q (qMul q U U) (qMul q V V)) (2 % q, 0) := by
      rw [qMul_add_left, qMul_add_right, qMul_add_right, qMul_comm q V U, hUV]
      unfold qAdd qOne
      refine Prod.ext ?_ ?_
      · have heq1 : (((qMul q U U).1 + 1 % q) % q + (1 % q + (qMul q V V).1) % q) % q =
            ((qMul q U U).1 + (qMul q V V).1 + 2) % q := by
          have h1 : (((qMul q U U).1 + 1 % q) % q + (1 % q + (qMul q V V).1) % q) % q =
              ((qMul q U U).1 + 1 + (1 + (qMul q V V).1)) % q := by
            simp only [Nat.add_mod, Nat.mod_mod]
          rw [h1]; congr 1; omega
        have heq2 : (((qMul q U U).1 + (qMul q V V).1) % q + 2 % q) % q =
            ((qMul q U U).1 + (qMul q V V).1 + 2) % q := by
          simp only [Nat.add_mod, Nat.mod_mod]
        rw [heq1, heq2]
      · simp only [Nat.add_zero, Nat.zero_add, Nat.add_mod, Nat.mod_mod]
    have hsq_rhs : qMul q (llSeq k % q, 0) (llSeq k % q, 0) =
        ((llSeq k * llSeq k) % q, 0) := by
      unfold qMul
      refine Prod.ext ?_ (by simp)
      simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_mod, Nat.mod_mod]
    have hcomb : qAdd q (qAdd q (qMul q U U) (qMul q V V)) (2 % q, 0) =
        ((llSeq k * llSeq k) % q, 0) := by
      rw [← hsq_lhs, ih, hsq_rhs]
    have hll_succ : llSeq (k + 1) = llStep (llSeq k) := by
      unfold llSeq
      have hadd := llIter_add k 1 4
      rw [hadd]
      rfl
    have hmod_step : (llSeq (k + 1) + 2) % q = (llSeq k * llSeq k) % q := by
      rw [hll_succ]
      unfold llStep
      rw [← P_eq_hex]
      have hPmul : P = q * (P / q) := by
        have := Nat.div_add_mod P q; omega
      have hmodP : ∀ x, (x % P) % q = x % q := by
        intro x
        have hdiv := Nat.div_add_mod x P
        have heq : x = q * (P / q * (x / P)) + x % P := by
          rw [← Nat.mul_assoc, ← hPmul]; omega
        conv => rhs; rw [heq]
        rw [Nat.mul_add_mod]
      rw [Nat.add_mod, hmodP, ← Nat.add_mod]
      have hP2 : 2 ≤ P := by unfold P; omega
      have heq : P + llSeq k * llSeq k - 2 + 2 = llSeq k * llSeq k + q * (P / q) := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    have hU2 : qPow q (2, 1) (2 ^ (k + 1)) = qMul q U U := by
      rw [h2, qPow_add q (by omega)]
    have hV2 : qPow q (2, q - 1) (2 ^ (k + 1)) = qMul q V V := by
      rw [h2, qPow_add q (by omega)]
    rw [hU2, hV2]
    let S := qAdd q (qMul q U U) (qMul q V V)
    have hS1 : S.1 < q := Nat.mod_lt _ (by omega)
    have hS2 : S.2 < q := Nat.mod_lt _ (by omega)
    have h1 := congrArg Prod.fst hcomb
    have h2' := congrArg Prod.snd hcomb
    change (S.1 + 2 % q) % q = (llSeq k * llSeq k) % q at h1
    change (S.2 + 0) % q = 0 at h2'
    refine Prod.ext ?_ ?_
    · change S.1 = llSeq (k + 1) % q
      have h1' : (S.1 + 2) % q = (llSeq (k + 1) % q + 2) % q := by
        rw [← hmod_step] at h1
        calc (S.1 + 2) % q = (S.1 % q + 2 % q) % q := Nat.add_mod S.1 2 q
          _ = (S.1 + 2 % q) % q := by rw [Nat.mod_eq_of_lt hS1]
          _ = (llSeq (k + 1) + 2) % q := h1
          _ = (llSeq (k + 1) % q + 2 % q) % q := Nat.add_mod _ _ _
          _ = (llSeq (k + 1) % q + 2) % q := by
                rw [Nat.add_mod (llSeq (k + 1) % q) 2 q, Nat.mod_mod]
      exact mod_add_cancel S.1 (llSeq (k + 1) % q) 2 q hS1 (Nat.mod_lt _ (by omega)) h1'
    · change S.2 = 0
      rw [Nat.add_zero, Nat.mod_eq_of_lt hS2] at h2'
      exact h2'

/-- Helper: abstract Lucas-Lehmer contradiction parametrized by opaque `N519, N520, N521`
    so the kernel never unfolds `qPow` on 521-bit exponents. -/
private theorem no_small_divisor_aux (q N519 N520 N521 : Nat)
    (hq3 : 3 ≤ q) (hq_sq : q * q ≤ N521 - 1)
    (hN520_add : N519 + N519 = N520)
    (hN520_eq : N520 = 2 ^ 520) (hN521_eq : N521 = 2 ^ 521)
    (h519 : qAdd q (qPow q (2, 1) N519) (qPow q (2, q - 1) N519) = (0, 0)) :
    False := by
  have hq0 : 0 < q := by omega
  have huv : qMul q (2, 1) (2, q - 1) = qOne q := by
    unfold qMul qOne
    refine Prod.ext ?_ ?_
    · have heq : 2 * 2 + 3 * 1 * (q - 1) = 1 + q * 3 := by omega
      rw [heq, Nat.add_mul_mod_self_left]
    · have heq : 2 * (q - 1) + 1 * 2 = q * 2 := by omega
      rw [heq, Nat.mul_mod_right]
  have hUV519 : qMul q (qPow q (2, 1) N519) (qPow q (2, q - 1) N519) = qOne q := by
    rw [← qPow_mul_base q hq0, huv, qPow_one_pow q hq0]
  have h520_sum : qAdd q (qPow q (2, 1) N520) (qOne q) = (0, 0) := by
    have hmul := congrArg (qMul q (qPow q (2, 1) N519)) h519
    rw [qMul_add_left, ← qPow_add q hq0, hUV519, hN520_add] at hmul
    have hzero : qMul q (qPow q (2, 1) N519) (0, 0) = (0, 0) := by
      unfold qMul; simp
    rw [hzero] at hmul
    exact hmul
  have hu520 : qPow q (2, 1) N520 = (q - 1, 0) := by
    have ⟨hlt1, hlt2⟩ := qPow_lt q hq0 (2, 1) N520
    have h1 := congrArg Prod.fst h520_sum
    have h2 := congrArg Prod.snd h520_sum
    dsimp only [qAdd, qOne] at h1 h2
    have h1q : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1q] at h1
    refine Prod.ext ?_ ?_
    · by_cases hz : (qPow q (2, 1) N520).1 + 1 < q
      · rw [Nat.mod_eq_of_lt hz] at h1; omega
      · omega
    · simpa [Nat.add_zero, Nat.mod_eq_of_lt hlt2] using h2
  let u := (2, 1)
  let v := (2, q - 1)
  have hu_ne_zero : ∀ i, qPow q u i ≠ (0, 0) := by
    intro i hz
    have hprod : qMul q (qPow q u i) (qPow q v i) = qOne q := by
      rw [← qPow_mul_base q hq0, huv, qPow_one_pow q hq0]
    rw [hz] at hprod
    have h0 : qMul q (0, 0) (qPow q v i) = (0, 0) := by unfold qMul; simp
    rw [h0] at hprod
    have h1 := congrArg Prod.fst hprod
    dsimp only [qOne] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega
  let enc : Nat → Nat := fun i => (qPow q u i).1 * q + (qPow q u i).2 - 1
  have henc_lt : ∀ i < N521, enc i < q * q - 1 := by
    intro i _
    have ⟨h1, h2⟩ := qPow_lt q hq0 u i
    have hpos : 0 < (qPow q u i).1 * q + (qPow q u i).2 := by
      have hnz := hu_ne_zero i
      by_cases ha : (qPow q u i).1 = 0
      · by_cases hb : (qPow q u i).2 = 0
        · exact absurd (Prod.ext ha hb) hnz
        · omega
      · have : 1 * q ≤ (qPow q u i).1 * q := Nat.mul_le_mul_right q (by omega)
        omega
    have hle : (qPow q u i).1 * q + (qPow q u i).2 ≤ (q - 1) * q + (q - 1) := by
      have : (qPow q u i).1 * q ≤ (q - 1) * q := Nat.mul_le_mul_right q (by omega)
      omega
    have hqq : (q - 1) * q + (q - 1) + 1 = q * q := by
      have h1' : (q - 1) + 1 = q := by omega
      calc (q - 1) * q + (q - 1) + 1
          = (q - 1) * q + ((q - 1) + 1) := by omega
        _ = (q - 1) * q + 1 * q := by rw [h1', Nat.one_mul]
        _ = ((q - 1) + 1) * q := by rw [← Nat.add_mul]
        _ = q * q := by rw [h1']
    dsimp only [enc]; omega
  have henc_inj : ∀ i j, i < j → j < N521 → enc i ≠ enc j := by
    intro i j hij hj heq
    have ⟨hi1, hi2⟩ := qPow_lt q hq0 u i
    have ⟨hj1, hj2⟩ := qPow_lt q hq0 u j
    have hposi : 0 < (qPow q u i).1 * q + (qPow q u i).2 := by
      have hnz := hu_ne_zero i
      by_cases ha : (qPow q u i).1 = 0
      · by_cases hb : (qPow q u i).2 = 0
        · exact absurd (Prod.ext ha hb) hnz
        · omega
      · have : 1 * q ≤ (qPow q u i).1 * q := Nat.mul_le_mul_right q (by omega)
        omega
    have hposj : 0 < (qPow q u j).1 * q + (qPow q u j).2 := by
      have hnz := hu_ne_zero j
      by_cases ha : (qPow q u j).1 = 0
      · by_cases hb : (qPow q u j).2 = 0
        · exact absurd (Prod.ext ha hb) hnz
        · omega
      · have : 1 * q ≤ (qPow q u j).1 * q := Nat.mul_le_mul_right q (by omega)
        omega
    have hraw : (qPow q u i).1 * q + (qPow q u i).2 = (qPow q u j).1 * q + (qPow q u j).2 := by
      dsimp only [enc] at heq; omega
    have hpeq : qPow q u i = qPow q u j := by
      have h2eq : (qPow q u i).2 = (qPow q u j).2 := by
        have hm1 : ((qPow q u i).1 * q + (qPow q u i).2) % q = (qPow q u i).2 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]
        have hm2 : ((qPow q u j).1 * q + (qPow q u j).2) % q = (qPow q u j).2 := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj2]
        rw [← hm1, hraw, hm2]
      have h1eq : (qPow q u i).1 = (qPow q u j).1 := by
        have : (qPow q u i).1 * q = (qPow q u j).1 * q := by omega
        exact Nat.eq_of_mul_eq_mul_right hq0 this
      exact Prod.ext h1eq h2eq
    let r := j - i
    have hr_pos : 0 < r := by omega
    have hr_lt : r < N521 := by omega
    have hur : qPow q u r = qOne q := by
      have hji : j = i + r := by omega
      rw [hji, qPow_add q hq0] at hpeq
      have hmul := congrArg (qMul q (qPow q v i)) hpeq
      have hvu : qMul q (qPow q v i) (qPow q u i) = qOne q := by
        rw [qMul_comm, ← qPow_mul_base q hq0, huv, qPow_one_pow q hq0]
      rw [hvu, ← qMul_assoc, hvu] at hmul
      have ⟨hr1, hr2⟩ := qPow_lt q hq0 u r
      rw [qMul_one_left q (qPow q u r) hr1 hr2] at hmul
      exact hmul.symm
    have hf := factor2_spec r hr_pos
    rcases hfeq : factor2 r with ⟨e, m⟩
    rw [hfeq] at hf
    dsimp only at hf
    have hm_pos : 0 < m := by omega
    have he_le : e ≤ 520 := by
      by_cases hgt : 521 ≤ e
      · have h2e : N521 ≤ 2 ^ e := by rw [hN521_eq]; exact Nat.pow_le_pow_right (by omega) hgt
        have : 2 ^ e * 1 ≤ 2 ^ e * m := Nat.mul_le_mul_left _ (by omega)
        omega
      · omega
    have hway1 : qPow q u (N520 * m) = qOne q := by
      have hexp : N520 * m = r * 2 ^ (520 - e) := by
        rw [hN520_eq, ← hf.1, Nat.mul_right_comm, ← Nat.pow_add]
        have : e + (520 - e) = 520 := by omega
        rw [this]
      rw [hexp, qPow_mul q hq0, hur, qPow_one_pow q hq0]
    have hway2 : qPow q u (N520 * m) = (q - 1, 0) := by
      rw [qPow_mul q hq0, hu520]
      have hm_odd : m = 2 * (m / 2) + 1 := by omega
      rw [hm_odd]
      exact qPow_neg_one_odd q hq3 (m / 2)
    rw [hway1] at hway2
    have h1 := congrArg Prod.fst hway2
    dsimp only [qOne] at h1
    rw [Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hle := pigeonhole N521 (q * q - 1) enc henc_lt henc_inj
  omega

private theorem no_small_divisor_of_ll (q : Nat) (hq3 : 3 ≤ q) (hq_sq : q * q ≤ P) (hq_dvd : P % q = 0) :
    False := by
  have h519 : qAdd q (qPow q (2, 1) (2 ^ 519)) (qPow q (2, q - 1) (2 ^ 519)) = (0, 0) := by
    have h := ll_ring_invariant q hq3 hq_dvd 519
    rw [llSeq_519_eq_zero, Nat.zero_mod] at h
    exact h
  exact no_small_divisor_aux q (2 ^ 519) (2 ^ 520) (2 ^ 521) hq3 hq_sq (by omega) rfl rfl h519

/-- Theorem: The NIST P-521 Mersenne prime P = 2^521 - 1 is prime.
    Every divisor d with 1 < d < P fails to divide P. -/
theorem P_prime : ∀ d : Nat, 1 < d → d < P → P % d ≠ 0 := by
  intro d hd1 hdP hdvd
  have hPodd : P % 2 = 1 := by unfold P; omega
  by_cases hle : d * d ≤ P
  · have hd3 : 3 ≤ d := by
      by_cases hd2 : d = 2
      · rw [hd2] at hdvd; omega
      · omega
    exact no_small_divisor_of_ll d hd3 hle hdvd
  · let q := P / d
    have hPd : d * q = P := by
      have h := Nat.div_add_mod P d
      rw [hdvd, Nat.add_zero] at h
      exact h
    have hq_lt_d : q < d := by
      have hmul : d * q < d * d := by rw [hPd]; omega
      exact Nat.lt_of_mul_lt_mul_left hmul
    have hq_le : q * q ≤ P :=
      calc q * q ≤ d * q := Nat.mul_le_mul_right q (Nat.le_of_lt hq_lt_d)
        _ = P := hPd
    have hq_dvd : P % q = 0 := by
      rw [← hPd, Nat.mul_mod_left]
    have hq1 : 1 < q := by
      by_cases hle1 : q ≤ 1
      · have h1 : d * q ≤ d * 1 := Nat.mul_le_mul_left d hle1
        rw [Nat.mul_one, hPd] at h1
        omega
      · omega
    have hq3 : 3 ≤ q := by
      by_cases hq2 : q = 2
      · rw [hq2] at hq_dvd; omega
      · omega
    exact no_small_divisor_of_ll q hq3 hq_le hq_dvd

/-! ### Part 3: Extended Euclidean algorithm, integral domain, Fermat's Little Theorem, Euler's criterion -/

/-- Extended Euclidean algorithm returning `(x, y)` such that `a * x + b * y = gcd a b`. -/
private def egcd (a b : Nat) : Int × Int :=
  if b = 0 then (1, 0)
  else
    let (x, y) := egcd b (a % b)
    (y, x - ((a / b : Nat) : Int) * y)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

private theorem egcd_spec (a b : Nat) :
    (a : Int) * (egcd a b).1 + (b : Int) * (egcd a b).2 = (Nat.gcd a b : Int) := by
  unfold egcd
  split
  · rename_i hb0
    subst hb0
    simp [Nat.gcd_zero_right]
  · rename_i hne
    have hlt : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hne)
    have ih := egcd_spec b (a % b)
    rcases heq : egcd b (a % b) with ⟨x, y⟩
    rw [heq] at ih
    dsimp only at ih ⊢
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
    rw [hgcd, ← ih]
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have h := Nat.div_add_mod a b
      have h1 : (a : Int) = ((b * (a / b) + a % b : Nat) : Int) := by rw [h]
      rw [h1, Int.natCast_add, Int.natCast_mul]
    calc (a : Int) * y + (b : Int) * (x - ((a / b : Nat) : Int) * y)
        = ((b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int)) * y +
          (b : Int) * (x - ((a / b : Nat) : Int) * y) := by rw [← hdiv]
      _ = (b : Int) * x + ((a % b : Nat) : Int) * y := by grind
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

/-- Euclid's lemma for P = 2^521 - 1: `P ∣ a * b → P ∣ a ∨ P ∣ b`. -/
theorem P_dvd_mul (a b : Nat) (h : (a * b) % P = 0) : a % P = 0 ∨ b % P = 0 := by
  let g := Nat.gcd a P
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a P
  have hg_dvd_P : g ∣ P := Nat.gcd_dvd_right a P
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a P_pos
  have hg_le : g ≤ P := Nat.le_of_dvd P_pos hg_dvd_P
  by_cases hgP : g = P
  · left
    rw [hgP] at hg_dvd_a
    exact Nat.mod_eq_zero_of_dvd hg_dvd_a
  · by_cases hg1 : g = 1
    · right
      have hbez := egcd_spec a P
      have hgcd1 : (Nat.gcd a P : Int) = 1 := by change (g : Int) = 1; rw [hg1]; rfl
      rw [hgcd1] at hbez
      have hab : ∃ k : Nat, a * b = P * k := ⟨(a * b) / P, by have := Nat.div_add_mod (a * b) P; omega⟩
      rcases hab with ⟨k, hk⟩
      have hbi : (b : Int) = (P : Int) * ((k : Int) * (egcd a P).1 + (b : Int) * (egcd a P).2) := by
        have h2 : (a : Int) * (b : Int) = (P : Int) * (k : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_mul, hk]
        calc (b : Int) = (b : Int) * ((a : Int) * (egcd a P).1 + (P : Int) * (egcd a P).2) := by
              rw [hbez]; omega
          _ = ((a : Int) * (b : Int)) * (egcd a P).1 + (P : Int) * ((b : Int) * (egcd a P).2) := by grind
          _ = (P : Int) * ((k : Int) * (egcd a P).1 + (b : Int) * (egcd a P).2) := by rw [h2]; grind
      have hmod : (b : Int) % (P : Int) = 0 := by
        rw [hbi, Int.mul_emod_right]
      have hmod' : ((b % P : Nat) : Int) = (0 : Nat) := by
        rw [Int.natCast_emod]; exact hmod
      exact Int.ofNat.inj hmod'
    · exfalso
      exact P_prime g (by omega) (by omega) (Nat.mod_eq_zero_of_dvd hg_dvd_P)

/-- Every nonzero element modulo P has an explicit multiplicative inverse `< P`. -/
theorem modP_inv_exists (a : Nat) (ha : a % P ≠ 0) : ∃ inv : Nat, inv < P ∧ (a * inv) % P = 1 := by
  let g := Nat.gcd a P
  have hg_dvd_a : g ∣ a := Nat.gcd_dvd_left a P
  have hg_dvd_P : g ∣ P := Nat.gcd_dvd_right a P
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a P_pos
  have hg_le : g ≤ P := Nat.le_of_dvd P_pos hg_dvd_P
  have hg_ne_P : g ≠ P := by
    intro h
    rw [h] at hg_dvd_a
    exact ha (Nat.mod_eq_zero_of_dvd hg_dvd_a)
  have hg1 : g = 1 := by
    by_cases h1 : g = 1
    · exact h1
    · exact absurd (Nat.mod_eq_zero_of_dvd hg_dvd_P) (P_prime g (by omega) (by omega))
  have hbez := egcd_spec a P
  have hgcd1 : (Nat.gcd a P : Int) = 1 := by change (g : Int) = 1; rw [hg1]; rfl
  rw [hgcd1] at hbez
  let x := (egcd a P).1
  let invI := x % (P : Int)
  have hPposI : (0 : Int) < (P : Int) := Int.ofNat_lt.mpr P_pos
  have hinv_nonneg : 0 ≤ invI := Int.emod_nonneg x (by omega)
  have hinv_lt : invI < (P : Int) := Int.emod_lt_of_pos x hPposI
  refine ⟨invI.toNat, by omega, ?_⟩
  have hcast : (invI.toNat : Int) = invI := Int.toNat_of_nonneg hinv_nonneg
  have hmodI : ((a : Int) * (invI.toNat : Int)) % (P : Int) = 1 % (P : Int) := by
    rw [hcast]
    dsimp only [invI]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    have h1 : (a : Int) * x = 1 - (P : Int) * (egcd a P).2 := by dsimp only [x]; omega
    rw [h1]
    have h2 : 1 - (P : Int) * (egcd a P).2 = 1 + (P : Int) * (-(egcd a P).2) := by grind
    rw [h2, Int.add_mul_emod_self_left]
  have h1lt : 1 < P := by unfold P; omega
  have hmod1 : (1 : Int) % (P : Int) = 1 := Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr h1lt)
  rw [hmod1] at hmodI
  have hmod' : (((a * invI.toNat) % P : Nat) : Int) = (1 : Nat) := by
    rw [Int.natCast_emod, Int.natCast_mul]; exact hmodI
  exact Int.ofNat.inj hmod'

/-- Connect `modPow.go` to mathematical exponentiation `(acc * b ^ e) % m`. -/
private theorem modPow_go_spec (m : Nat) (hm : 1 < m) :
    ∀ (e b acc : Nat), acc < m → modPow.go m b e acc = (acc * b ^ e) % m := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
    intro b acc hacc
    unfold modPow.go
    split
    · rename_i he0
      subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · rename_i hne
      have hhalf : e / 2 < e := Nat.div_lt_self (by omega) (by omega)
      by_cases hodd : e % 2 = 1
      · have hbeq : (e % 2 == 1) = true := by simp [hodd]
        simp only [hbeq, ↓reduceIte]
        have hacc' : (acc * b) % m < m := Nat.mod_lt _ (by omega)
        rw [ih (e / 2) hhalf ((b * b) % m) ((acc * b) % m) hacc']
        have hexp : e = 2 * (e / 2) + 1 := by omega
        calc ((acc * b) % m * ((b * b) % m) ^ (e / 2)) % m
            = (acc * b * ((b * b) ^ (e / 2))) % m := by
              rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
              congr 1
              conv => rhs; rw [hexp, Nat.pow_succ, Nat.pow_mul, Nat.pow_two]
              grind
      · have hbeq : (e % 2 == 1) = false := by simp [hodd]
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ih (e / 2) hhalf ((b * b) % m) acc hacc]
        have hexp : e = 2 * (e / 2) := by omega
        calc (acc * ((b * b) % m) ^ (e / 2)) % m
            = (acc * (b * b) ^ (e / 2)) % m := by
              rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by
              congr 1
              conv => rhs; rw [hexp, Nat.pow_mul, Nat.pow_two]

/-- Theorem: `modPow a e P = (a ^ e) % P` for all `a, e : Nat`. -/
theorem modPow_P_eq (a e : Nat) : modPow a e P = (a ^ e) % P := by
  unfold modPow
  have h1 : 1 < P := by unfold P; omega
  rw [modPow_go_spec P h1 e a 1 h1, Nat.one_mul]

/-- Factorial and binomial coefficients for Freshman's Dream. -/
private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_succ (n : Nat) : fact (n + 1) = (n + 1) * fact n := rfl

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

private theorem binom_gt : ∀ n k, n < k → binom n k = 0
  | 0, 0, h => absurd h (by omega)
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => absurd h (by omega)
  | n + 1, k + 1, h => by
    simp only [binom, binom_gt n k (by omega), binom_gt n (k + 1) (by omega)]

private theorem binom_self : ∀ n, binom n n = 1
  | 0 => rfl
  | n + 1 => by simp only [binom, binom_self n, binom_gt n (n + 1) (by omega), Nat.add_zero]

private theorem fact_mul_binom : ∀ n k, k ≤ n → fact k * fact (n - k) * binom n k = fact n
  | 0, 0, _ => rfl
  | 0, k + 1, h => absurd h (by omega)
  | n + 1, 0, _ => by simp [fact, binom]
  | n + 1, k + 1, h => by
    by_cases heq : k = n
    · subst heq
      simp [binom_self, fact]
    · have hle1 : k ≤ n := by omega
      have hle2 : k + 1 ≤ n := by omega
      have ih1 := fact_mul_binom n k hle1
      have ih2 := fact_mul_binom n (k + 1) hle2
      have hsub : n + 1 - (k + 1) = n - k := by omega
      have hsub2 : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub]
      simp only [binom]
      have hfact_k : fact (k + 1) = (k + 1) * fact k := rfl
      have hfact_nk : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
        conv => lhs; rw [hsub2]
        rw [fact_succ, ← hsub2]
      calc fact (k + 1) * fact (n - k) * (binom n k + binom n (k + 1))
          = (k + 1) * (fact k * fact (n - k) * binom n k)
            + (n - k) * (fact (k + 1) * fact (n - (k + 1)) * binom n (k + 1)) := by
            rw [Nat.mul_add]
            congr 1
            · rw [hfact_k]; grind
            · rw [hfact_nk]; grind
        _ = (k + 1) * fact n + (n - k) * fact n := by rw [ih1, ih2]
        _ = ((k + 1) + (n - k)) * fact n := (Nat.add_mul (k + 1) (n - k) (fact n)).symm
        _ = (n + 1) * fact n := by congr 1; omega
        _ = fact (n + 1) := rfl

private theorem fact_mod_P_ne_zero : ∀ n, n < P → fact n % P ≠ 0
  | 0, _ => by unfold fact P; omega
  | n + 1, h => by
    rw [fact_succ]
    intro h0
    rcases P_dvd_mul (n + 1) (fact n) h0 with h1 | h2
    · rw [Nat.mod_eq_of_lt h] at h1; omega
    · exact fact_mod_P_ne_zero n (by omega) h2

private theorem binom_P_mod_zero (k : Nat) (hk0 : 0 < k) (hkP : k < P) :
    binom P k % P = 0 := by
  have hfb := fact_mul_binom P k (by omega)
  have hP1 : P = (P - 1) + 1 := by unfold P; omega
  have hfactP : fact P % P = 0 := by
    have hf : fact P = P * fact (P - 1) := by
      conv => lhs; rw [hP1]
      rw [fact_succ, ← hP1]
    rw [hf, Nat.mul_mod_right]
  rw [← hfb] at hfactP
  rcases P_dvd_mul (fact k * fact (P - k)) (binom P k) hfactP with h1 | h2
  · rcases P_dvd_mul (fact k) (fact (P - k)) h1 with ha | hb
    · exact absurd ha (fact_mod_P_ne_zero k hkP)
    · exact absurd hb (fact_mod_P_ne_zero (P - k) (by omega))
  · exact h2

private def sumBinom (a n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumBinom a n k + binom n k * a ^ k

private theorem sumBinom_succ (a n k : Nat) :
    sumBinom a n (k + 1) = sumBinom a n k + binom n k * a ^ k := rfl

/-- Pascal's identity lifted to partial binomial sums:
    ∑_{j=0}^k C(n+1, j) a^j = (∑_{j=0}^k C(n, j) a^j) + a * (∑_{j=0}^{k-1} C(n, j) a^j). -/
private theorem sumBinom_step (a n : Nat) :
    ∀ k, sumBinom a (n + 1) (k + 1) =
         sumBinom a n (k + 1) + a * sumBinom a n k := by
  intro k
  induction k with
  | zero =>
    simp [sumBinom, binom, Nat.pow_zero]
  | succ k ih =>
    rw [sumBinom_succ, ih, sumBinom_succ a n (k + 1), sumBinom_succ a n k]
    simp only [binom]
    rw [Nat.add_mul, Nat.mul_add, Nat.pow_succ]
    have hcomm : binom n k * (a ^ k * a) = a * (binom n k * a ^ k) := by
      rw [← Nat.mul_assoc, Nat.mul_comm _ a]
    rw [hcomm]
    omega

private theorem binom_thm (a : Nat) : ∀ n, (a + 1) ^ n = sumBinom a n (n + 1)
  | 0 => by simp [sumBinom, binom]
  | n + 1 => by
    rw [Nat.pow_succ, binom_thm a n, Nat.mul_add, Nat.mul_one, sumBinom_step, sumBinom_succ a n (n + 1)]
    have hgt : binom n (n + 1) = 0 := binom_gt n (n + 1) (by omega)
    rw [hgt, Nat.zero_mul, Nat.add_zero, Nat.mul_comm _ a]
    omega

private theorem sumBinom_P_mid (a : Nat) :
    ∀ k, 1 ≤ k → k ≤ P → sumBinom a P k % P = 1 := by
  intro k hk1 hkP
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      simp only [sumBinom, binom, Nat.zero_add, Nat.pow_zero, Nat.mul_one]
      have h1 : 1 < P := by unfold P; omega
      exact Nat.mod_eq_of_lt h1
    · rw [sumBinom_succ, Nat.add_mod, ih (by omega) (by omega), Nat.mul_mod,
          binom_P_mod_zero k (by omega) (by omega), Nat.zero_mul, Nat.zero_mod, Nat.add_zero]
      have h1 : 1 < P := by unfold P; omega
      exact Nat.mod_eq_of_lt h1

/-- Freshman's Dream modulo P = 2^521 - 1. -/
theorem freshman_dream_P (a : Nat) : (a + 1) ^ P % P = (a ^ P + 1) % P := by
  rw [binom_thm, sumBinom_succ, binom_self, Nat.one_mul]
  rw [Nat.add_mod, sumBinom_P_mid a P (by unfold P; omega) (Nat.le_refl P), Nat.add_comm]
  rw [Nat.add_mod (a ^ P % P) 1 P, Nat.mod_mod, ← Nat.add_mod]

/-- Fermat's Little Theorem (additive form): `a^P ≡ a (mod P)` for all `a : Nat`. -/
theorem fermat_pow_P (a : Nat) : a ^ P % P = a % P := by
  induction a with
  | zero =>
    have hP0 : P ≠ 0 := by unfold P; omega
    rw [Nat.zero_pow (by omega)]
  | succ a ih =>
    rw [freshman_dream_P, Nat.add_mod, ih, ← Nat.add_mod]

/-- Theorem: Fermat's Little Theorem for P = 2^521 - 1:
    for all `a` with `a % P ≠ 0`, `modPow a (P - 1) P = 1`. -/
theorem fermat_little_P (a : Nat) (ha : a % P ≠ 0) : modPow a (P - 1) P = 1 := by
  rw [modPow_P_eq]
  have hf := fermat_pow_P a
  have hP1 : P = (P - 1) + 1 := by unfold P; omega
  have hmul : a * a ^ (P - 1) = a ^ P := by
    conv => rhs; rw [hP1, Nat.pow_succ, Nat.mul_comm]
  have hprod : (a * (a ^ (P - 1) % P + P - 1)) % P = 0 := by
    have hmod_a : (a * (a ^ (P - 1) % P)) % P = a % P := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, hmul, hf]
    let r := a ^ (P - 1) % P
    have hI : ((a : Int) * ((r : Int) + (P : Int) - 1)) % (P : Int) = 0 := by
      have hma : ((a : Int) * (r : Int)) % (P : Int) = (a : Int) % (P : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_emod, hmod_a, Int.natCast_emod]
      have hexp : (a : Int) * ((r : Int) + (P : Int) - 1) =
          ((a : Int) * (r : Int) - (a : Int)) + (P : Int) * (a : Int) := by grind
      rw [hexp, Int.add_mul_emod_self_left, Int.sub_emod, hma, Int.sub_self, Int.zero_emod]
    have hge1 : 1 ≤ r + P := by unfold P; omega
    have hcast : ((a * (r + P - 1) : Nat) : Int) = (a : Int) * ((r : Int) + (P : Int) - 1) := by
      rw [Int.natCast_mul, Int.ofNat_sub hge1, Int.natCast_add]; rfl
    rw [← hcast] at hI
    have hmod' : (((a * (r + P - 1)) % P : Nat) : Int) = (0 : Nat) := by
      rw [Int.natCast_emod]; exact hI
    exact Int.ofNat.inj hmod'
  rcases P_dvd_mul a (a ^ (P - 1) % P + P - 1) hprod with h0 | h1
  · exact absurd h0 ha
  · have hlt : a ^ (P - 1) % P < P := Nat.mod_lt _ P_pos
    by_cases h0' : a ^ (P - 1) % P = 0
    · rw [h0'] at h1
      have hlt' : 0 + P - 1 < P := by unfold P; omega
      rw [Nat.mod_eq_of_lt hlt'] at h1
      unfold P at h1; omega
    · have heq : a ^ (P - 1) % P + P - 1 = (a ^ (P - 1) % P - 1) + P * 1 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h1
      omega

/-- Theorem: `feInvNat` computes the exact multiplicative inverse modulo P for all `a % P ≠ 0`. -/
theorem feInvNat_mul_self (a : Nat) (ha : a % P ≠ 0) : (a * feInvNat a) % P = 1 := by
  unfold feInvNat
  rw [modPow_P_eq]
  have h1 : (a * ((a % P) ^ (P - 2) % P)) % P = (a ^ (P - 1)) % P := by
    rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
    have hP2 : P - 1 = (P - 2) + 1 := by unfold P; omega
    conv => rhs; rw [hP2, Nat.pow_succ, Nat.mul_comm]
  rw [h1, ← modPow_P_eq]
  exact fermat_little_P a ha

/-- Theorem: Euler's criterion modulo P = 2^521 - 1:
    for all `a` with `a % P ≠ 0`, `a^((P-1)/2) % P` is either `1` or `P - 1`. -/
theorem euler_criterion_P (a : Nat) (ha : a % P ≠ 0) :
    modPow a ((P - 1) / 2) P = 1 ∨ modPow a ((P - 1) / 2) P = P - 1 := by
  let x := modPow a ((P - 1) / 2) P
  have hx_lt : x < P := by
    dsimp only [x]; rw [modPow_P_eq]; exact Nat.mod_lt _ P_pos
  have hx_sq : (x * x) % P = 1 := by
    dsimp only [x]
    rw [modPow_P_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
    have hsum : (P - 1) / 2 + (P - 1) / 2 = P - 1 := by unfold P; omega
    rw [hsum, ← modPow_P_eq]
    exact fermat_little_P a ha
  have hprod : ((x + P - 1) * (x + 1)) % P = 0 := by
    have hI : (((x : Int) + (P : Int) - 1) * ((x : Int) + 1)) % (P : Int) = 0 := by
      have hsqI : ((x : Int) * (x : Int)) % (P : Int) = 1 % (P : Int) := by
        have h1lt : (1 : Int) < (P : Int) := by unfold P; omega
        rw [Int.emod_eq_of_lt (by omega) h1lt]
        rw [← Int.natCast_mul, ← Int.natCast_emod, hx_sq]; rfl
      have hexp : ((x : Int) + (P : Int) - 1) * ((x : Int) + 1) =
          ((x : Int) * (x : Int) - 1) + (P : Int) * ((x : Int) + 1) := by grind
      rw [hexp, Int.add_mul_emod_self_left, Int.sub_emod, hsqI, Int.sub_self, Int.zero_emod]
    have hge1 : 1 ≤ x + P := by unfold P; omega
    have hcast : (((x + P - 1) * (x + 1) : Nat) : Int) =
        ((x : Int) + (P : Int) - 1) * ((x : Int) + 1) := by
      rw [Int.natCast_mul, Int.ofNat_sub hge1, Int.natCast_add, Int.natCast_add]; rfl
    rw [← hcast] at hI
    have hmod' : ((((x + P - 1) * (x + 1)) % P : Nat) : Int) = (0 : Nat) := by
      rw [Int.natCast_emod]; exact hI
    exact Int.ofNat.inj hmod'
  rcases P_dvd_mul (x + P - 1) (x + 1) hprod with h1 | h2
  · left
    by_cases hx0 : x = 0
    · rw [hx0] at hx_sq; unfold P at hx_sq; omega
    · have heq : x + P - 1 = (x - 1) + P * 1 := by omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h1
      omega
  · right
    by_cases hlt : x + 1 < P
    · rw [Nat.mod_eq_of_lt hlt] at h2; omega
    · omega

/-- Helper: integer modular exponentiation respects `a % m`. -/
private theorem int_pow_emod (a m : Int) : ∀ e : Nat, (a ^ e) % m = ((a % m) ^ e) % m
  | 0 => by simp
  | e + 1 => by
    rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, int_pow_emod a m e,
        Int.mul_emod ((a % m) ^ e), Int.emod_emod]

/-- Theorem: `Z = -4` (`P - 4`) is a quadratic non-residue modulo P = 2^521 - 1. -/
theorem non_sq_neg4 : modPow (P - 4) ((P - 1) / 2) P = P - 1 := by
  rw [modPow_P_eq]
  have h2 : modPow 2 (P - 1) P = 1 := fermat_little_P 2 (by unfold P; omega)
  rw [modPow_P_eq] at h2
  have h4 : (4 ^ ((P - 1) / 2)) % P = 1 := by
    have hpow : 4 ^ ((P - 1) / 2) = 2 ^ (P - 1) := by
      have h42 : (4 : Nat) = 2 ^ 2 := by decide
      rw [h42, ← Nat.pow_mul]
      congr 1
    rw [hpow, h2]
  have hodd : (P - 1) / 2 % 2 = 1 := by unfold P; omega
  have hneg1 : ((-1 : Int) ^ ((P - 1) / 2)) = -1 := by
    have hm : (P - 1) / 2 = 2 * (((P - 1) / 2) / 2) + 1 := by omega
    rw [hm, Int.pow_succ, Int.pow_mul]
    have hsq : (-1 : Int) ^ 2 = 1 := by decide
    rw [hsq, Int.one_pow]
    omega
  have hI : (((P - 4 : Nat) : Int) ^ ((P - 1) / 2)) % (P : Int) = ((P - 1 : Nat) : Int) % (P : Int) := by
    have hP4 : ((P - 4 : Nat) : Int) % (P : Int) = ((-1 : Int) * 4) % (P : Int) := by
      have hPge : 4 ≤ P := by unfold P; omega
      have heq : ((P - 4 : Nat) : Int) = (-1 : Int) * 4 + (P : Int) * 1 := by omega
      rw [heq, Int.add_mul_emod_self_left]
    rw [int_pow_emod, hP4, ← int_pow_emod, Int.mul_pow, hneg1, Int.mul_emod]
    have h4I : ((4 : Int) ^ ((P - 1) / 2)) % (P : Int) = 1 := by
      have hc : (((4 ^ ((P - 1) / 2)) % P : Nat) : Int) = (1 : Int) := by
        rw [h4]; rfl
      rw [Int.natCast_emod, Int.natCast_pow] at hc
      exact hc
    rw [h4I]
    have hPge1 : 1 ≤ P := by unfold P; omega
    have hrhs : ((P - 1 : Nat) : Int) = -1 + (P : Int) * 1 := by omega
    rw [hrhs, Int.add_mul_emod_self_left]
    have hneg : (-1 : Int) % (P : Int) * 1 = -1 % (P : Int) := by omega
    rw [hneg, Int.emod_emod]
  have hlt1 : P - 1 < P := by unfold P; omega
  have hcast : (((P - 4) ^ ((P - 1) / 2) % P : Nat) : Int) = ((P - 1 : Nat) : Int) := by
    have h1 : (((P - 4) ^ ((P - 1) / 2) % P : Nat) : Int) = (((P - 4 : Nat) : Int) ^ ((P - 1) / 2)) % (P : Int) := by
      rw [Int.natCast_emod, Int.natCast_pow]
    rw [h1, hI]
    exact Int.emod_eq_of_lt (by omega) (Int.ofNat_lt.mpr hlt1)
  exact Int.ofNat.inj hcast

/-- Theorem: `feSqrtNat` is sound — any returned `some y` satisfies `y < P` and `y^2 ≡ a (mod P)`. -/
theorem feSqrtNat_sound (a y : Nat) (h : feSqrtNat a = some y) :
    y < P ∧ (y * y) % P = a % P := by
  unfold feSqrtNat at h
  dsimp only at h
  split at h
  · rename_i hcheck
    injection h with hy
    subst hy
    refine ⟨?_, ?_⟩
    · rw [modPow_P_eq]; exact Nat.mod_lt _ P_pos
    · exact beq_iff_eq.mp hcheck
  · cases h

/-- Theorem: `feSqrtNat` is complete — whenever `a % P = 0` or `a^((P-1)/2) ≡ 1 (mod P)`,
    `feSqrtNat a` returns `some y` with `y < P` and `y^2 ≡ a (mod P)`. -/
theorem feSqrtNat_complete (a : Nat)
    (h : a % P = 0 ∨ modPow a ((P - 1) / 2) P = 1) :
    ∃ y : Nat, feSqrtNat a = some y ∧ y < P ∧ (y * y) % P = a % P := by
  let E519 : Nat := 2 ^ 519
  let y := modPow (a % P) E519 P
  have hy_lt : y < P := by
    dsimp only [y]; rw [modPow_P_eq]; exact Nat.mod_lt _ P_pos
  have hy_sq : (y * y) % P = a % P := by
    dsimp only [y]
    rw [modPow_P_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]
    have hexp : E519 + E519 = (P + 1) / 2 := by dsimp only [E519]; unfold P; omega
    rw [hexp]
    rcases h with h0 | h1
    · rw [h0, Nat.zero_pow (by unfold P; omega), Nat.zero_mod]
    · have hsplit : (P + 1) / 2 = (P - 1) / 2 + 1 := by unfold P; omega
      rw [hsplit, Nat.pow_succ, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      rw [modPow_P_eq] at h1
      rw [h1, Nat.one_mul, Nat.mod_mod]
  refine ⟨y, ?_, hy_lt, hy_sq⟩
  unfold feSqrtNat
  dsimp only
  have hbeq : ((y * y) % P == a % P) = true := beq_iff_eq.mpr hy_sq
  change (if ((y * y) % P == a % P) = true then some y else none) = some y
  rw [hbeq]
  rfl

end Secp521r1.Prime
