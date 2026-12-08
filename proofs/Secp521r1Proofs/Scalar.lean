/-
  Formal verification of NIST P-521 scalar arithmetic mod n (9x64-bit limbs).
-/

set_option exponentiation.threshold 1024

namespace Secp521r1.Scalar

/-- NIST P-521 prime group order n. -/
def N : Nat :=
  0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409

/-- Pseudo-Mersenne complement c = 2^521 - n (259 bits). -/
def C : Nat := 2 ^ 521 - N

/-- Half order floor(n / 2) for ECDSA low-S normalization. -/
def N_HALF : Nat := N / 2

theorem N_pos : 0 < N := by unfold N; omega
theorem N_lt_2_521 : N < 2 ^ 521 := by unfold N; omega
theorem C_lt_259 : C < 2 ^ 259 := by unfold C N; omega
theorem pow2_521_eq_N_add_C : 2 ^ 521 = N + C := by unfold C N; omega
theorem pow2_521_mod_N : 2 ^ 521 % N = C := by unfold C N; omega

/-- Verify 9x64-bit limb encodings of `N`, `C = 2^521 - N`, and `N_HALF`. -/
theorem limbs_N_exact :
    0xbb6fb71e91386409
    + 0x3bb5c9b8899c47ae * 2 ^ 64
    + 0x7fcc0148f709a5d0 * 2 ^ 128
    + 0x51868783bf2f966b * 2 ^ 192
    + 0xfffffffffffffffa * 2 ^ 256
    + 0xffffffffffffffff * 2 ^ 320
    + 0xffffffffffffffff * 2 ^ 384
    + 0xffffffffffffffff * 2 ^ 448
    + 0x00000000000001ff * 2 ^ 512 = N := by
  unfold N; omega

theorem limbs_C_exact :
    0x449048e16ec79bf7
    + 0xc44a36477663b851 * 2 ^ 64
    + 0x8033feb708f65a2f * 2 ^ 128
    + 0xae79787c40d06994 * 2 ^ 192
    + 0x0000000000000005 * 2 ^ 256 = C := by
  unfold C N; omega

theorem limbs_NHALF_exact :
    0x5db7db8f489c3204
    + 0x1ddae4dc44ce23d7 * 2 ^ 64
    + 0xbfe600a47b84d2e8 * 2 ^ 128
    + 0x28c343c1df97cb35 * 2 ^ 192
    + 0xfffffffffffffffd * 2 ^ 256
    + 0xffffffffffffffff * 2 ^ 320
    + 0xffffffffffffffff * 2 ^ 384
    + 0xffffffffffffffff * 2 ^ 448
    + 0x00000000000000ff * 2 ^ 512 = N_HALF := by
  unfold N_HALF N; omega

/-- Fundamental folding lemma: replacing 2^521 with C preserves value modulo N. -/
theorem fold521_mod_N (x : Nat) : (x % 2 ^ 521 + (x / 2 ^ 521) * C) % N = x % N := by
  have hdm := Nat.div_add_mod x (2 ^ 521)
  have h2 : (x % 2 ^ 521 + (x / 2 ^ 521) * C) + N * (x / 2 ^ 521) = x := by
    have hmul : (x / 2 ^ 521) * C + N * (x / 2 ^ 521) = 2 ^ 521 * (x / 2 ^ 521) := by
      rw [Nat.mul_comm (x / 2 ^ 521) C, ← Nat.add_mul, Nat.add_comm C N, ← pow2_521_eq_N_add_C]
    omega
  calc
    (x % 2 ^ 521 + (x / 2 ^ 521) * C) % N
      = ((x % 2 ^ 521 + (x / 2 ^ 521) * C) + N * (x / 2 ^ 521)) % N := by
          rw [Nat.add_mul_mod_self_left]
    _ = x % N := by rw [h2]

/-- Conditional subtraction of N (matches `secp521r1_scalar_csub_n`). -/
def csubN (x : Nat) : Nat := if x ≥ N then x - N else x

theorem csubN_mod (x : Nat) : csubN x % N = x % N := by
  unfold csubN
  by_cases h : x ≥ N
  · simp only [h, ↓reduceIte]
    have h2 : x - N + N * 1 = x := by omega
    calc (x - N) % N = (x - N + N * 1) % N := by rw [Nat.add_mul_mod_self_left]
      _ = x % N := by rw [h2]
  · simp only [h, ↓reduceIte]

theorem csubN_csubN_lt (v : Nat) (hv : v < 3 * N) : csubN (csubN v) < N := by
  unfold csubN
  by_cases h1 : v ≥ N
  · simp only [h1, ↓reduceIte]
    by_cases h2 : v - N ≥ N
    · simp only [h2, ↓reduceIte]; omega
    · simp only [h2, ↓reduceIte]; omega
  · simp only [h1, ↓reduceIte]; omega

/-- Double-fold pseudo-Mersenne reduction of a 1042-bit product modulo `N`. -/
def reduce1042 (p : Nat) : Nat :=
  let t := p % 2 ^ 521 + (p / 2 ^ 521) * C
  let u := t % 2 ^ 521 + (t / 2 ^ 521) * C
  let v := u % 2 ^ 521 + (u / 2 ^ 521) * C
  csubN (csubN v)

/-- Theorem: `reduce1042` computes exact `p % N` with output strictly `< N` for ALL `p < 2^1042`
    (covering both 521x521 products `a*b < n^2` and 128-byte uniform nonces `< 2^1024`). -/
theorem reduce1042_correct (p : Nat) (hp : p < 2 ^ 1042) :
    reduce1042 p < N ∧ reduce1042 p = p % N := by
  have hmod : reduce1042 p % N = p % N := by
    unfold reduce1042
    dsimp only
    rw [csubN_mod, csubN_mod, fold521_mod_N, fold521_mod_N, fold521_mod_N]
  have hlt : reduce1042 p < N := by
    unfold reduce1042
    dsimp only
    apply csubN_csubN_lt
    unfold C N
    omega
  exact ⟨hlt, by rw [← Nat.mod_eq_of_lt hlt, hmod]⟩

/-- Decode and reduce a 66-byte big-endian scalar modulo `N`. -/
def scalarSetB66 (x : Nat) : Nat :=
  let w := x % 2 ^ 521 + (x / 2 ^ 521) * C
  csubN (csubN w)

/-- Theorem: `scalarSetB66` reduces any arbitrary 66-byte integer (`< 2^528`) canonically mod `N`. -/
theorem scalarSetB66_correct (x : Nat) (hx : x < 2 ^ 528) :
    scalarSetB66 x < N ∧ scalarSetB66 x = x % N := by
  have hmod : scalarSetB66 x % N = x % N := by
    unfold scalarSetB66
    dsimp only
    rw [csubN_mod, csubN_mod, fold521_mod_N]
  have hlt : scalarSetB66 x < N := by
    unfold scalarSetB66
    dsimp only
    apply csubN_csubN_lt
    unfold C N
    omega
  exact ⟨hlt, by rw [← Nat.mod_eq_of_lt hlt, hmod]⟩

/-- Theorem: Every 64-byte SHA-512 digest is strictly less than N (never overflows). -/
theorem scalarSetB64_lt_N (x : Nat) (hx : x < 2 ^ 512) : x < N := by
  unfold N; omega

/-- Theorem: ECDSA low-S normalization maps any high-S scalar in `(N/2, N)` into `[1, N/2]`. -/
theorem low_s_negate (s : Nat) (hhi : N_HALF < s) (hlt : s < N) :
    0 < N - s ∧ N - s ≤ N_HALF := by
  unfold N_HALF N at *
  omega

/-- Theorem: The exponent decomposition in `secp521r1_scalar_inverse` (260 leading 1-bits,
    followed by bit 260 = 1 and the 260-bit `exp_lo` nibbles) equals `N - 2` exactly. -/
theorem scalarInv_exponent_exact :
    let top260 := 2 ^ 260 - 1
    let exp_lo :=
      0xbb6fb71e91386407
      + 0x3bb5c9b8899c47ae * 2 ^ 64
      + 0x7fcc0148f709a5d0 * 2 ^ 128
      + 0x51868783bf2f966b * 2 ^ 192
      + 0x000000000000001a * 2 ^ 256
    top260 * 2 ^ 261 + exp_lo = N - 2 := by
  unfold N; omega

/-- Theorem: Context blinding `(s + b) - b == s (mod N)`. -/
theorem blinding_cancels (s b : Nat) :
    ((s % N + b % N) % N + (N - b % N) % N) % N = s % N := by
  have hb : b % N < N := Nat.mod_lt b N_pos
  have hs : s % N < N := Nat.mod_lt s N_pos
  by_cases h0 : b % N = 0
  · simp [h0]
  · have hsub : (N - b % N) % N = N - b % N := Nat.mod_eq_of_lt (by omega)
    rw [hsub]
    by_cases hsum : s % N + b % N < N
    · rw [Nat.mod_eq_of_lt hsum]
      have eq1 : s % N + b % N + (N - b % N) = s % N + N * 1 := by omega
      rw [eq1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    · have hmod : (s % N + b % N) % N = s % N + b % N - N := by
        have eq2 : (s % N + b % N - N) + N * 1 = s % N + b % N := by omega
        calc (s % N + b % N) % N
            = ((s % N + b % N - N) + N * 1) % N := by rw [eq2]
          _ = (s % N + b % N - N) % N := by rw [Nat.add_mul_mod_self_left]
          _ = s % N + b % N - N := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have eq3 : s % N + b % N - N + (N - b % N) = s % N := by omega
      rw [eq3, Nat.mod_eq_of_lt hs]

/-- Theorem: Scalar addition `csubN (a + b)` matches `(a + b) % N` and `< N` for all `a, b < N`. -/
theorem scalarAdd_correct (a b : Nat) (ha : a < N) (hb : b < N) :
    csubN (a + b) < N ∧ csubN (a + b) = (a + b) % N := by
  have hmod := csubN_mod (a + b)
  have hlt : csubN (a + b) < N := by
    unfold csubN
    by_cases h : a + b ≥ N
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte]; omega
  exact ⟨hlt, by rw [← Nat.mod_eq_of_lt hlt, hmod]⟩

/-- Theorem: Scalar negation matches `-a mod N` and cancels `a` modulo `N`. -/
def scalarNeg (a : Nat) : Nat := if a == 0 then 0 else N - a

theorem scalarNeg_correct (a : Nat) (ha : a < N) :
    scalarNeg a < N ∧ (a + scalarNeg a) % N = 0 := by
  unfold scalarNeg
  by_cases h0 : a = 0
  · simp [h0, N_pos]
  · have hne : (a == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    have eq1 : a + (N - a) = N := by omega
    rw [eq1, Nat.mod_self]

/-- Theorem: Product of any two canonical scalars fits strictly below `2^1042`,
    so `reduce1042 (a * b)` is exact multiplication modulo `N`. -/
theorem scalarMul_reduce1042_exact (a b : Nat) (ha : a < N) (hb : b < N) :
    a * b < 2 ^ 1042 ∧ reduce1042 (a * b) < N ∧ reduce1042 (a * b) = (a * b) % N := by
  have ha' : a < 2 ^ 521 := Nat.lt_trans ha N_lt_2_521
  have hb' : b < 2 ^ 521 := Nat.lt_trans hb N_lt_2_521
  have hprod : a * b < 2 ^ 1042 := by
    calc a * b < 2 ^ 521 * 2 ^ 521 := Nat.mul_lt_mul_of_lt_of_lt ha' hb'
    _ = 2 ^ 1042 := by omega
  have ⟨hlt, heq⟩ := reduce1042_correct (a * b) hprod
  exact ⟨hprod, hlt, heq⟩

/-- Theorem: RFC 6979 Section 2.3.2 `bits2int` for P-521 (`qlen = 521` from 128-byte HMAC-SHA-512 output `T`):
    taking `T[0..65] >> 7` equals `T / 2^(1024 - 521) = T / 2^503` and fits in 521 bits. -/
theorem rfc6979_bits2int_p521_exact (raw : Nat) (hraw : raw < 2 ^ 1024) :
    let top66 := raw / 2 ^ 496  -- first 66 bytes (528 bits) of 128-byte buffer
    top66 / 2 ^ 7 = raw / 2 ^ 503 ∧ top66 / 2 ^ 7 < 2 ^ 521 := by
  dsimp only
  rw [Nat.div_div_eq_div_mul]
  have hpow : 2 ^ 496 * 2 ^ 7 = 2 ^ 503 := by omega
  rw [hpow]
  exact ⟨rfl, by omega⟩

end Secp521r1.Scalar
