/-
  Formal specification and verification of canonical ASN.1 DER encoding and
  decoding for NIST P-521 ECDSA signatures:
    - Minimal big-endian positive integer encoding (leading 0x00 iff MSB ≥ 0x80)
    - Strict short-form (< 128) and long-form (0x81 <len>, ≥ 128) SEQUENCE lengths
    - Universal length bounds: 8 ≤ (derEncode r s).length ≤ 139 for 0 < r, s < N
    - Universal roundtrip: derDecode (derEncode r s) = some (r, s)
    - Universal canonicity / non-malleability: derDecode bs = some (r, s) → derEncode r s = bs
-/

import Secp521r1Proofs.Scalar

set_option exponentiation.threshold 1024

namespace Secp521r1.DER

open Secp521r1.Scalar

/-! ### Part 1: Minimal big-endian positive integer byte codec -/

/-- Big-endian unsigned decoding of a byte list. -/
def beBytesToNat (bs : List UInt8) : Nat :=
  bs.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- Minimal big-endian unsigned encoding of a positive integer (no leading zero bytes). -/
def natToBeBytesPos (v : Nat) : List UInt8 :=
  if v < 256 then [UInt8.ofNat v]
  else natToBeBytesPos (v / 256) ++ [UInt8.ofNat (v % 256)]
termination_by v

private theorem foldl_be_step (bs : List UInt8) (init : Nat) :
    bs.foldl (fun acc b => acc * 256 + b.toNat) init =
    init * 256 ^ bs.length + beBytesToNat bs := by
  induction bs generalizing init with
  | nil => simp [beBytesToNat]
  | cons b rest ih =>
    unfold beBytesToNat
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (init * 256 + b.toNat), ih b.toNat]
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
    grind

theorem beBytesToNat_append (a b : List UInt8) :
    beBytesToNat (a ++ b) = beBytesToNat a * 256 ^ b.length + beBytesToNat b := by
  unfold beBytesToNat
  rw [List.foldl_append]
  exact foldl_be_step b _

theorem beBytesToNat_singleton (b : UInt8) : beBytesToNat [b] = b.toNat := by
  simp [beBytesToNat]

theorem beBytesToNat_cons (b : UInt8) (rest : List UInt8) :
    beBytesToNat (b :: rest) = b.toNat * 256 ^ rest.length + beBytesToNat rest := by
  have h := beBytesToNat_append [b] rest
  simpa [beBytesToNat_singleton] using h

theorem beBytesToNat_lt_pow (bs : List UInt8) : beBytesToNat bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [beBytesToNat]
  | cons b rest ih =>
    rw [beBytesToNat_cons, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt
    have hmul : b.toNat * 256 ^ rest.length ≤ 255 * 256 ^ rest.length :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem natToBeBytesPos_ne_nil (v : Nat) : natToBeBytesPos v ≠ [] := by
  unfold natToBeBytesPos
  split
  · simp
  · intro h
    have := List.append_eq_nil_iff.mp h
    simp at this

theorem natToBeBytesPos_head_ne_zero (v : Nat) (hv : 0 < v) :
    ∀ b rest, natToBeBytesPos v = b :: rest → b.toNat ≠ 0 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro b rest heq
    unfold natToBeBytesPos at heq
    split at heq
    · rename_i hlt
      injection heq with hb _
      subst hb
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
      omega
    · rename_i hge
      have hdiv_pos : 0 < v / 256 := by omega
      have hdiv_lt : v / 256 < v := by omega
      have hne := natToBeBytesPos_ne_nil (v / 256)
      rcases List.exists_cons_of_ne_nil hne with ⟨b0, r0, hr0⟩
      rw [hr0, List.cons_append] at heq
      injection heq with hb _
      subst hb
      exact ih (v / 256) hdiv_lt hdiv_pos b0 r0 hr0

theorem beBytesToNat_natToBeBytesPos (v : Nat) :
    beBytesToNat (natToBeBytesPos v) = v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold natToBeBytesPos
    split
    · rename_i hlt
      simp [beBytesToNat, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    · rename_i hge
      rw [beBytesToNat_append, beBytesToNat_singleton]
      simp only [List.length_singleton, Nat.pow_one]
      have hdiv_lt : v / 256 < v := by omega
      rw [ih (v / 256) hdiv_lt]
      have hmod_lt : v % 256 < 256 := Nat.mod_lt _ (by omega)
      simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hmod_lt]
      omega

/-- Every non-empty list decomposes as `init ++ [last]`. -/
private theorem list_snoc_exists {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    have ⟨init, last, heq⟩ := list_snoc_exists (y :: rest) (by simp)
    exact ⟨x :: init, last, by simp [heq]⟩

theorem natToBeBytesPos_beBytesToNat (bs : List UInt8) :
    ∀ b rest, bs = b :: rest → b.toNat ≠ 0 → natToBeBytesPos (beBytesToNat bs) = bs := by
  -- Strong induction on bs.length
  suffices h : ∀ n (bs : List UInt8), bs.length = n →
      ∀ b rest, bs = b :: rest → b.toNat ≠ 0 → natToBeBytesPos (beBytesToNat bs) = bs from
    h bs.length bs rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bs hlen b rest heq hb
    have hne : bs ≠ [] := by rw [heq]; simp
    rcases list_snoc_exists bs hne with ⟨xs, x, hsnoc⟩
    cases xs with
    | nil =>
      rw [hsnoc] at heq ⊢
      simp only [List.nil_append] at heq ⊢
      injection heq with hbx hnil
      subst hbx; subst hnil
      simp only [beBytesToNat_singleton]
      unfold natToBeBytesPos
      have hxlt : x.toNat < 256 := x.toNat_lt
      simp only [hxlt, ↓reduceIte]
      congr 1
      exact UInt8.ofNat_toNat
    | cons y ys =>
      rw [hsnoc] at heq hlen ⊢
      simp only [List.cons_append] at heq
      injection heq with hby hrest
      subst hby
      have hval : beBytesToNat ((y :: ys) ++ [x]) = beBytesToNat (y :: ys) * 256 + x.toNat := by
        rw [beBytesToNat_append, beBytesToNat_singleton]; simp
      have hy_pos : 0 < beBytesToNat (y :: ys) := by
        rw [beBytesToNat_cons]
        have hp : 0 < 256 ^ ys.length := Nat.pow_pos (by omega)
        have : 1 * 256 ^ ys.length ≤ y.toNat * 256 ^ ys.length := Nat.mul_le_mul_right _ (by omega)
        omega
      have hxlt : x.toNat < 256 := x.toNat_lt
      have hge256 : ¬ (beBytesToNat ((y :: ys) ++ [x]) < 256) := by omega
      unfold natToBeBytesPos
      simp only [hge256, ↓reduceIte]
      have hdiv : beBytesToNat ((y :: ys) ++ [x]) / 256 = beBytesToNat (y :: ys) := by omega
      have hmod : beBytesToNat ((y :: ys) ++ [x]) % 256 = x.toNat := by omega
      have hylen : (y :: ys).length < n := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      rw [hdiv, hmod, ih (y :: ys).length hylen (y :: ys) rfl y ys rfl hb]
      congr 2
      exact UInt8.ofNat_toNat

theorem natToBeBytesPos_len_le : ∀ k v, 0 < v → v < 256 ^ k → (natToBeBytesPos v).length ≤ k
  | 0, v, hv0, hv => by simp at hv; omega
  | k + 1, v, _, hv => by
    unfold natToBeBytesPos
    split
    · simp
    · rename_i hge
      simp only [List.length_append, List.length_singleton]
      have hdiv_pos : 0 < v / 256 := by omega
      have hdiv : v / 256 < 256 ^ k := by
        rw [Nat.pow_succ] at hv; omega
      have ih := natToBeBytesPos_len_le k (v / 256) hdiv_pos hdiv
      omega

theorem natToBeBytesPos_len_ge_one (v : Nat) : 1 ≤ (natToBeBytesPos v).length := by
  have hne := natToBeBytesPos_ne_nil v
  cases h : natToBeBytesPos v with
  | nil => exact absurd h hne
  | cons _ _ => simp

/-! ### Part 2: ASN.1 DER signed-positive integer payload and TLV -/

/-- Canonical DER INTEGER content bytes for a positive scalar `v > 0`.
    Prepends `0x00` if and only if the most-significant byte has bit 7 set (≥ 0x80). -/
def derIntBody (v : Nat) : List UInt8 :=
  let raw := natToBeBytesPos v
  match raw with
  | [] => [0]
  | b :: rest => if b.toNat ≥ 128 then (0 : UInt8) :: b :: rest else b :: rest

/-- Strict DER INTEGER content decoder: rejects empty, negative (MSB ≥ 0x80),
    non-minimal leading 0x00, and zero value. -/
def derDecodeIntBody (bs : List UInt8) : Option Nat :=
  match bs with
  | [] => none
  | b0 :: rest =>
    if b0.toNat ≥ 128 then none
    else if b0 == 0 then
      match rest with
      | [] => none
      | b1 :: r1 =>
        if b1.toNat ≥ 128 then some (beBytesToNat (b1 :: r1))
        else none
    else
      some (beBytesToNat (b0 :: rest))

theorem derDecodeIntBody_derIntBody (v : Nat) (hv : 0 < v) :
    derDecodeIntBody (derIntBody v) = some v := by
  unfold derIntBody
  have hne := natToBeBytesPos_ne_nil v
  rcases List.exists_cons_of_ne_nil hne with ⟨b, rest, hraw⟩
  have hb_nz : b.toNat ≠ 0 := natToBeBytesPos_head_ne_zero v hv b rest hraw
  have hval : beBytesToNat (b :: rest) = v := by
    rw [← hraw]; exact beBytesToNat_natToBeBytesPos v
  rw [hraw]
  dsimp only
  split
  · rename_i hmsb
    unfold derDecodeIntBody
    have h0lt : ¬ ((0 : UInt8).toNat ≥ 128) := by decide
    simp only [h0lt, ↓reduceIte, beq_self_eq_true, hmsb]
    rw [hval]
  · rename_i hmsb
    unfold derDecodeIntBody
    have hb_ne0 : (b == 0) = false := by
      cases h : (b == 0) with
      | false => rfl
      | true =>
        have : b = 0 := beq_iff_eq.mp h
        subst this; exact absurd rfl hb_nz
    simp only [hmsb, ↓reduceIte, hb_ne0, Bool.false_eq_true, hval]

theorem derIntBody_derDecodeIntBody (bs : List UInt8) (v : Nat)
    (h : derDecodeIntBody bs = some v) :
    0 < v ∧ derIntBody v = bs := by
  unfold derDecodeIntBody at h
  cases bs with
  | nil => cases h
  | cons b0 rest =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hmsb0
      split at h
      · rename_i hb0_zero
        have hb0 : b0 = 0 := beq_iff_eq.mp hb0_zero
        subst hb0
        cases rest with
        | nil => cases h
        | cons b1 r1 =>
          dsimp only at h
          split at h
          · rename_i hmsb1
            injection h with hv
            subst hv
            have hb1_pos : b1.toNat ≠ 0 := by omega
            have hv_pos : 0 < beBytesToNat (b1 :: r1) := by
              rw [beBytesToNat_cons]
              have hp : 0 < 256 ^ r1.length := Nat.pow_pos (by omega)
              have : 1 * 256 ^ r1.length ≤ b1.toNat * 256 ^ r1.length :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            refine ⟨hv_pos, ?_⟩
            unfold derIntBody
            have hraw := natToBeBytesPos_beBytesToNat (b1 :: r1) b1 r1 rfl hb1_pos
            rw [hraw]
            simp [hmsb1]
          · cases h
      · rename_i hb0_nz
        injection h with hv
        subst hv
        have hb0_ne : b0.toNat ≠ 0 := by
          intro hz
          have : b0 = 0 := by
            have h1 : b0 = UInt8.ofNat b0.toNat := UInt8.ofNat_toNat.symm
            rw [h1, hz]; rfl
          exact hb0_nz (beq_iff_eq.mpr this)
        have hv_pos : 0 < beBytesToNat (b0 :: rest) := by
          rw [beBytesToNat_cons]
          have hp : 0 < 256 ^ rest.length := Nat.pow_pos (by omega)
          have : 1 * 256 ^ rest.length ≤ b0.toNat * 256 ^ rest.length :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        refine ⟨hv_pos, ?_⟩
        unfold derIntBody
        have hraw := natToBeBytesPos_beBytesToNat (b0 :: rest) b0 rest rfl hb0_ne
        rw [hraw]
        simp [hmsb0]

/-- Key P-521 bound: for any `0 < v < N`, the DER integer body has length in `[1, 66]`.
    (Because `N < 2^521 = 2 * 256^65`, a 66-byte value has leading byte `0x01 < 0x80`
    and never requires a 67th sign-padding byte.) -/
theorem derIntBody_bounds (v : Nat) (hv0 : 0 < v) (hvN : v < N) :
    1 ≤ (derIntBody v).length ∧ (derIntBody v).length ≤ 66 := by
  have hN_lt : N < 2 * 256 ^ 65 := by unfold N; omega
  have hv_lt : v < 2 * 256 ^ 65 := by omega
  unfold derIntBody
  have hne := natToBeBytesPos_ne_nil v
  rcases List.exists_cons_of_ne_nil hne with ⟨b, rest, hraw⟩
  have hlen_le66 : (natToBeBytesPos v).length ≤ 66 := by
    apply natToBeBytesPos_len_le 66 v hv0
    have h256 : 2 * 256 ^ 65 < 256 ^ 66 := by omega
    omega
  rw [hraw] at hlen_le66 ⊢
  dsimp only
  split
  · rename_i hmsb
    simp only [List.length_cons] at hlen_le66 ⊢
    have hval : beBytesToNat (b :: rest) = v := by
      rw [← hraw]; exact beBytesToNat_natToBeBytesPos v
    have hrest_lt : rest.length < 65 := by
      if hlt : rest.length < 65 then exact hlt
      else
        have hge65 : rest.length = 65 := by omega
        rw [beBytesToNat_cons, hge65] at hval
        have : 128 * 256 ^ 65 ≤ b.toNat * 256 ^ 65 := Nat.mul_le_mul_right _ hmsb
        omega
    omega
  · simp only [List.length_cons] at hlen_le66 ⊢
    omega

/-- DER INTEGER TLV encoding (`0x02 <len> <body>`). -/
def derEncodeInt (v : Nat) : List UInt8 :=
  let body := derIntBody v
  (0x02 : UInt8) :: UInt8.ofNat body.length :: body

/-- Strict DER INTEGER TLV decoder returning `(value, remainingBytes)`. -/
def derDecodeInt (bs : List UInt8) : Option (Nat × List UInt8) :=
  match bs with
  | tag :: lenB :: rest =>
    if tag != 0x02 then none
    else
      let len := lenB.toNat
      if len == 0 || len ≥ 128 || rest.length < len then none
      else
        match derDecodeIntBody (rest.take len) with
        | none => none
        | some v => some (v, rest.drop len)
  | _ => none

theorem derEncodeInt_bounds (v : Nat) (hv0 : 0 < v) (hvN : v < N) :
    3 ≤ (derEncodeInt v).length ∧ (derEncodeInt v).length ≤ 68 := by
  have ⟨h1, h2⟩ := derIntBody_bounds v hv0 hvN
  unfold derEncodeInt
  simp only [List.length_cons]
  omega

theorem derDecodeInt_derEncodeInt (v : Nat) (hv0 : 0 < v) (hvN : v < N) (tail : List UInt8) :
    derDecodeInt (derEncodeInt v ++ tail) = some (v, tail) := by
  have ⟨h1, h2⟩ := derIntBody_bounds v hv0 hvN
  unfold derEncodeInt derDecodeInt
  simp only [List.cons_append, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hlen_lt : (derIntBody v).length < 256 := by omega
  have hlen_eq : (UInt8.ofNat (derIntBody v).length).toNat = (derIntBody v).length := by
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlen_lt]
  rw [hlen_eq]
  have hcond : ((derIntBody v).length == 0 || decide ((derIntBody v).length ≥ 128) ||
                decide ((derIntBody v ++ tail).length < (derIntBody v).length)) = false := by
    simp only [List.length_append]
    have c1 : ((derIntBody v).length == 0) = false := by
      cases h : ((derIntBody v).length == 0) with
      | false => rfl
      | true => have := beq_iff_eq.mp h; omega
    have c2 : decide ((derIntBody v).length ≥ 128) = false := decide_eq_false (by omega)
    have c3 : decide ((derIntBody v).length + tail.length < (derIntBody v).length) = false :=
      decide_eq_false (by omega)
    simp [c1, c2, c3]
  rw [hcond]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [List.take_left, List.drop_left, derDecodeIntBody_derIntBody v hv0]

theorem derEncodeInt_derDecodeInt (bs : List UInt8) (v : Nat) (rem : List UInt8)
    (h : derDecodeInt bs = some (v, rem)) :
    0 < v ∧ bs = derEncodeInt v ++ rem := by
  unfold derDecodeInt at h
  cases bs with
  | nil => cases h
  | cons tag rest0 =>
    cases rest0 with
    | nil => cases h
    | cons lenB rest =>
      dsimp only at h
      split at h
      · cases h
      · rename_i htag
        have htag_eq : tag = 0x02 := by
          have : (tag == 0x02) = true := by
            cases hh : (tag == 0x02) with
            | true => rfl
            | false => simp [bne, hh] at htag
          exact beq_iff_eq.mp this
        subst htag_eq
        split at h
        · cases h
        · rename_i hcond
          have hlen_le : lenB.toNat ≤ rest.length := by
            if hle : lenB.toNat ≤ rest.length then exact hle
            else
              have : decide (rest.length < lenB.toNat) = true := decide_eq_true (by omega)
              simp [this] at hcond
          rcases hbody : derDecodeIntBody (rest.take lenB.toNat) with _ | v'
          · rw [hbody] at h; cases h
          · rw [hbody] at h
            dsimp only at h
            injection h with hpair
            injection hpair with hv hrem
            subst hv; subst hrem
            have ⟨hv_pos, hbody_eq⟩ := derIntBody_derDecodeIntBody (rest.take lenB.toNat) v' hbody
            refine ⟨hv_pos, ?_⟩
            unfold derEncodeInt
            dsimp only
            have hlen_body : (derIntBody v').length = lenB.toNat := by
              rw [hbody_eq, List.length_take]
              omega
            rw [hlen_body, UInt8.ofNat_toNat, hbody_eq]
            simp only [List.cons_append, List.take_append_drop]

/-! ### Part 3: Full P-521 ASN.1 DER ECDSA signature codec -/

/-- Canonical ASN.1 DER encoding of a P-521 ECDSA signature `(r, s)`.
    Uses short-form SEQUENCE length when `content.length < 128` and
    long-form `0x81 <len>` when `content.length ≥ 128`. -/
def derEncode (r s : Nat) : List UInt8 :=
  let content := derEncodeInt r ++ derEncodeInt s
  if content.length < 128 then
    (0x30 : UInt8) :: UInt8.ofNat content.length :: content
  else
    (0x30 : UInt8) :: (0x81 : UInt8) :: UInt8.ofNat content.length :: content

/-- Strict canonical ASN.1 DER decoder for P-521 ECDSA signatures.
    Rejects non-canonical length encodings, trailing bytes, non-minimal integers,
    and out-of-range scalars outside `(0, N)`. -/
def derDecode (bs : List UInt8) : Option (Nat × Nat) :=
  match bs with
  | tag :: lenB :: rest =>
    if tag != 0x30 then none
    else
      let contentOpt : Option (List UInt8) :=
        if lenB.toNat < 128 then
          if rest.length == lenB.toNat then some rest else none
        else if lenB == 0x81 then
          match rest with
          | lenB2 :: rest2 =>
            if lenB2.toNat ≥ 128 && rest2.length == lenB2.toNat then some rest2 else none
          | [] => none
        else none
      match contentOpt with
      | none => none
      | some content =>
        match derDecodeInt content with
        | none => none
        | some (r, afterR) =>
          match derDecodeInt afterR with
          | none => none
          | some (s, afterS) =>
            if afterS.isEmpty && r < N && s < N then some (r, s) else none
  | _ => none

/-- Theorem: Every valid P-521 signature `(r, s)` with `0 < r, s < N` has canonical DER length
    in `[8, 139]` bytes. -/
theorem derEncode_bounds (r s : Nat) (hr0 : 0 < r) (hrN : r < N) (hs0 : 0 < s) (hsN : s < N) :
    8 ≤ (derEncode r s).length ∧ (derEncode r s).length ≤ 139 := by
  have ⟨hr1, hr2⟩ := derEncodeInt_bounds r hr0 hrN
  have ⟨hs1, hs2⟩ := derEncodeInt_bounds s hs0 hsN
  unfold derEncode
  dsimp only
  split <;> simp only [List.length_cons, List.length_append] at * <;> omega

/-- Theorem (Universal Roundtrip): `derDecode (derEncode r s) = some (r, s)`
    for all valid P-521 signature components `0 < r < N` and `0 < s < N`. -/
theorem derDecode_derEncode (r s : Nat) (hr0 : 0 < r) (hrN : r < N) (hs0 : 0 < s) (hsN : s < N) :
    derDecode (derEncode r s) = some (r, s) := by
  have ⟨hr1, hr2⟩ := derEncodeInt_bounds r hr0 hrN
  have ⟨hs1, hs2⟩ := derEncodeInt_bounds s hs0 hsN
  let content := derEncodeInt r ++ derEncodeInt s
  have hclen_le : content.length ≤ 136 := by
    dsimp only [content]; rw [List.length_append]; omega
  have hclen_lt256 : content.length < 256 := by omega
  have hlen_u8 : (UInt8.ofNat content.length).toNat = content.length := by
    simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hclen_lt256]
  have hparse_r : derDecodeInt content = some (r, derEncodeInt s) :=
    derDecodeInt_derEncodeInt r hr0 hrN (derEncodeInt s)
  have hparse_s : derDecodeInt (derEncodeInt s) = some (s, []) := by
    simpa [List.append_nil] using derDecodeInt_derEncodeInt s hs0 hsN []
  unfold derEncode
  change derDecode (if content.length < 128 then
      (0x30 : UInt8) :: UInt8.ofNat content.length :: content
    else
      (0x30 : UInt8) :: (0x81 : UInt8) :: UInt8.ofNat content.length :: content) = some (r, s)
  split
  · rename_i hshort
    unfold derDecode
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hlen_u8, hshort, beq_self_eq_true]
    rw [hparse_r]
    dsimp only
    rw [hparse_s]
    simp [hrN, hsN]
  · rename_i hlong
    unfold derDecode
    have h81_nlt : ¬ ((0x81 : UInt8).toNat < 128) := by decide
    have hge128 : content.length ≥ 128 := by omega
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, h81_nlt, beq_self_eq_true,
               hlen_u8, decide_eq_true hge128, Bool.and_self]
    rw [hparse_r]
    dsimp only
    rw [hparse_s]
    simp [hrN, hsN]

/-- Helper for decoding the body of a DER SEQUENCE once content bytes are isolated. -/
private theorem derDecode_body_unique (content : List UInt8) (r s : Nat)
    (h : (match derDecodeInt content with
          | none => none
          | some (r', afterR) =>
            match derDecodeInt afterR with
            | none => none
            | some (s', afterS) =>
              if afterS.isEmpty && r' < N && s' < N then some (r', s') else none) = some (r, s)) :
    0 < r ∧ r < N ∧ 0 < s ∧ s < N ∧ content = derEncodeInt r ++ derEncodeInt s := by
  rcases hpr : derDecodeInt content with _ | ⟨r', afterR⟩
  · rw [hpr] at h; cases h
  · rw [hpr] at h
    dsimp only at h
    rcases hps : derDecodeInt afterR with _ | ⟨s', afterS⟩
    · rw [hps] at h; cases h
    · rw [hps] at h
      dsimp only at h
      split at h
      · rename_i hok
        injection h with hpair
        injection hpair with hr hs
        subst hr; subst hs
        have hEmpty : afterS.isEmpty = true := by
          cases h1 : afterS.isEmpty <;> simp [h1] at hok ⊢
        have hrN : r' < N := by
          cases h1 : decide (r' < N)
          · simp [h1] at hok
          · exact of_decide_eq_true h1
        have hsN : s' < N := by
          cases h1 : decide (s' < N)
          · simp [h1] at hok
          · exact of_decide_eq_true h1
        have haS : afterS = [] := by
          cases afterS with
          | nil => rfl
          | cons _ _ => simp at hEmpty
        subst haS
        have ⟨hr0, hrest_eq⟩ := derEncodeInt_derDecodeInt content r' afterR hpr
        have ⟨hs0, haR_eq⟩ := derEncodeInt_derDecodeInt afterR s' [] hps
        rw [List.append_nil] at haR_eq
        subst haR_eq
        exact ⟨hr0, hrN, hs0, hsN, hrest_eq⟩
      · cases h

/-- Theorem (Universal Canonicity / Non-Malleability):
    If `derDecode bs = some (r, s)`, then `derEncode r s = bs`.
    Every valid `(r, s)` has a unique accepted DER byte representation. -/
theorem derEncode_derDecode (bs : List UInt8) (r s : Nat)
    (h : derDecode bs = some (r, s)) :
    0 < r ∧ r < N ∧ 0 < s ∧ s < N ∧ derEncode r s = bs := by
  unfold derDecode at h
  cases bs with
  | nil => cases h
  | cons tag rest0 =>
    cases rest0 with
    | nil => cases h
    | cons lenB rest =>
      dsimp only at h
      split at h
      · cases h
      · rename_i htag
        have htag_eq : tag = 0x30 := by
          have : (tag == 0x30) = true := by
            cases hh : (tag == 0x30) with
            | true => rfl
            | false => simp [bne, hh] at htag
          exact beq_iff_eq.mp this
        subst htag_eq
        by_cases hshort : lenB.toNat < 128
        · simp only [hshort, ↓reduceIte] at h
          by_cases hlen : rest.length = lenB.toNat
          · have hbeq : (rest.length == lenB.toNat) = true := beq_iff_eq.mpr hlen
            simp only [hbeq, ↓reduceIte] at h
            have ⟨hr0, hrN, hs0, hsN, hrest_eq⟩ := derDecode_body_unique rest r s h
            refine ⟨hr0, hrN, hs0, hsN, ?_⟩
            unfold derEncode
            dsimp only
            have hclen : (derEncodeInt r ++ derEncodeInt s).length = lenB.toNat := by
              rw [← hrest_eq]; exact hlen
            rw [hclen]
            simp only [hshort, ↓reduceIte, UInt8.ofNat_toNat]
            rw [← hrest_eq]
          · have hbeq : (rest.length == lenB.toNat) = false := beq_false_of_ne hlen
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h
            cases h
        · simp only [hshort, ↓reduceIte] at h
          by_cases h81 : lenB = 0x81
          · subst h81
            simp only [beq_self_eq_true, ↓reduceIte] at h
            cases rest with
            | nil => cases h
            | cons lenB2 rest2 =>
              dsimp only at h
              by_cases hok2 : lenB2.toNat ≥ 128 ∧ rest2.length = lenB2.toNat
              · have hcond2 : (decide (lenB2.toNat ≥ 128) && (rest2.length == lenB2.toNat)) = true := by
                  simp [hok2.1, hok2.2]
                simp only [hcond2, ↓reduceIte] at h
                have ⟨hr0, hrN, hs0, hsN, hrest2_eq⟩ := derDecode_body_unique rest2 r s h
                refine ⟨hr0, hrN, hs0, hsN, ?_⟩
                unfold derEncode
                dsimp only
                have hclen : (derEncodeInt r ++ derEncodeInt s).length = lenB2.toNat := by
                  rw [← hrest2_eq]; exact hok2.2
                have hnshort : ¬ (lenB2.toNat < 128) := by omega
                rw [hclen]
                simp only [hnshort, ↓reduceIte, UInt8.ofNat_toNat]
                rw [← hrest2_eq]
              · have hcond2 : (decide (lenB2.toNat ≥ 128) && (rest2.length == lenB2.toNat)) = false := by
                  by_cases h1 : lenB2.toNat ≥ 128
                  · have h2 : rest2.length ≠ lenB2.toNat := fun he => hok2 ⟨h1, he⟩
                    simp [h1, beq_false_of_ne h2]
                  · simp [h1]
                simp only [hcond2, Bool.false_eq_true, ↓reduceIte] at h
                cases h
          · have hne81 : (lenB == 0x81) = false := beq_false_of_ne h81
            simp only [hne81, Bool.false_eq_true, ↓reduceIte] at h
            cases h

end Secp521r1.DER
