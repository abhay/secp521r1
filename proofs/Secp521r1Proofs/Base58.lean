/-
  Formal specification and verification of Bitcoin Base58 / Base58Check encoding and
  NIST P-521 BIP-32 extended key (`xprv5` / `xpub5`) serialization:
    - 58-character Bitcoin Base58 alphabet bijection (`b58ValToChar`, `b58CharToVal`)
    - Leading-zero-preserving Base58 codec (`base58Encode`, `base58Decode`)
    - Universal Base58 roundtrip & canonicity (`base58Decode_encode`, `base58Encode_decode`)
    - Double-SHA-256 Base58Check codec (`base58CheckEncode`, `base58CheckDecode`)
    - Universal Base58Check roundtrip & canonicity
      (`base58CheckDecode_encode`, `base58CheckEncode_decode`)
    - 144-byte P-521 BIP-32 `xprv` / `xpub` binary + Base58Check serialization
    - Universal `xprv` roundtrip (`xprvDecode_encode`)
    - Universal mainnet 202-character `"xprv5"` / `"xpub5"` prefix & length theorems
      (`xprv_mainnet_prefix_and_len`, `xpub_mainnet_prefix_and_len`)
-/

import Secp521r1Proofs.SHA256
import Secp521r1Proofs.BIP32
import Secp521r1Proofs.DER
import Secp521r1Proofs.Group

set_option exponentiation.threshold 1024

namespace Secp521r1.Base58

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.DER
open Secp521r1.Hash
open Secp521r1.SHA256
open Secp521r1.BIP32

/-! ### Part 1: Bitcoin Base58 Alphabet Bijection -/

/-- Bitcoin Base58 alphabet (`"123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"`). -/
def b58ValToChar : Nat → Char
  | 0  => '1' | 1  => '2' | 2  => '3' | 3  => '4' | 4  => '5' | 5  => '6' | 6  => '7' | 7  => '8' | 8  => '9'
  | 9  => 'A' | 10 => 'B' | 11 => 'C' | 12 => 'D' | 13 => 'E' | 14 => 'F' | 15 => 'G' | 16 => 'H'
  | 17 => 'J' | 18 => 'K' | 19 => 'L' | 20 => 'M' | 21 => 'N'
  | 22 => 'P' | 23 => 'Q' | 24 => 'R' | 25 => 'S' | 26 => 'T' | 27 => 'U' | 28 => 'V' | 29 => 'W' | 30 => 'X' | 31 => 'Y' | 32 => 'Z'
  | 33 => 'a' | 34 => 'b' | 35 => 'c' | 36 => 'd' | 37 => 'e' | 38 => 'f' | 39 => 'g' | 40 => 'h' | 41 => 'i' | 42 => 'j' | 43 => 'k'
  | 44 => 'm' | 45 => 'n' | 46 => 'o' | 47 => 'p' | 48 => 'q' | 49 => 'r' | 50 => 's' | 51 => 't' | 52 => 'u' | 53 => 'v' | 54 => 'w' | 55 => 'x' | 56 => 'y' | 57 => 'z'
  | _  => '1'

/-- Inverse lookup for the Bitcoin Base58 alphabet. -/
def b58CharToVal : Char → Option Nat
  | '1' => some 0  | '2' => some 1  | '3' => some 2  | '4' => some 3  | '5' => some 4  | '6' => some 5  | '7' => some 6  | '8' => some 7  | '9' => some 8
  | 'A' => some 9  | 'B' => some 10 | 'C' => some 11 | 'D' => some 12 | 'E' => some 13 | 'F' => some 14 | 'G' => some 15 | 'H' => some 16
  | 'J' => some 17 | 'K' => some 18 | 'L' => some 19 | 'M' => some 20 | 'N' => some 21
  | 'P' => some 22 | 'Q' => some 23 | 'R' => some 24 | 'S' => some 25 | 'T' => some 26 | 'U' => some 27 | 'V' => some 28 | 'W' => some 29 | 'X' => some 30 | 'Y' => some 31 | 'Z' => some 32
  | 'a' => some 33 | 'b' => some 34 | 'c' => some 35 | 'd' => some 36 | 'e' => some 37 | 'f' => some 38 | 'g' => some 39 | 'h' => some 40 | 'i' => some 41 | 'j' => some 42 | 'k' => some 43
  | 'm' => some 44 | 'n' => some 45 | 'o' => some 46 | 'p' => some 47 | 'q' => some 48 | 'r' => some 49 | 's' => some 50 | 't' => some 51 | 'u' => some 52 | 'v' => some 53 | 'w' => some 54 | 'x' => some 55 | 'y' => some 56 | 'z' => some 57
  | _   => none

private theorem b58CharToVal_valToChar (v : Nat) (hv : v < 58) :
    b58CharToVal (b58ValToChar v) = some v := by
  have h : ∀ k : Fin 58, b58CharToVal (b58ValToChar k.val) = some k.val := by decide
  exact h ⟨v, hv⟩

private theorem b58ValToChar_ne_one (v : Nat) (hpos : 0 < v) (hv : v < 58) :
    b58ValToChar v ≠ '1' := by
  have h : ∀ k : Fin 58, 0 < k.val → b58ValToChar k.val ≠ '1' := by decide
  exact h ⟨v, hv⟩ hpos

private theorem b58ValToChar_charToVal (c : Char) (v : Nat) (h : b58CharToVal c = some v) :
    v < 58 ∧ b58ValToChar v = c := by
  unfold b58CharToVal at h
  split at h <;> cases h <;> exact ⟨by decide, rfl⟩

/-! ### Part 2: Minimal Base-58 Integer Codec & Leading-Zero Preservation -/

def countLeadingZeros : List UInt8 → Nat
  | [] => 0
  | b :: rest => if b == 0 then 1 + countLeadingZeros rest else 0

def countLeadingOnes : List Char → Nat
  | [] => 0
  | c :: rest => if c == '1' then 1 + countLeadingOnes rest else 0

/-- Minimal big-endian base-58 digits for a positive integer `v > 0`. -/
def natToBase58Pos (v : Nat) : List Nat :=
  if v < 58 then [v]
  else natToBase58Pos (v / 58) ++ [v % 58]
termination_by v

def natToBase58Digits (v : Nat) : List Nat :=
  if v == 0 then [] else natToBase58Pos v

def base58DigitsToNat (ds : List Nat) : Nat :=
  ds.foldl (fun acc d => acc * 58 + d) 0

/-- Base58 encode a byte list, preserving each leading `0x00` byte as `'1'`. -/
def base58Encode (bs : List UInt8) : String :=
  let z := countLeadingZeros bs
  let digits := natToBase58Digits (beBytesToNat bs)
  String.ofList (List.replicate z '1' ++ digits.map b58ValToChar)

/-- Base58 decode a string into bytes, rejecting empty input and non-Base58 characters. -/
def base58Decode (s : String) : Option (List UInt8) :=
  let cs := s.toList
  if cs.isEmpty then none
  else
    let z := countLeadingOnes cs
    let rest := cs.drop z
    match rest.mapM b58CharToVal with
    | none => none
    | some ds =>
      let v := base58DigitsToNat ds
      let payload := if v == 0 then [] else natToBeBytesPos v
      some (List.replicate z (0 : UInt8) ++ payload)

/-! #### Algebraic lemmas for base-58 digit codec -/

private theorem foldl_b58_step (ds : List Nat) (init : Nat) :
    ds.foldl (fun acc d => acc * 58 + d) init =
    init * 58 ^ ds.length + base58DigitsToNat ds := by
  induction ds generalizing init with
  | nil => simp [base58DigitsToNat]
  | cons d rest ih =>
    unfold base58DigitsToNat
    simp only [List.foldl_cons, List.length_cons, Nat.zero_mul, Nat.zero_add]
    rw [ih (init * 58 + d), ih d]
    rw [Nat.pow_succ, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 58 (58 ^ rest.length)]
    omega

private theorem base58DigitsToNat_append (a b : List Nat) :
    base58DigitsToNat (a ++ b) = base58DigitsToNat a * 58 ^ b.length + base58DigitsToNat b := by
  unfold base58DigitsToNat
  rw [List.foldl_append]
  exact foldl_b58_step b _

private theorem base58DigitsToNat_singleton (d : Nat) : base58DigitsToNat [d] = d := by
  simp [base58DigitsToNat]

private theorem base58DigitsToNat_cons (d : Nat) (rest : List Nat) :
    base58DigitsToNat (d :: rest) = d * 58 ^ rest.length + base58DigitsToNat rest := by
  have h := base58DigitsToNat_append [d] rest
  simpa [base58DigitsToNat_singleton] using h

private theorem natToBase58Pos_ne_nil (v : Nat) : natToBase58Pos v ≠ [] := by
  unfold natToBase58Pos
  split
  · simp
  · intro h
    have := List.append_eq_nil_iff.mp h
    simp at this

private theorem natToBase58Pos_lt58 (v : Nat) : ∀ d ∈ natToBase58Pos v, d < 58 := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro d hd
    unfold natToBase58Pos at hd
    split at hd
    · rename_i hlt
      simp only [List.mem_singleton] at hd; subst hd; exact hlt
    · rename_i hge
      rcases List.mem_append.mp hd with h1 | h2
      · exact ih (v / 58) (by omega) d h1
      · simp only [List.mem_singleton] at h2; subst h2; exact Nat.mod_lt v (by omega)

private theorem natToBase58Pos_head_pos (v : Nat) (hv : 0 < v) :
    ∀ d rest, natToBase58Pos v = d :: rest → 0 < d := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro d rest heq
    unfold natToBase58Pos at heq
    split at heq
    · injection heq with hd _
      subst hd; exact hv
    · rename_i hge
      have hne := natToBase58Pos_ne_nil (v / 58)
      rcases List.exists_cons_of_ne_nil hne with ⟨d0, r0, hr0⟩
      rw [hr0, List.cons_append] at heq
      injection heq with hd _
      subst hd
      exact ih (v / 58) (by omega) (by omega) d0 r0 hr0

private theorem base58DigitsToNat_natToBase58Pos (v : Nat) :
    base58DigitsToNat (natToBase58Pos v) = v := by
  induction v using Nat.strongRecOn with
  | ind v ih =>
    unfold natToBase58Pos
    split
    · simp [base58DigitsToNat]
    · rename_i hge
      rw [base58DigitsToNat_append, base58DigitsToNat_singleton]
      simp only [List.length_singleton, Nat.pow_one]
      rw [ih (v / 58) (by omega)]
      omega

private theorem list_snoc_exists {α : Type} :
    ∀ (xs : List α), xs ≠ [] → ∃ init last, xs = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl⟩
  | x :: y :: rest, _ => by
    have ⟨init, last, heq⟩ := list_snoc_exists (y :: rest) (by simp)
    exact ⟨x :: init, last, by simp [heq]⟩

private theorem natToBase58Pos_base58DigitsToNat (ds : List Nat) :
    ∀ d rest, ds = d :: rest → 0 < d → (∀ x ∈ ds, x < 58) →
      natToBase58Pos (base58DigitsToNat ds) = ds := by
  suffices h : ∀ n (ds : List Nat), ds.length = n →
      ∀ d rest, ds = d :: rest → 0 < d → (∀ x ∈ ds, x < 58) →
        natToBase58Pos (base58DigitsToNat ds) = ds from
    h ds.length ds rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ds hlen d rest heq hd hall
    have hne : ds ≠ [] := by rw [heq]; simp
    rcases list_snoc_exists ds hne with ⟨xs, x, hsnoc⟩
    cases xs with
    | nil =>
      rw [hsnoc] at heq hall ⊢
      simp only [List.nil_append] at heq hall ⊢
      injection heq with hdx hnil
      subst hdx; subst hnil
      simp only [base58DigitsToNat_singleton]
      unfold natToBase58Pos
      have hxlt : x < 58 := hall x (List.mem_cons_self ..)
      simp [hxlt]
    | cons y ys =>
      rw [hsnoc] at heq hlen hall ⊢
      simp only [List.cons_append] at heq
      injection heq with hdy hrest
      subst hdy
      have hval : base58DigitsToNat ((y :: ys) ++ [x]) = base58DigitsToNat (y :: ys) * 58 + x := by
        rw [base58DigitsToNat_append, base58DigitsToNat_singleton]; simp
      have hy_pos : 0 < base58DigitsToNat (y :: ys) := by
        rw [base58DigitsToNat_cons]
        have hp : 0 < 58 ^ ys.length := Nat.pow_pos (by omega)
        have : 1 * 58 ^ ys.length ≤ y * 58 ^ ys.length := Nat.mul_le_mul_right _ (by omega)
        omega
      have hxlt : x < 58 := hall x (List.mem_append_right _ (List.mem_singleton_self x))
      have hge58 : ¬ (base58DigitsToNat ((y :: ys) ++ [x]) < 58) := by omega
      unfold natToBase58Pos
      simp only [hge58, ↓reduceIte]
      have hdiv : base58DigitsToNat ((y :: ys) ++ [x]) / 58 = base58DigitsToNat (y :: ys) := by omega
      have hmod : base58DigitsToNat ((y :: ys) ++ [x]) % 58 = x := by omega
      have hylen : (y :: ys).length < n := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hyall : ∀ z ∈ y :: ys, z < 58 := fun z hz => hall z (List.mem_append_left _ hz)
      rw [hdiv, hmod, ih (y :: ys).length hylen (y :: ys) rfl y ys rfl hd hyall]

/-! #### Leading zero / `'1'` decomposition lemmas -/

private theorem split_leading_zeros : ∀ bs : List UInt8,
    ∃ tail : List UInt8,
      bs = List.replicate (countLeadingZeros bs) (0 : UInt8) ++ tail ∧
      (tail = [] ∨ ∃ b r, tail = b :: r ∧ b.toNat ≠ 0)
  | [] => ⟨[], rfl, Or.inl rfl⟩
  | b :: rest => by
    unfold countLeadingZeros
    by_cases hb : b = 0
    · subst hb
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases split_leading_zeros rest with ⟨tail, hrest, htail⟩
      refine ⟨tail, ?_, htail⟩
      rw [Nat.add_comm, List.replicate_succ, List.cons_append]
      congr 1
    · have hbf : (b == 0) = false := beq_false_of_ne hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.replicate_zero, List.nil_append]
      refine ⟨b :: rest, rfl, Or.inr ⟨b, rest, rfl, fun hz => hb ?_⟩⟩
      apply UInt8.eq_of_toBitVec_eq
      apply BitVec.eq_of_toNat_eq
      exact hz

private theorem split_leading_ones : ∀ cs : List Char,
    ∃ tail : List Char,
      cs = List.replicate (countLeadingOnes cs) '1' ++ tail ∧
      (tail = [] ∨ ∃ c r, tail = c :: r ∧ c ≠ '1')
  | [] => ⟨[], rfl, Or.inl rfl⟩
  | c :: rest => by
    unfold countLeadingOnes
    by_cases hc : c = '1'
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases split_leading_ones rest with ⟨tail, hrest, htail⟩
      refine ⟨tail, ?_, htail⟩
      rw [Nat.add_comm, List.replicate_succ, List.cons_append]
      congr 1
    · have hcf : (c == '1') = false := beq_false_of_ne hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.replicate_zero, List.nil_append]
      exact ⟨c :: rest, rfl, Or.inr ⟨c, rest, rfl, hc⟩⟩

private theorem countLeadingZeros_replicate_append (z : Nat) (tail : List UInt8)
    (htail : tail = [] ∨ ∃ b r, tail = b :: r ∧ b.toNat ≠ 0) :
    countLeadingZeros (List.replicate z (0 : UInt8) ++ tail) = z := by
  induction z with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rcases htail with rfl | ⟨b, r, rfl, hne⟩
    · rfl
    · unfold countLeadingZeros
      have hbf : (b == 0) = false := by
        cases h : (b == 0) with
        | false => rfl
        | true =>
          have hb0 : b = 0 := beq_iff_eq.mp h
          subst hb0; exact absurd rfl hne
      simp [hbf]
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append]
    unfold countLeadingZeros
    simp only [beq_self_eq_true, ↓reduceIte, ih]
    omega

private theorem countLeadingOnes_replicate_append (z : Nat) (tail : List Char)
    (htail : tail = [] ∨ ∃ c r, tail = c :: r ∧ c ≠ '1') :
    countLeadingOnes (List.replicate z '1' ++ tail) = z := by
  induction z with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    rcases htail with rfl | ⟨c, r, rfl, hne⟩
    · rfl
    · unfold countLeadingOnes
      simp [beq_false_of_ne hne]
  | succ z ih =>
    rw [List.replicate_succ, List.cons_append]
    unfold countLeadingOnes
    simp only [beq_self_eq_true, ↓reduceIte, ih]
    omega

private theorem beBytesToNat_replicate_zero (z : Nat) :
    beBytesToNat (List.replicate z (0 : UInt8)) = 0 := by
  induction z with
  | zero => rfl
  | succ z ih =>
    rw [List.replicate_succ, beBytesToNat_cons, ih]
    simp

private theorem beBytesToNat_replicate_zero_append (z : Nat) (tail : List UInt8) :
    beBytesToNat (List.replicate z (0 : UInt8) ++ tail) = beBytesToNat tail := by
  rw [beBytesToNat_append, beBytesToNat_replicate_zero, Nat.zero_mul, Nat.zero_add]

private theorem mapM_b58CharToVal_map (ds : List Nat) (h : ∀ d ∈ ds, d < 58) :
    (ds.map b58ValToChar).mapM b58CharToVal = some ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    have hd := b58CharToVal_valToChar d (h d (List.mem_cons_self ..))
    have hrest := ih (fun x hx => h x (List.mem_cons_of_mem d hx))
    simp only [List.map_cons, List.mapM_cons, hd, hrest]
    rfl

private theorem map_b58ValToChar_of_mapM (cs : List Char) (ds : List Nat)
    (h : cs.mapM b58CharToVal = some ds) :
    (∀ d ∈ ds, d < 58) ∧ ds.map b58ValToChar = cs := by
  induction cs generalizing ds with
  | nil =>
    simp only [List.mapM_nil] at h
    injection h with hds; subst hds; simp
  | cons c rest ih =>
    simp only [List.mapM_cons] at h
    cases hc : b58CharToVal c with
    | none => rw [hc] at h; cases h
    | some d =>
      rw [hc] at h
      cases hr : rest.mapM b58CharToVal with
      | none => rw [hr] at h; cases h
      | some ds' =>
        rw [hr] at h
        change some (d :: ds') = some ds at h
        injection h with hds; subst hds
        have ⟨hdlt, hdc⟩ := b58ValToChar_charToVal c d hc
        have ⟨hrest_lt, hrest_eq⟩ := ih ds' hr
        refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hdlt
          · exact hrest_lt x hx'
        · simp [hdc, hrest_eq]

/-- Theorem 1: Universal Base58 encode/decode roundtrip for all non-empty byte lists. -/
theorem base58Decode_encode (bs : List UInt8) (hne : bs ≠ []) :
    base58Decode (base58Encode bs) = some bs := by
  rcases split_leading_zeros bs with ⟨tail, hbs, htail⟩
  generalize hz : countLeadingZeros bs = z at hbs ⊢
  have hv : beBytesToNat bs = beBytesToNat tail := by
    rw [hbs, beBytesToNat_replicate_zero_append]
  rcases htail with rfl | ⟨b, r, rfl, hbne⟩
  · have hzpos : 0 < z := by
      cases z with
      | zero =>
        simp only [List.replicate_zero, List.nil_append] at hbs
        exact absurd hbs hne
      | succ _ => omega
    have hv0 : beBytesToNat bs = 0 := by rw [hv]; rfl
    unfold base58Encode
    dsimp only
    rw [hz, hv0]
    simp only [natToBase58Digits, beq_self_eq_true, ↓reduceIte, List.map_nil, List.append_nil]
    unfold base58Decode
    dsimp only
    rw [String.toList_ofList]
    have hnot_empty : (List.replicate z '1').isEmpty = false := by
      cases z with
      | zero => omega
      | succ _ => simp
    have hcnt : countLeadingOnes (List.replicate z '1') = z := by
      simpa using countLeadingOnes_replicate_append z [] (Or.inl rfl)
    have hdrop : (List.replicate z '1').drop z = [] := by simp
    rw [hnot_empty, hcnt, hdrop]
    simp only [Bool.false_eq_true, ↓reduceIte, List.mapM_nil, base58DigitsToNat]
    congr 1
    simpa using hbs.symm
  · have hvpos : 0 < beBytesToNat (b :: r) := by
      rw [beBytesToNat_cons]
      have hp : 0 < 256 ^ r.length := Nat.pow_pos (by omega)
      have : 1 * 256 ^ r.length ≤ b.toNat * 256 ^ r.length := Nat.mul_le_mul_right _ (by omega)
      omega
    have hvne : (beBytesToNat bs == 0) = false := by
      rw [hv]
      cases h : (beBytesToNat (b :: r) == 0) with
      | false => rfl
      | true => have := beq_iff_eq.mp h; omega
    let ds := natToBase58Pos (beBytesToNat (b :: r))
    have hds_ne : ds ≠ [] := natToBase58Pos_ne_nil _
    rcases List.exists_cons_of_ne_nil hds_ne with ⟨d0, ds', hds_eq⟩
    have hd0_pos : 0 < d0 := natToBase58Pos_head_pos _ hvpos d0 ds' hds_eq
    have hds_lt : ∀ d ∈ ds, d < 58 := natToBase58Pos_lt58 _
    have hd0_lt : d0 < 58 := hds_lt d0 (by rw [hds_eq]; exact List.mem_cons_self ..)
    have hc0_ne : b58ValToChar d0 ≠ '1' := b58ValToChar_ne_one d0 hd0_pos hd0_lt
    have hchars_ne1 : ∃ c cr, ds.map b58ValToChar = c :: cr ∧ c ≠ '1' :=
      ⟨b58ValToChar d0, ds'.map b58ValToChar, by rw [hds_eq]; rfl, hc0_ne⟩
    have hnot_empty : (List.replicate z '1' ++ ds.map b58ValToChar).isEmpty = false := by
      cases z with
      | zero => rw [hds_eq]; simp
      | succ _ => simp
    have hcnt : countLeadingOnes (List.replicate z '1' ++ ds.map b58ValToChar) = z :=
      countLeadingOnes_replicate_append z (ds.map b58ValToChar) (Or.inr hchars_ne1)
    have hdrop : (List.replicate z '1' ++ ds.map b58ValToChar).drop z = ds.map b58ValToChar := by
      simp
    have hmapM : (ds.map b58ValToChar).mapM b58CharToVal = some ds :=
      mapM_b58CharToVal_map ds hds_lt
    have hd2n : base58DigitsToNat ds = beBytesToNat (b :: r) :=
      base58DigitsToNat_natToBase58Pos _
    have hbe_ne : (base58DigitsToNat ds == 0) = false := by
      rw [hd2n]
      cases h : (beBytesToNat (b :: r) == 0) with
      | false => rfl
      | true => have := beq_iff_eq.mp h; omega
    have hnat2be : natToBeBytesPos (base58DigitsToNat ds) = b :: r := by
      rw [hd2n]
      exact natToBeBytesPos_beBytesToNat (b :: r) b r rfl hbne
    unfold base58Encode
    dsimp only
    rw [hz]
    unfold natToBase58Digits
    rw [hvne]
    simp only [Bool.false_eq_true, ↓reduceIte, hv]
    unfold base58Decode
    dsimp only
    rw [String.toList_ofList]
    change (if (List.replicate z '1' ++ ds.map b58ValToChar).isEmpty then none
            else
              match ((List.replicate z '1' ++ ds.map b58ValToChar).drop
                      (countLeadingOnes (List.replicate z '1' ++ ds.map b58ValToChar))).mapM b58CharToVal with
              | none => none
              | some d =>
                some (List.replicate (countLeadingOnes (List.replicate z '1' ++ ds.map b58ValToChar)) 0 ++
                      if base58DigitsToNat d == 0 then [] else natToBeBytesPos (base58DigitsToNat d))) = some bs
    rw [hnot_empty, hcnt, hdrop, hmapM]
    simp only [Bool.false_eq_true, ↓reduceIte, hbe_ne, hnat2be]
    congr 1
    exact hbs.symm

/-- Theorem 2: Universal Base58 canonicity (`base58Decode s = some bs → base58Encode bs = s`). -/
theorem base58Encode_decode (s : String) (bs : List UInt8)
    (h : base58Decode s = some bs) :
    base58Encode bs = s := by
  unfold base58Decode at h
  dsimp only at h
  split at h
  · cases h
  · rcases split_leading_ones s.toList with ⟨tail, hcs, htail⟩
    generalize hz : countLeadingOnes s.toList = z at hcs h
    have hdrop : s.toList.drop z = tail := by
      rw [hcs]; simp
    rw [hdrop] at h
    rcases hmapM : tail.mapM b58CharToVal with _ | ds
    · rw [hmapM] at h; cases h
    · rw [hmapM] at h
      dsimp only at h
      injection h with hbs
      subst hbs
      have ⟨hds_lt, hds_map⟩ := map_b58ValToChar_of_mapM tail ds hmapM
      rcases htail with rfl | ⟨c, cr, rfl, hc_ne1⟩
      · simp only [List.mapM_nil] at hmapM
        injection hmapM with hds_nil
        subst hds_nil
        simp only [base58DigitsToNat, List.foldl_nil, beq_self_eq_true, ↓reduceIte, List.append_nil]
        unfold base58Encode
        dsimp only
        have hcz : countLeadingZeros (List.replicate z (0 : UInt8)) = z := by
          simpa using countLeadingZeros_replicate_append z [] (Or.inl rfl)
        have hbv : beBytesToNat (List.replicate z (0 : UInt8)) = 0 := beBytesToNat_replicate_zero z
        rw [hcz, hbv]
        simp only [natToBase58Digits, beq_self_eq_true, ↓reduceIte, List.map_nil, List.append_nil]
        apply String.ext
        rw [String.toList_ofList, hcs, List.append_nil]
      · cases ds with
        | nil => simp at hds_map
        | cons d0 ds' =>
          have hd0_pos : 0 < d0 := by
            by_cases hz0 : d0 = 0
            · subst hz0
              simp only [List.map_cons, b58ValToChar] at hds_map
              injection hds_map with h1 _
              exact absurd h1.symm hc_ne1
            · omega
          have hvpos : 0 < base58DigitsToNat (d0 :: ds') := by
            rw [base58DigitsToNat_cons]
            have hp : 0 < 58 ^ ds'.length := Nat.pow_pos (by omega)
            have : 1 * 58 ^ ds'.length ≤ d0 * 58 ^ ds'.length := Nat.mul_le_mul_right _ (by omega)
            omega
          have hvne : (base58DigitsToNat (d0 :: ds') == 0) = false := by
            cases h0 : (base58DigitsToNat (d0 :: ds') == 0) with
            | false => rfl
            | true => have := beq_iff_eq.mp h0; omega
          simp only [hvne, Bool.false_eq_true, ↓reduceIte]
          let payload := natToBeBytesPos (base58DigitsToNat (d0 :: ds'))
          have hpay_ne : payload ≠ [] := natToBeBytesPos_ne_nil _
          rcases List.exists_cons_of_ne_nil hpay_ne with ⟨b0, br, hpay_eq⟩
          have hb0_nz : b0.toNat ≠ 0 := natToBeBytesPos_head_pos_aux hvpos hpay_eq
          have hcz : countLeadingZeros (List.replicate z (0 : UInt8) ++ payload) = z :=
            countLeadingZeros_replicate_append z payload (Or.inr ⟨b0, br, hpay_eq, hb0_nz⟩)
          have hbe : beBytesToNat (List.replicate z (0 : UInt8) ++ payload) = base58DigitsToNat (d0 :: ds') := by
            rw [beBytesToNat_replicate_zero_append]
            exact beBytesToNat_natToBeBytesPos _
          have hdig : natToBase58Pos (base58DigitsToNat (d0 :: ds')) = d0 :: ds' :=
            natToBase58Pos_base58DigitsToNat (d0 :: ds') d0 ds' rfl hd0_pos hds_lt
          unfold base58Encode
          dsimp only
          rw [hcz, hbe]
          unfold natToBase58Digits
          rw [hvne]
          simp only [Bool.false_eq_true, ↓reduceIte, hdig, hds_map]
          apply String.ext
          rw [String.toList_ofList, hcs]
where
  natToBeBytesPos_head_pos_aux {v : Nat} {b0 : UInt8} {br : List UInt8}
      (hv : 0 < v) (heq : natToBeBytesPos v = b0 :: br) : b0.toNat ≠ 0 :=
    natToBeBytesPos_head_ne_zero v hv b0 br heq

/-! ### Part 3: Double-SHA-256 Base58Check Codec -/

/-- Double SHA-256 checksum primitive (`SHA256(SHA256(bs))`). -/
def doubleSha256 (bs : List UInt8) : List UInt8 :=
  sha256 (sha256 bs)

theorem doubleSha256_length (bs : List UInt8) : (doubleSha256 bs).length = 32 :=
  sha256_length _

/-- Encode `payload` with a 4-byte `doubleSha256` checksum using Base58. -/
def base58CheckEncode (payload : List UInt8) : String :=
  base58Encode (payload ++ (doubleSha256 payload).take 4)

/-- Decode and verify a Base58Check string, returning the unchecksummed payload. -/
def base58CheckDecode (s : String) : Option (List UInt8) :=
  match base58Decode s with
  | none => none
  | some raw =>
    if raw.length < 4 then none
    else
      let payload := raw.take (raw.length - 4)
      let chk := raw.drop (raw.length - 4)
      if chk == (doubleSha256 payload).take 4 then some payload
      else none

/-- Theorem 3: Universal Base58Check encode/decode roundtrip (holds for ALL payloads including `[]`). -/
theorem base58CheckDecode_encode (payload : List UInt8) :
    base58CheckDecode (base58CheckEncode payload) = some payload := by
  let chk := (doubleSha256 payload).take 4
  have hchk_len : chk.length = 4 := by
    rw [List.length_take, doubleSha256_length]; decide
  have hraw_len : (payload ++ chk).length = payload.length + 4 := by
    rw [List.length_append, hchk_len]
  have hraw_ne : payload ++ chk ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [hraw_len] at this
    simp at this
  have hdec := base58Decode_encode (payload ++ chk) hraw_ne
  unfold base58CheckDecode base58CheckEncode
  rw [hdec]
  have hnot_lt : ¬ ((payload ++ chk).length < 4) := by omega
  have hsub : (payload ++ chk).length - 4 = payload.length := by omega
  have htake : (payload ++ chk).take ((payload ++ chk).length - 4) = payload := by
    rw [hsub, List.take_left]
  have hdrop : (payload ++ chk).drop ((payload ++ chk).length - 4) = chk := by
    rw [hsub, List.drop_left]
  simp only [hnot_lt, ↓reduceIte, htake, hdrop]
  dsimp only [chk]
  simp only [beq_self_eq_true, ↓reduceIte]

/-- Theorem 4: Universal Base58Check canonicity. -/
theorem base58CheckEncode_decode (s : String) (payload : List UInt8)
    (h : base58CheckDecode s = some payload) :
    base58CheckEncode payload = s := by
  unfold base58CheckDecode at h
  rcases hdec : base58Decode s with _ | raw
  · rw [hdec] at h; cases h
  · rw [hdec] at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · rename_i hge hchk
        injection h with hpay
        subst hpay
        have hchk_eq : raw.drop (raw.length - 4) = (doubleSha256 (raw.take (raw.length - 4))).take 4 :=
          beq_iff_eq.mp hchk
        unfold base58CheckEncode
        rw [← hchk_eq, List.take_append_drop]
        exact base58Encode_decode s raw hdec
      · cases h

/-! ### Part 4: P-521 BIP-32 Extended Key Serialization (`xprv5` / `xpub5`) -/

/-- P-521 BIP-32 version prefixes producing 202-character `xprv5`/`xpub5` (mainnet)
    and `tprv5`/`tpub5` (testnet) Base58Check encodings. -/
def VERSION_MAINNET_PRV : Nat := 0x98F620D7
def VERSION_MAINNET_PUB : Nat := 0x98F6AF7E
def VERSION_TESTNET_PRV : Nat := 0x8E005C3A
def VERSION_TESTNET_PUB : Nat := 0x8E00EAE1

/-- Validity predicate for BIP-32 depth, 4-byte parent fingerprint, and 32-bit child number.
    Depth 0 (master) requires zero fingerprint and child number 0. -/
def validDepthMeta (depth : Nat) (parentFp : List UInt8) (childNum : Nat) : Bool :=
  depth < 256 && parentFp.length == 4 && childNum < 2 ^ 32 &&
  (depth != 0 || (parentFp == List.replicate 4 (0 : UInt8) && childNum == 0))

/-- Serialize an extended private key into the 144-byte binary BIP-32-P521 payload:
    `ver(4) || depth(1) || parentFp(4) || childNum(4) || chainCode(64) || 0x00(1) || key(66)`. -/
def serializeXprvBytes (ver : Nat) (xprv : ExtPrivKey) : Option (List UInt8) :=
  if ver < 2 ^ 32 && 0 < xprv.key && xprv.key < N &&
     xprv.chainCode.length == 64 && validDepthMeta xprv.depth xprv.parentFp xprv.childNum then
    some (ser32 ver ++ [UInt8.ofNat xprv.depth] ++ xprv.parentFp ++ ser32 xprv.childNum ++
          xprv.chainCode ++ ((0x00 : UInt8) :: natToBeBytesFixed 66 xprv.key))
  else none

/-- Deserialize a 144-byte binary BIP-32-P521 extended private key payload. -/
def deserializeXprvBytes (bs : List UInt8) : Option (Nat × ExtPrivKey) :=
  if bs.length != 144 then none
  else if bs.getD 77 1 != 0x00 then none
  else
    let ver := beBytesToNat (bs.take 4)
    let depth := (bs.getD 4 0).toNat
    let parentFp := (bs.drop 5).take 4
    let childNum := beBytesToNat ((bs.drop 9).take 4)
    let chainCode := (bs.drop 13).take 64
    let key := beBytesToNat (bs.drop 78)
    if 0 < key && key < N && validDepthMeta depth parentFp childNum then
      some (ver, ⟨key, chainCode, depth, parentFp, childNum⟩)
    else none

/-- Base58Check-encode an extended private key. -/
def xprvEncode (ver : Nat) (xprv : ExtPrivKey) : Option String :=
  (serializeXprvBytes ver xprv).map base58CheckEncode

/-- Base58Check-decode an extended private key. -/
def xprvDecode (s : String) : Option (Nat × ExtPrivKey) :=
  match base58CheckDecode s with
  | none => none
  | some bs => deserializeXprvBytes bs

/-- Serialize an extended public key into the 144-byte binary BIP-32-P521 payload:
    `ver(4) || depth(1) || parentFp(4) || childNum(4) || chainCode(64) || serP67(pub)(67)`. -/
def serializeXpubBytes (ver : Nat) (xpub : ExtPubKey) : Option (List UInt8) :=
  match xpub.pub with
  | .inf => none
  | .pt x y =>
    if ver < 2 ^ 32 && onCurve x y && xpub.chainCode.length == 64 &&
       validDepthMeta xpub.depth xpub.parentFp xpub.childNum then
      match serP67 xpub.pub with
      | none => none
      | some pk67 =>
        some (ser32 ver ++ [UInt8.ofNat xpub.depth] ++ xpub.parentFp ++ ser32 xpub.childNum ++
              xpub.chainCode ++ pk67)
    else none

/-- Deserialize a 144-byte binary BIP-32-P521 extended public key payload,
    decompressing the 67-byte SEC1 compressed P-521 point via `feSqrtNat`. -/
def deserializeXpubBytes (bs : List UInt8) : Option (Nat × ExtPubKey) :=
  if bs.length != 144 then none
  else
    let keyPrefix := bs.getD 77 0
    if keyPrefix != 0x02 && keyPrefix != 0x03 then none
    else
      let ver := beBytesToNat (bs.take 4)
      let depth := (bs.getD 4 0).toNat
      let parentFp := (bs.drop 5).take 4
      let childNum := beBytesToNat ((bs.drop 9).take 4)
      let chainCode := (bs.drop 13).take 64
      let x := beBytesToNat (bs.drop 78)
      if x >= P || !validDepthMeta depth parentFp childNum then none
      else
        let rhs := fAdd (fSub (fMul (fMul x x) x) (fMul 3 x)) CURVE_B
        match feSqrtNat rhs with
        | none => none
        | some y0 =>
          let wantOdd := keyPrefix == 0x03
          let y := if (y0 % 2 == 1) == wantOdd then y0 else fNeg y0
          if (y % 2 == 1) == wantOdd then
            some (ver, ⟨.pt x y, chainCode, depth, parentFp, childNum⟩)
          else none

/-- Base58Check-encode an extended public key. -/
def xpubEncode (ver : Nat) (xpub : ExtPubKey) : Option String :=
  (serializeXpubBytes ver xpub).map base58CheckEncode

/-- Base58Check-decode an extended public key. -/
def xpubDecode (s : String) : Option (Nat × ExtPubKey) :=
  match base58CheckDecode s with
  | none => none
  | some bs => deserializeXpubBytes bs

/-! #### Roundtrip & prefix-format proofs -/

private theorem beBytesToNat_natToBeBytesFixed (len v : Nat) (hv : v < 256 ^ len) :
    beBytesToNat (natToBeBytesFixed len v) = v := by
  induction len generalizing v with
  | zero =>
    simp only [Nat.pow_zero] at hv
    simp [natToBeBytesFixed, beBytesToNat]
    omega
  | succ len ih =>
    unfold natToBeBytesFixed
    rw [beBytesToNat_append, beBytesToNat_singleton]
    simp only [List.length_singleton, Nat.pow_one]
    have hdiv_lt : v / 256 < 256 ^ len := by
      rw [Nat.pow_succ] at hv; omega
    rw [ih (v / 256) hdiv_lt]
    have hmod_lt : v % 256 < 256 := Nat.mod_lt v (by omega)
    simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hmod_lt]
    omega

private theorem list_getD_append_cons {α : Type} (a : List α) (x : α) (c : List α) (d : α) :
    (a ++ x :: c).getD a.length d = x := by
  induction a with
  | nil => rfl
  | cons _ rest ih => exact ih

private theorem list_drop_take_exact {α : Type} (a b c : List α) :
    ((a ++ b ++ c).drop a.length).take b.length = b := by
  rw [List.append_assoc, List.drop_left, List.take_left]

private theorem N_lt_256_66 : N < 256 ^ 66 := by decide

theorem deserializeXprvBytes_serializeXprvBytes (ver : Nat) (xprv : ExtPrivKey) (bs : List UInt8)
    (h : serializeXprvBytes ver xprv = some bs) :
    deserializeXprvBytes bs = some (ver, xprv) := by
  unfold serializeXprvBytes at h
  split at h
  · rename_i hcond
    injection h with hbs
    subst hbs
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨hver_lt, hk_pos⟩, hk_lt⟩, hcc_len⟩, hmeta⟩
    have hmeta_parts := hmeta
    unfold validDepthMeta at hmeta_parts
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta_parts
    rcases hmeta_parts with ⟨⟨⟨hdepth_lt, hfp_len⟩, hchild_lt⟩, _⟩
    let c0 := ser32 ver
    let c1 := [UInt8.ofNat xprv.depth]
    let c2 := xprv.parentFp
    let c3 := ser32 xprv.childNum
    let c4 := xprv.chainCode
    let c6 := natToBeBytesFixed 66 xprv.key
    have hl0 : c0.length = 4 := ser32_length ver
    have hl1 : c1.length = 1 := rfl
    have hl2 : c2.length = 4 := hfp_len
    have hl3 : c3.length = 4 := ser32_length xprv.childNum
    have hl4 : c4.length = 64 := hcc_len
    have hl6 : c6.length = 66 := natToBeBytesFixed_length 66 xprv.key
    let payload := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ ((0x00 : UInt8) :: c6)
    have hplen : payload.length = 144 := by
      simp only [payload, List.length_append, List.length_cons, hl0, hl1, hl2, hl3, hl4, hl6]
    have hget77 : payload.getD 77 1 = 0x00 := by
      have hpre : (c0 ++ c1 ++ c2 ++ c3 ++ c4).length = 77 := by
        simp only [List.length_append, hl0, hl1, hl2, hl3, hl4]
      rw [← hpre]
      exact list_getD_append_cons (c0 ++ c1 ++ c2 ++ c3 ++ c4) 0x00 c6 1
    have htake4 : payload.take 4 = c0 := by
      have heq : payload = c0 ++ (c1 ++ c2 ++ c3 ++ c4 ++ (0x00 :: c6)) := by
        simp [payload, List.append_assoc]
      rw [heq, ← hl0, List.take_left]
    have hget4 : payload.getD 4 0 = UInt8.ofNat xprv.depth := by
      have heq : payload = c0 ++ UInt8.ofNat xprv.depth :: (c2 ++ c3 ++ c4 ++ (0x00 :: c6)) := by
        simp [payload, c1, List.append_assoc]
      rw [heq, ← hl0]
      exact list_getD_append_cons c0 (UInt8.ofNat xprv.depth) _ 0
    have hfp : (payload.drop 5).take 4 = c2 := by
      have heq : payload = (c0 ++ c1) ++ c2 ++ (c3 ++ c4 ++ (0x00 :: c6)) := by
        simp [payload, List.append_assoc]
      have h5 : (c0 ++ c1).length = 5 := by simp [hl0, hl1]
      rw [heq, ← h5, ← hl2]
      exact list_drop_take_exact _ _ _
    have hchild : (payload.drop 9).take 4 = c3 := by
      have heq : payload = (c0 ++ c1 ++ c2) ++ c3 ++ (c4 ++ (0x00 :: c6)) := by
        simp [payload, List.append_assoc]
      have h9 : (c0 ++ c1 ++ c2).length = 9 := by simp [hl0, hl1, hl2]
      rw [heq, ← h9, ← hl3]
      exact list_drop_take_exact _ _ _
    have hcc : (payload.drop 13).take 64 = c4 := by
      have heq : payload = (c0 ++ c1 ++ c2 ++ c3) ++ c4 ++ (0x00 :: c6) := by
        simp [payload, List.append_assoc]
      have h13 : (c0 ++ c1 ++ c2 ++ c3).length = 13 := by simp [hl0, hl1, hl2, hl3]
      rw [heq, ← h13, ← hl4]
      exact list_drop_take_exact _ _ _
    have hkey_bytes : payload.drop 78 = c6 := by
      have heq : payload = (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ [(0x00 : UInt8)]) ++ c6 := by
        simp [payload, List.append_assoc]
      have h78 : (c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ [(0x00 : UInt8)]).length = 78 := by
        simp [hl0, hl1, hl2, hl3, hl4]
      rw [heq, ← h78, List.drop_left]
    have hver_dec : beBytesToNat c0 = ver :=
      beBytesToNat_natToBeBytesFixed 4 ver (by omega)
    have hdepth_dec : (UInt8.ofNat xprv.depth).toNat = xprv.depth := by
      simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hdepth_lt]
    have hchild_dec : beBytesToNat c3 = xprv.childNum :=
      beBytesToNat_natToBeBytesFixed 4 xprv.childNum (by omega)
    have hkey_dec : beBytesToNat c6 = xprv.key :=
      beBytesToNat_natToBeBytesFixed 66 xprv.key (Nat.lt_trans hk_lt N_lt_256_66)
    unfold deserializeXprvBytes
    change (if payload.length != 144 then none
            else if payload.getD 77 1 != 0x00 then none
            else
              let v := beBytesToNat (payload.take 4)
              let d := (payload.getD 4 0).toNat
              let fp := (payload.drop 5).take 4
              let cn := beBytesToNat ((payload.drop 9).take 4)
              let cc := (payload.drop 13).take 64
              let k := beBytesToNat (payload.drop 78)
              if 0 < k && k < N && validDepthMeta d fp cn then
                some (v, ⟨k, cc, d, fp, cn⟩)
              else none) = some (ver, xprv)
    rw [hplen, hget77, htake4, hget4, hfp, hchild, hcc, hkey_bytes,
        hver_dec, hdepth_dec, hchild_dec, hkey_dec]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hk_pos, hk_lt,
               decide_true, Bool.and_self, c2, c4, hmeta]
  · cases h

/-- Theorem 5: Universal BIP-32 extended private key encode/decode roundtrip. -/
theorem xprvDecode_encode (ver : Nat) (xprv : ExtPrivKey) (s : String)
    (h : xprvEncode ver xprv = some s) :
    xprvDecode s = some (ver, xprv) := by
  unfold xprvEncode at h
  rcases hser : serializeXprvBytes ver xprv with _ | bs
  · rw [hser] at h; cases h
  · rw [hser] at h
    simp only [Option.map_some] at h
    injection h with hs
    subst hs
    unfold xprvDecode
    rw [base58CheckDecode_encode]
    exact deserializeXprvBytes_serializeXprvBytes ver xprv bs hser

/-! #### Mainnet 202-character `"xprv5"` / `"xpub5"` prefix & length theorems -/

private theorem natToBase58Pos_prefix_and_len :
    ∀ (k v p : Nat), 0 < p → p * 58 ^ k ≤ v → v < (p + 1) * 58 ^ k →
      (natToBase58Pos v).length = (natToBase58Pos p).length + k ∧
      (natToBase58Pos v).take (natToBase58Pos p).length = natToBase58Pos p
  | 0, v, p, _, hlo, hhi => by
    simp only [Nat.pow_zero, Nat.mul_one] at hlo hhi
    have heq : v = p := by omega
    subst heq
    simp
  | k + 1, v, p, hp, hlo, hhi => by
    have hpow : 58 ^ (k + 1) = 58 ^ k * 58 := Nat.pow_succ 58 k
    have hpow_pos : 0 < 58 ^ k := Nat.pow_pos (by omega)
    have hge58 : ¬ (v < 58) := by
      have h1 : 1 * (1 * 58) ≤ p * (58 ^ k * 58) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right 58 (by omega))
      rw [hpow] at hlo
      have h58 : 58 ≤ v := Nat.le_trans (by omega) (Nat.le_trans h1 hlo)
      omega
    have hdiv_lo : p * 58 ^ k ≤ v / 58 := by
      rw [hpow, ← Nat.mul_assoc] at hlo
      have hle := Nat.div_le_div_right (c := 58) hlo
      rwa [Nat.mul_div_cancel _ (by omega)] at hle
    have hdiv_hi : v / 58 < (p + 1) * 58 ^ k := by
      have hhi' : v < 58 * ((p + 1) * 58 ^ k) := by
        calc v < (p + 1) * 58 ^ (k + 1) := hhi
          _ = (p + 1) * (58 ^ k * 58) := by rw [hpow]
          _ = ((p + 1) * 58 ^ k) * 58 := by rw [Nat.mul_assoc]
          _ = 58 * ((p + 1) * 58 ^ k) := Nat.mul_comm _ _
      exact Nat.div_lt_of_lt_mul hhi'
    have ⟨ih_len, ih_take⟩ := natToBase58Pos_prefix_and_len k (v / 58) p hp hdiv_lo hdiv_hi
    have hv_eq : natToBase58Pos v = natToBase58Pos (v / 58) ++ [v % 58] := by
      rw [natToBase58Pos]
      simp only [hge58, ↓reduceIte]
    rw [hv_eq]
    constructor
    · simp only [List.length_append, List.length_singleton, ih_len]; omega
    · rw [List.take_append_of_le_length (by omega), ih_take]

private theorem startsWith_append_self (p s : String) : (p ++ s).startsWith p = true := by
  simp only [String.startsWith, String.Slice.startsWith_string_iff, String.copy_toSlice,
             String.toList_append, List.prefix_append]

private theorem base58Check_prefix_and_len (ver p : Nat) (pfx : String) (payload : List UInt8)
    (hpayload : ∃ rest : List UInt8, payload = ser32 ver ++ rest ∧ rest.length = 140)
    (hver_hi : (ser32 ver).head? ≠ some (0 : UInt8))
    (hver_val : beBytesToNat (ser32 ver) = ver)
    (hp_pos : 0 < p)
    (hp_chars : (natToBase58Pos p).map b58ValToChar = pfx.toList)
    (hp_len : (natToBase58Pos p).length = 5)
    (hlo_bound : p * 58 ^ 197 ≤ ver * 256 ^ 144)
    (hhi_bound : (ver + 1) * 256 ^ 144 ≤ (p + 1) * 58 ^ 197) :
    (base58CheckEncode payload).length = 202 ∧
    (base58CheckEncode payload).startsWith pfx = true := by
  rcases hpayload with ⟨rest, hpeq, hrest_len⟩
  let chk := (doubleSha256 payload).take 4
  have hchk_len : chk.length = 4 := by
    rw [List.length_take, doubleSha256_length]; decide
  let raw := payload ++ chk
  have hraw_eq : raw = ser32 ver ++ (rest ++ chk) := by
    simp [raw, hpeq, List.append_assoc]
  have htail_len : (rest ++ chk).length = 144 := by
    rw [List.length_append, hrest_len, hchk_len]
  have hcz : countLeadingZeros raw = 0 := by
    rw [hraw_eq]
    cases hs : ser32 ver with
    | nil =>
      have := congrArg List.length hs
      rw [ser32_length] at this
      cases this
    | cons b0 r0 =>
      rw [hs] at hver_hi
      have hb0_ne : b0 ≠ 0 := fun hz => hver_hi (by rw [hz]; rfl)
      simp only [List.cons_append]
      unfold countLeadingZeros
      simp [beq_false_of_ne hb0_ne]
  have hv_val : beBytesToNat raw = ver * 256 ^ 144 + beBytesToNat (rest ++ chk) := by
    rw [hraw_eq, beBytesToNat_append, hver_val, htail_len]
  have hrem_lt : beBytesToNat (rest ++ chk) < 256 ^ 144 := by
    rw [← htail_len]; exact beBytesToNat_lt_pow _
  have hv_lo : p * 58 ^ 197 ≤ beBytesToNat raw :=
    Nat.le_trans hlo_bound (by rw [hv_val]; exact Nat.le_add_right _ _)
  have hv_hi : beBytesToNat raw < (p + 1) * 58 ^ 197 := by
    have h1 : ver * 256 ^ 144 + beBytesToNat (rest ++ chk) < (ver + 1) * 256 ^ 144 := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_lt_add_left hrem_lt _
    rw [hv_val]
    exact Nat.lt_of_lt_of_le h1 hhi_bound
  have hv_pos : 0 < beBytesToNat raw := by
    have hp58 : 0 < 58 ^ 197 := Nat.pow_pos (by omega)
    have hmul : 0 < p * 58 ^ 197 := Nat.mul_pos hp_pos hp58
    exact Nat.lt_of_lt_of_le hmul hv_lo
  have hv_ne0 : (beBytesToNat raw == 0) = false := by
    cases h : (beBytesToNat raw == 0) with
    | false => rfl
    | true =>
      have hz := beq_iff_eq.mp h
      rw [hz] at hv_pos
      cases hv_pos
  have ⟨hd_len, hd_take⟩ := natToBase58Pos_prefix_and_len 197 (beBytesToNat raw) p hp_pos hv_lo hv_hi
  unfold base58CheckEncode base58Encode
  change (String.ofList (List.replicate (countLeadingZeros raw) '1' ++
            (natToBase58Digits (beBytesToNat raw)).map b58ValToChar)).length = 202 ∧
         (String.ofList (List.replicate (countLeadingZeros raw) '1' ++
            (natToBase58Digits (beBytesToNat raw)).map b58ValToChar)).startsWith pfx = true
  rw [hcz]
  unfold natToBase58Digits
  rw [hv_ne0]
  simp only [List.replicate_zero, List.nil_append, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rw [String.length_ofList, List.length_map, hd_len, hp_len]
  · let ds := natToBase58Pos (beBytesToNat raw)
    have hsplit : ds.map b58ValToChar = pfx.toList ++ (ds.drop 5).map b58ValToChar := by
      calc ds.map b58ValToChar
          = (ds.take 5 ++ ds.drop 5).map b58ValToChar := by rw [List.take_append_drop]
        _ = (ds.take 5).map b58ValToChar ++ (ds.drop 5).map b58ValToChar := List.map_append
        _ = pfx.toList ++ (ds.drop 5).map b58ValToChar := by rw [← hp_len, hd_take, hp_chars]
    have hstr : String.ofList (ds.map b58ValToChar) =
        pfx ++ String.ofList ((ds.drop 5).map b58ValToChar) := by
      apply String.ext
      rw [String.toList_ofList, String.toList_append, String.toList_ofList, hsplit]
    change (String.ofList (ds.map b58ValToChar)).startsWith pfx = true
    rw [hstr]
    exact startsWith_append_self pfx _

private def P_XPRV5 : Nat := base58DigitsToNat [55, 47, 49, 53, 4]
private def P_XPUB5 : Nat := base58DigitsToNat [55, 47, 52, 34, 4]

private theorem natToBase58Pos_xprv5 :
    natToBase58Pos P_XPRV5 = [55, 47, 49, 53, 4] :=
  natToBase58Pos_base58DigitsToNat [55, 47, 49, 53, 4] 55 [47, 49, 53, 4] rfl
    (by decide) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem natToBase58Pos_xpub5 :
    natToBase58Pos P_XPUB5 = [55, 47, 52, 34, 4] :=
  natToBase58Pos_base58DigitsToNat [55, 47, 52, 34, 4] 55 [47, 52, 34, 4] rfl
    (by decide) (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)

private theorem xprv5_lo_bound : P_XPRV5 * 58 ^ 197 ≤ VERSION_MAINNET_PRV * 256 ^ 144 := by decide
private theorem xprv5_hi_bound : (VERSION_MAINNET_PRV + 1) * 256 ^ 144 ≤ (P_XPRV5 + 1) * 58 ^ 197 := by decide
private theorem xpub5_lo_bound : P_XPUB5 * 58 ^ 197 ≤ VERSION_MAINNET_PUB * 256 ^ 144 := by decide
private theorem xpub5_hi_bound : (VERSION_MAINNET_PUB + 1) * 256 ^ 144 ≤ (P_XPUB5 + 1) * 58 ^ 197 := by decide

/-- Theorem 6: Every mainnet P-521 BIP-32 extended private key has Base58Check length 202
    and starts with `"xprv5"`. -/
theorem xprv_mainnet_prefix_and_len (xprv : ExtPrivKey) (s : String)
    (h : xprvEncode VERSION_MAINNET_PRV xprv = some s) :
    s.length = 202 ∧ s.startsWith "xprv5" = true := by
  unfold xprvEncode at h
  rcases hser : serializeXprvBytes VERSION_MAINNET_PRV xprv with _ | payload
  · rw [hser] at h; cases h
  · rw [hser] at h
    simp only [Option.map_some] at h
    injection h with hs
    subst hs
    unfold serializeXprvBytes at hser
    split at hser
    · rename_i hcond
      injection hser with hp
      subst hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      rcases hcond with ⟨⟨⟨⟨_, _⟩, _⟩, hcc_len⟩, hmeta⟩
      unfold validDepthMeta at hmeta
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
      have hfp_len : xprv.parentFp.length = 4 := hmeta.1.1.2
      apply base58Check_prefix_and_len VERSION_MAINNET_PRV P_XPRV5 "xprv5"
      · refine ⟨[UInt8.ofNat xprv.depth] ++ xprv.parentFp ++ ser32 xprv.childNum ++
                xprv.chainCode ++ ((0x00 : UInt8) :: natToBeBytesFixed 66 xprv.key), ?_, ?_⟩
        · simp [List.append_assoc]
        · simp [List.length_append, List.length_cons, hfp_len, ser32_length, hcc_len,
                natToBeBytesFixed_length]
      · decide
      · decide
      · decide
      · rw [natToBase58Pos_xprv5]; decide
      · rw [natToBase58Pos_xprv5]; decide
      · exact xprv5_lo_bound
      · exact xprv5_hi_bound
    · cases hser

/-- Theorem 7: Every mainnet P-521 BIP-32 extended public key has Base58Check length 202
    and starts with `"xpub5"`. -/
theorem xpub_mainnet_prefix_and_len (xpub : ExtPubKey) (s : String)
    (h : xpubEncode VERSION_MAINNET_PUB xpub = some s) :
    s.length = 202 ∧ s.startsWith "xpub5" = true := by
  unfold xpubEncode at h
  rcases hser : serializeXpubBytes VERSION_MAINNET_PUB xpub with _ | payload
  · rw [hser] at h; cases h
  · rw [hser] at h
    simp only [Option.map_some] at h
    injection h with hs
    subst hs
    unfold serializeXpubBytes at hser
    cases hpub : xpub.pub with
    | inf => rw [hpub] at hser; cases hser
    | pt x y =>
      rw [hpub] at hser
      dsimp only at hser
      split at hser
      · rename_i hcond
        rcases hserP : serP67 (.pt x y) with _ | pk67
        · rw [hserP] at hser; cases hser
        · rw [hserP] at hser
          injection hser with hp
          subst hp
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨_, _⟩, hcc_len⟩, hmeta⟩
          unfold validDepthMeta at hmeta
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hmeta
          have hfp_len : xpub.parentFp.length = 4 := hmeta.1.1.2
          have hpk_len : pk67.length = 67 := (serP67_length (.pt x y) pk67 hserP).1
          apply base58Check_prefix_and_len VERSION_MAINNET_PUB P_XPUB5 "xpub5"
          · refine ⟨[UInt8.ofNat xpub.depth] ++ xpub.parentFp ++ ser32 xpub.childNum ++
                    xpub.chainCode ++ pk67, ?_, ?_⟩
            · simp [List.append_assoc]
            · simp [List.length_append, hfp_len, ser32_length, hcc_len, hpk_len]
          · decide
          · decide
          · decide
          · rw [natToBase58Pos_xpub5]; decide
          · rw [natToBase58Pos_xpub5]; decide
          · exact xpub5_lo_bound
          · exact xpub5_hi_bound
      · cases hser

end Secp521r1.Base58
