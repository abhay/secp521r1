/-
  Formal specification and verification of BIP-360-analog Pay-to-Merkle-Root (P2MR)
  script trees, control block codec, and P-521 quantum tripwire state machine:
    - 32-byte tagged SHA-512 Merkle leaf/branch hashes (`p2mrHash`, `p2mrLeafHash`, `p2mrBranchHash`)
    - Universal commutativity of sorted branch hashes (`p2mrBranchHash_comm`)
    - Binary script tree (`ScriptTree`), 32-byte witness-program-compatible root (`treeRoot_length`),
      and complete Merkle proof extraction & verification (`merkleProof_complete`)
    - BIP-360 keyless control block codec (`encodeControlBlock` / `decodeControlBlock`) with
      universal length and roundtrip theorems
    - Verifiably NUMS tripwire point `P_TRIPWIRE` via Simplified SWU (`P_TRIPWIRE_onCurve`)
    - Monotone tripwire activation state machine proving ECC retirement after activation delay
      (`tripwire_monotone`, `tripwire_trigger_disables_ecc`) and unconditional PQC spendability
      (`pqc_leaf_always_allowed`, `p2mr_no_confiscation`)
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Group
import Secp521r1Proofs.SWU
import Secp521r1Proofs.DER
import Secp521r1Proofs.Hash

set_option exponentiation.threshold 1024

namespace Secp521r1.P2MR

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.SWU
open Secp521r1.DER
open Secp521r1.Hash

/-! ### Part 1: Tagged 32-Byte P2MR Hashes & Lexicographical Branch Ordering -/

/-- Truncated 32-byte tagged SHA-512 hash used for P2MR Merkle commitments. -/
def p2mrHash (tag msg : List UInt8) : List UInt8 :=
  (taggedSha512 tag msg).take 32

theorem p2mrHash_length (tag msg : List UInt8) : (p2mrHash tag msg).length = 32 := by
  unfold p2mrHash
  rw [List.length_take, taggedSha512_length]
  decide

/-- Fixed-width little-endian encoding of `v` into `len` bytes. -/
def natToLeBytesFixed : Nat → Nat → List UInt8
  | 0, _ => []
  | len + 1, v => UInt8.ofNat (v % 256) :: natToLeBytesFixed len (v / 256)

/-- Bitcoin CompactSize variable-length integer encoding for script length prefixing. -/
def compactSize (n : Nat) : List UInt8 :=
  if n < 0xfd then [UInt8.ofNat n]
  else if n < 0x10000 then (0xfd : UInt8) :: natToLeBytesFixed 2 n
  else if n < 0x100000000 then (0xfe : UInt8) :: natToLeBytesFixed 4 n
  else (0xff : UInt8) :: natToLeBytesFixed 8 n

/-- P2MR leaf hash: `p2mrHash("TapLeaf", leafVer || compactSize(script.length) || script)`. -/
def p2mrLeafHash (ver : UInt8) (script : List UInt8) : List UInt8 :=
  p2mrHash (asciiToBytes "TapLeaf") (ver :: compactSize script.length ++ script)

theorem p2mrLeafHash_length (ver : UInt8) (script : List UInt8) :
    (p2mrLeafHash ver script).length = 32 :=
  p2mrHash_length _ _

/-- Lexicographical `≤` comparison on byte lists. -/
def bytesLexLe : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
    if x < y then true
    else if x == y then bytesLexLe xs ys
    else false

private theorem bytesLexLe_antisymm :
    ∀ (a b : List UInt8), bytesLexLe a b = true → bytesLexLe b a = true → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, _, hba => by cases hba
  | _ :: _, [], hab, _ => by cases hab
  | x :: xs, y :: ys, hab, hba => by
    unfold bytesLexLe at hab hba
    by_cases hxy : x < y
    · have hyx_nlt : ¬ (y < x) := by
        intro hlt
        have h1 : x.toNat < y.toNat := hxy
        have h2 : y.toNat < x.toNat := hlt
        omega
      have hyx_ne : (y == x) = false := by
        cases h : (y == x) with
        | false => rfl
        | true =>
          have heq : y = x := beq_iff_eq.mp h
          subst heq
          have h1 : y.toNat < y.toNat := hxy
          omega
      simp only [hyx_nlt, ↓reduceIte, hyx_ne, Bool.false_eq_true] at hba
    · by_cases heq : x = y
      · subst heq
        have hnn : ¬ (x < x) := by
          intro hlt
          have h1 : x.toNat < x.toNat := hlt
          omega
        simp only [hnn, ↓reduceIte, beq_self_eq_true] at hab hba
        exact congrArg (x :: ·) (bytesLexLe_antisymm xs ys hab hba)
      · have hne : (x == y) = false := beq_false_of_ne heq
        simp only [hxy, ↓reduceIte, hne, Bool.false_eq_true] at hab

private theorem bytesLexLe_total :
    ∀ (a b : List UInt8), bytesLexLe a b = false → bytesLexLe b a = true
  | [], _, hab => by cases hab
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, hab => by
    unfold bytesLexLe at hab ⊢
    by_cases hxy : x < y
    · simp only [hxy, ↓reduceIte] at hab
      cases hab
    · by_cases heq : x = y
      · subst heq
        have hnn : ¬ (x < x) := by
          intro hlt
          have h1 : x.toNat < x.toNat := hlt
          omega
        simp only [hnn, ↓reduceIte, beq_self_eq_true] at hab ⊢
        exact bytesLexLe_total xs ys hab
      · have hyx : y < x := by
          have h1 : ¬ (x.toNat < y.toNat) := hxy
          have h2 : x.toNat ≠ y.toNat := fun h => heq (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
          exact Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm h2)
        simp only [hyx, ↓reduceIte]

/-- P2MR lexicographically sorted branch hash:
    `p2mrHash("TapBranch", min(a, b) || max(a, b))`. -/
def p2mrBranchHash (a b : List UInt8) : List UInt8 :=
  if bytesLexLe a b then
    p2mrHash (asciiToBytes "TapBranch") (a ++ b)
  else
    p2mrHash (asciiToBytes "TapBranch") (b ++ a)

theorem p2mrBranchHash_length (a b : List UInt8) :
    (p2mrBranchHash a b).length = 32 := by
  unfold p2mrBranchHash
  split <;> exact p2mrHash_length _ _

/-- Theorem (Branch Hash Commutativity):
    Lexicographical sorting makes `p2mrBranchHash` symmetric on all equal-length digests. -/
theorem p2mrBranchHash_comm (a b : List UInt8) (_hlen : a.length = b.length) :
    p2mrBranchHash a b = p2mrBranchHash b a := by
  unfold p2mrBranchHash
  cases hab : bytesLexLe a b with
  | true =>
    cases hba : bytesLexLe b a with
    | true =>
      have heq : a = b := bytesLexLe_antisymm a b hab hba
      subst heq
      rfl
    | false =>
      simp
  | false =>
    have hba : bytesLexLe b a = true := bytesLexLe_total a b hab
    simp [hba]

/-! ### Part 2: Binary P2MR Script Trees & Merkle Proof Completeness -/

/-- Binary P2MR script tree (no internal key-path). -/
inductive ScriptTree where
  | leaf (ver : UInt8) (script : List UInt8)
  | branch (left right : ScriptTree)
  deriving Repr, DecidableEq

/-- Compute the 32-byte Merkle root of a `ScriptTree`. -/
def treeRoot : ScriptTree → List UInt8
  | .leaf ver script => p2mrLeafHash ver script
  | .branch l r => p2mrBranchHash (treeRoot l) (treeRoot r)

/-- Theorem: Every `ScriptTree` has a 32-byte Merkle root (fitting within the 40-byte SegWit witness program limit). -/
theorem treeRoot_length (t : ScriptTree) : (treeRoot t).length = 32 := by
  cases t with
  | leaf ver script => exact p2mrLeafHash_length ver script
  | branch l r => exact p2mrBranchHash_length _ _

theorem treeRoot_segwit_bound (t : ScriptTree) : (treeRoot t).length ≤ 40 := by
  rw [treeRoot_length]; omega

/-- Fold a leaf hash upward through a list of Merkle sibling digests. -/
def foldMerkleRoot (cur : List UInt8) : List (List UInt8) → List UInt8
  | [] => cur
  | sib :: rest => foldMerkleRoot (p2mrBranchHash cur sib) rest

private theorem foldMerkleRoot_append (cur : List UInt8) (p1 p2 : List (List UInt8)) :
    foldMerkleRoot cur (p1 ++ p2) = foldMerkleRoot (foldMerkleRoot cur p1) p2 := by
  induction p1 generalizing cur with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, foldMerkleRoot]
    exact ih _

/-- Verify a P2MR Merkle inclusion proof against an expected 32-byte root. -/
def verifyMerkleProof (leafVer : UInt8) (script : List UInt8)
    (siblings : List (List UInt8)) (expectedRoot : List UInt8) : Bool :=
  siblings.all (fun s => s.length == 32) &&
  (foldMerkleRoot (p2mrLeafHash leafVer script) siblings == expectedRoot)

/-- Membership predicate: `(ver, script)` appears as a leaf in `ScriptTree`. -/
def treeHasLeaf (ver : UInt8) (script : List UInt8) : ScriptTree → Prop
  | .leaf v s => v = ver ∧ s = script
  | .branch l r => treeHasLeaf ver script l ∨ treeHasLeaf ver script r

/-- Constructive Merkle proof extractor returning the sibling path from leaf to root. -/
def extractProof (ver : UInt8) (script : List UInt8) : ScriptTree → Option (List (List UInt8))
  | .leaf v s => if v == ver && s == script then some [] else none
  | .branch l r =>
    match extractProof ver script l with
    | some path => some (path ++ [treeRoot r])
    | none =>
      match extractProof ver script r with
      | some path => some (path ++ [treeRoot l])
      | none => none

/-- Helper: `extractProof` always succeeds whenever `treeHasLeaf` holds. -/
theorem extractProof_exists (t : ScriptTree) (ver : UInt8) (script : List UInt8)
    (h : treeHasLeaf ver script t) :
    ∃ siblings, extractProof ver script t = some siblings := by
  induction t with
  | leaf v s =>
    rcases h with ⟨hv, hs⟩
    subst hv; subst hs
    exact ⟨[], by simp [extractProof]⟩
  | branch l r ihl ihr =>
    unfold extractProof
    rcases hl : extractProof ver script l with _ | pl
    · rcases h with hleft | hright
      · rcases ihl hleft with ⟨pl, hpl⟩
        rw [hpl] at hl; cases hl
      · rcases ihr hright with ⟨pr, hpr⟩
        rw [hpr]
        exact ⟨pr ++ [treeRoot l], rfl⟩
    · exact ⟨pl ++ [treeRoot r], rfl⟩

/-- Helper: Every proof returned by `extractProof` consists solely of 32-byte sibling digests
    and verifies against `treeRoot t`. -/
theorem extractProof_sound (t : ScriptTree) (ver : UInt8) (script : List UInt8)
    (siblings : List (List UInt8))
    (h : extractProof ver script t = some siblings) :
    (∀ s ∈ siblings, s.length = 32) ∧
    verifyMerkleProof ver script siblings (treeRoot t) = true := by
  induction t generalizing siblings with
  | leaf v s =>
    unfold extractProof at h
    split at h
    · rename_i hcond
      injection h with hsib
      subst hsib
      have hv : v = ver := by
        cases h1 : (v == ver) with
        | true => exact beq_iff_eq.mp h1
        | false => simp [h1] at hcond
      have hs : s = script := by
        cases h1 : (s == script) with
        | true => exact beq_iff_eq.mp h1
        | false => simp [h1] at hcond
      subst hv; subst hs
      exact ⟨(fun _ hm => by cases hm), by simp [verifyMerkleProof, foldMerkleRoot, treeRoot]⟩
    · cases h
  | branch l r ihl ihr =>
    unfold extractProof at h
    rcases hl : extractProof ver script l with _ | pl
    · rw [hl] at h
      rcases hr : extractProof ver script r with _ | pr
      · rw [hr] at h; cases h
      · rw [hr] at h
        injection h with hsib
        subst hsib
        have ⟨hlen_r, hver_r⟩ := ihr pr hr
        unfold verifyMerkleProof at hver_r
        have hfold_r : foldMerkleRoot (p2mrLeafHash ver script) pr = treeRoot r := by
          cases h1 : (foldMerkleRoot (p2mrLeafHash ver script) pr == treeRoot r) with
          | true => exact beq_iff_eq.mp h1
          | false => simp [h1] at hver_r
        have hlen_all : ∀ s ∈ pr ++ [treeRoot l], s.length = 32 := by
          intro s hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · exact hlen_r s hm1
          · rw [List.mem_singleton.mp hm2]; exact treeRoot_length l
        refine ⟨hlen_all, ?_⟩
        unfold verifyMerkleProof
        have hall_true : (pr ++ [treeRoot l]).all (fun s => s.length == 32) = true := by
          rw [List.all_eq_true]
          intro s hm
          exact beq_iff_eq.mpr (hlen_all s hm)
        rw [hall_true, Bool.true_and, foldMerkleRoot_append, hfold_r]
        simp only [foldMerkleRoot, treeRoot]
        have hcomm : p2mrBranchHash (treeRoot r) (treeRoot l) = p2mrBranchHash (treeRoot l) (treeRoot r) :=
          p2mrBranchHash_comm (treeRoot r) (treeRoot l) (by rw [treeRoot_length, treeRoot_length])
        rw [hcomm]
        exact beq_self_eq_true _
    · rw [hl] at h
      injection h with hsib
      subst hsib
      have ⟨hlen_l, hver_l⟩ := ihl pl hl
      unfold verifyMerkleProof at hver_l
      have hfold_l : foldMerkleRoot (p2mrLeafHash ver script) pl = treeRoot l := by
        cases h1 : (foldMerkleRoot (p2mrLeafHash ver script) pl == treeRoot l) with
        | true => exact beq_iff_eq.mp h1
        | false => simp [h1] at hver_l
      have hlen_all : ∀ s ∈ pl ++ [treeRoot r], s.length = 32 := by
        intro s hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact hlen_l s hm1
        · rw [List.mem_singleton.mp hm2]; exact treeRoot_length r
      refine ⟨hlen_all, ?_⟩
      unfold verifyMerkleProof
      have hall_true : (pl ++ [treeRoot r]).all (fun s => s.length == 32) = true := by
        rw [List.all_eq_true]
        intro s hm
        exact beq_iff_eq.mpr (hlen_all s hm)
      rw [hall_true, Bool.true_and, foldMerkleRoot_append, hfold_l]
      simp only [foldMerkleRoot, treeRoot]
      exact beq_self_eq_true _

/-- Theorem (Merkle Proof Completeness):
    Every leaf in ANY `ScriptTree` has a 32-byte sibling path whose `verifyMerkleProof`
    evaluates to `true` against `treeRoot t`. -/
theorem merkleProof_complete (t : ScriptTree) (ver : UInt8) (script : List UInt8)
    (h : treeHasLeaf ver script t) :
    ∃ siblings : List (List UInt8),
      (∀ s ∈ siblings, s.length = 32) ∧
      verifyMerkleProof ver script siblings (treeRoot t) = true := by
  rcases extractProof_exists t ver script h with ⟨siblings, hex⟩
  exact ⟨siblings, extractProof_sound t ver script siblings hex⟩

/-! ### Part 3: BIP-360 Keyless Control Block Codec -/

/-- Split a byte list into consecutive 32-byte chunks. -/
def chunkBytes32 (bs : List UInt8) : List (List UInt8) :=
  if bs.length < 32 then []
  else bs.take 32 :: chunkBytes32 (bs.drop 32)
termination_by bs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- BIP-360 keyless control block encoding (no 32-byte internal key):
    `((leafVer ||| 1) :: siblings.flatten)`. -/
def encodeControlBlock (leafVer : UInt8) (siblings : List (List UInt8)) : List UInt8 :=
  (leafVer ||| (1 : UInt8)) :: siblings.flatten

/-- BIP-360 keyless control block decoder:
    enforces non-empty input, control byte LSB `(ctrl &&& 1) == 1`, and `(cb.length - 1) % 32 == 0`. -/
def decodeControlBlock (cb : List UInt8) : Option (UInt8 × List (List UInt8)) :=
  match cb with
  | [] => none
  | ctrl :: rest =>
    if (ctrl &&& (1 : UInt8)) != (1 : UInt8) || rest.length % 32 != 0 then none
    else
      let leafVer := ctrl &&& (0xfe : UInt8)
      some (leafVer, chunkBytes32 rest)

private theorem flatten_length_32 (siblings : List (List UInt8))
    (hlen : ∀ s ∈ siblings, s.length = 32) :
    siblings.flatten.length = 32 * siblings.length := by
  induction siblings with
  | nil => simp
  | cons s rest ih =>
    have hs : s.length = 32 := hlen s (List.Mem.head _)
    have hrest : ∀ x ∈ rest, x.length = 32 := fun x hx => hlen x (List.Mem.tail _ hx)
    simp only [List.flatten_cons, List.length_append, List.length_cons, hs, ih hrest]
    omega

/-- Theorem: A P2MR control block with `k` 32-byte sibling hashes has exact length `1 + 32 * k`
    (saving 32 bytes relative to BIP-341 Taproot's `33 + 32 * k` control block). -/
theorem encodeControlBlock_length (leafVer : UInt8) (siblings : List (List UInt8))
    (hlen : ∀ s ∈ siblings, s.length = 32) :
    (encodeControlBlock leafVer siblings).length = 1 + 32 * siblings.length := by
  unfold encodeControlBlock
  simp only [List.length_cons, flatten_length_32 siblings hlen]
  omega

private theorem chunkBytes32_flatten (siblings : List (List UInt8))
    (hlen : ∀ s ∈ siblings, s.length = 32) :
    chunkBytes32 siblings.flatten = siblings := by
  induction siblings with
  | nil => simp [chunkBytes32]
  | cons s rest ih =>
    have hs : s.length = 32 := hlen s (List.Mem.head _)
    have hrest : ∀ x ∈ rest, x.length = 32 := fun x hx => hlen x (List.Mem.tail _ hx)
    unfold chunkBytes32
    simp only [List.flatten_cons, List.length_append, hs]
    have hge : ¬ (32 + rest.flatten.length < 32) := by omega
    simp only [hge, ↓reduceIte]
    rw [← hs, List.take_left, List.drop_left]
    congr 1
    exact ih hrest

private theorem uint8_or_one_and_one (b : UInt8) :
    ((b ||| (1 : UInt8)) &&& (1 : UInt8)) = (1 : UInt8) := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem uint8_or_one_and_fe (b : UInt8) (heven : (b &&& (1 : UInt8)) = (0 : UInt8)) :
    ((b ||| (1 : UInt8)) &&& (0xfe : UInt8)) = b := by
  have hb0 : b.toBitVec[0] = false := by
    have h := congrArg (fun x => x.toBitVec[0]) heven
    simpa [UInt8.toBitVec_and, BitVec.getElem_and] using h
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  have hi8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hb0]

/-- Theorem (Control Block Codec Roundtrip):
    For any even leaf version `(leafVer &&& 1) == 0` and any list of 32-byte Merkle siblings,
    `decodeControlBlock (encodeControlBlock leafVer siblings) = some (leafVer, siblings)`. -/
theorem decodeControlBlock_encodeControlBlock (leafVer : UInt8) (siblings : List (List UInt8))
    (heven : (leafVer &&& (1 : UInt8)) = (0 : UInt8))
    (hlen : ∀ s ∈ siblings, s.length = 32) :
    decodeControlBlock (encodeControlBlock leafVer siblings) = some (leafVer, siblings) := by
  unfold encodeControlBlock decodeControlBlock
  dsimp only
  rw [uint8_or_one_and_one leafVer, flatten_length_32 siblings hlen]
  have hmod : (32 * siblings.length) % 32 = 0 := Nat.mul_mod_right 32 siblings.length
  rw [hmod]
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [uint8_or_one_and_fe leafVer heven, chunkBytes32_flatten siblings hlen]

/-! ### Part 4: Leaf Versions & P-521 Quantum Tripwire State Machine -/

/-- Post-quantum (hash/lattice-based) leaf version (`0xc2`, even). -/
def LEAF_VER_PQC : UInt8 := 0xc2

/-- Elliptic-curve (P-521 Schnorr/MuSig2) leaf version (`0xc4`, even). -/
def LEAF_VER_ECC : UInt8 := 0xc4

/-- Verifiably nothing-up-my-sleeve (NUMS) field input for the P-521 tripwire point. -/
def P_TRIPWIRE_U : Nat :=
  beBytesToNat (sha512 (asciiToBytes "Bitcoin P2MR P-521 Tripwire NUMS")) % P

/-- Verifiably NUMS P-521 tripwire point mapped directly onto NIST P-521 via RFC 9380 Simplified SWU. -/
def P_TRIPWIRE : AffPoint :=
  swuMap P_TRIPWIRE_U

/-- Theorem: `P_TRIPWIRE` is a valid non-infinity point on NIST P-521 (via universal SWU membership). -/
theorem P_TRIPWIRE_onCurve :
    match P_TRIPWIRE with
    | .inf => False
    | .pt x y => onCurve x y = true :=
  swuMap_onCurve P_TRIPWIRE_U

theorem P_TRIPWIRE_ne_inf : P_TRIPWIRE ≠ .inf := by
  intro h
  have hc := P_TRIPWIRE_onCurve
  rw [h] at hc
  exact hc

/-- Consensus state of the P-521 quantum tripwire. -/
structure TripwireState where
  triggered : Bool
  triggerHeight : Option Nat
  activationDelay : Nat
  deriving Repr, DecidableEq

/-- A valid tripwire witness is a scalar `0 < d < N` solving the discrete logarithm `d * G = P_TRIPWIRE`. -/
def validTripwireWitness (d : Nat) : Bool :=
  (0 < d && d < N) && (affScalarMul d G == P_TRIPWIRE)

/-- Single-block transition of the tripwire state machine at `height` with an optional witness. -/
def stepBlock (st : TripwireState) (height : Nat) (witness : Option Nat) : TripwireState :=
  if st.triggered then st
  else
    match witness with
    | some d =>
      if validTripwireWitness d then
        ⟨true, some height, st.activationDelay⟩
      else
        st
    | none => st

/-- Multi-block transition over a sequence of `(height, optional witness)` blocks. -/
def stepBlocks (st : TripwireState) (blocks : List (Nat × Option Nat)) : TripwireState :=
  blocks.foldl (fun cur blk => stepBlock cur blk.1 blk.2) st

/-- Returns `true` iff ECC leaves are permanently disabled at height `h`. -/
def eccDisabledAt (st : TripwireState) (h : Nat) : Bool :=
  match st.triggered, st.triggerHeight with
  | true, some h0 => decide (h ≥ h0 + st.activationDelay)
  | _, _ => false

/-- Consensus leaf spendability policy: PQC leaves are unconditionally allowed;
    ECC leaves are allowed only until the tripwire activation height is reached. -/
def leafAllowed (st : TripwireState) (h : Nat) (leafVer : UInt8) : Bool :=
  if leafVer == LEAF_VER_PQC then true
  else if leafVer == LEAF_VER_ECC then !eccDisabledAt st h
  else false

private theorem stepBlocks_of_triggered (st : TripwireState) (blocks : List (Nat × Option Nat))
    (htrig : st.triggered = true) :
    stepBlocks st blocks = st := by
  induction blocks with
  | nil => rfl
  | cons blk rest ih =>
    unfold stepBlocks
    dsimp only [List.foldl]
    have hstep : stepBlock st blk.1 blk.2 = st := by
      unfold stepBlock
      simp [htrig]
    rw [hstep]
    exact ih

/-- Theorem (Tripwire Monotonicity):
    Once triggered, the tripwire stays triggered forever with the exact same `triggerHeight`
    and `activationDelay` across any future sequence of blocks. -/
theorem tripwire_monotone (st : TripwireState) (blocks : List (Nat × Option Nat))
    (htrig : st.triggered = true) :
    (stepBlocks st blocks).triggered = true ∧
    (stepBlocks st blocks).triggerHeight = st.triggerHeight ∧
    (stepBlocks st blocks).activationDelay = st.activationDelay := by
  rw [stepBlocks_of_triggered st blocks htrig]
  exact ⟨htrig, rfl, rfl⟩

/-- Theorem (Tripwire ECC Retirement):
    Publishing a valid discrete-log witness `d` for `P_TRIPWIRE` at height `h0`
    (from an untriggered state, or a state already triggered at `hPrev ≤ h0`)
    guarantees `leafAllowed st' h LEAF_VER_ECC = false` for every height `h ≥ h0 + st.activationDelay`
    after any sequence of future blocks. -/
theorem tripwire_trigger_disables_ecc
    (st : TripwireState) (h0 d h : Nat) (futureBlocks : List (Nat × Option Nat))
    (hinit : st.triggered = false ∨ ∃ hPrev, st.triggerHeight = some hPrev ∧ hPrev ≤ h0)
    (hwit : validTripwireWitness d = true)
    (hh : h ≥ h0 + st.activationDelay) :
    let st' := stepBlocks (stepBlock st h0 (some d)) futureBlocks
    leafAllowed st' h LEAF_VER_ECC = false := by
  dsimp only
  have hneq : (LEAF_VER_ECC == LEAF_VER_PQC) = false := by decide
  rcases hinit with huntrig | ⟨hPrev, hprevEq, hprevLe⟩
  · have hstep : stepBlock st h0 (some d) = ⟨true, some h0, st.activationDelay⟩ := by
      unfold stepBlock
      simp [huntrig, hwit]
    rw [hstep]
    have hmon := stepBlocks_of_triggered ⟨true, some h0, st.activationDelay⟩ futureBlocks rfl
    rw [hmon]
    unfold leafAllowed eccDisabledAt
    simp [hneq, hh]
  · cases htr : st.triggered with
    | false =>
      have hstep : stepBlock st h0 (some d) = ⟨true, some h0, st.activationDelay⟩ := by
        unfold stepBlock
        simp [htr, hwit]
      rw [hstep]
      have hmon := stepBlocks_of_triggered ⟨true, some h0, st.activationDelay⟩ futureBlocks rfl
      rw [hmon]
      unfold leafAllowed eccDisabledAt
      simp [hneq, hh]
    | true =>
      have hstep : stepBlock st h0 (some d) = st := by
        unfold stepBlock
        simp [htr]
      rw [hstep, stepBlocks_of_triggered st futureBlocks htr]
      unfold leafAllowed eccDisabledAt
      rw [htr, hprevEq]
      have hh' : h ≥ hPrev + st.activationDelay := by omega
      simp [hneq, hh']

/-- Theorem (Unconditional PQC Availability):
    PQC leaves (`LEAF_VER_PQC`) are always allowed in every tripwire state and at every block height. -/
theorem pqc_leaf_always_allowed (st : TripwireState) (h : Nat) :
    leafAllowed st h LEAF_VER_PQC = true := by
  simp [leafAllowed]

/-- Theorem (P2MR No-Confiscation Guarantee):
    For ANY `ScriptTree` containing a `LEAF_VER_PQC` fallback leaf, in EVERY `TripwireState`
    (triggered or untriggered) and at EVERY block height `h`, there exists a valid BIP-360
    control block and leaf proof that passes BOTH `verifyMerkleProof` against `treeRoot t`
    AND `leafAllowed st h`. -/
theorem p2mr_no_confiscation (t : ScriptTree) (script : List UInt8)
    (hhas : treeHasLeaf LEAF_VER_PQC script t)
    (st : TripwireState) (h : Nat) :
    ∃ (cb : List UInt8) (ver : UInt8) (siblings : List (List UInt8)),
      decodeControlBlock cb = some (ver, siblings) ∧
      verifyMerkleProof ver script siblings (treeRoot t) = true ∧
      leafAllowed st h ver = true := by
  rcases merkleProof_complete t LEAF_VER_PQC script hhas with ⟨siblings, hlen, hver⟩
  have heven : (LEAF_VER_PQC &&& (1 : UInt8)) = (0 : UInt8) := by decide
  refine ⟨encodeControlBlock LEAF_VER_PQC siblings, LEAF_VER_PQC, siblings, ?_, hver, ?_⟩
  · exact decodeControlBlock_encodeControlBlock LEAF_VER_PQC siblings heven hlen
  · exact pqc_leaf_always_allowed st h

end Secp521r1.P2MR
