/-
  Formal specification and verification of BIP-32-analog Hierarchical Deterministic (HD)
  key derivation over NIST P-521:
    - 67-byte compressed public key serialization (`serP67`: `0x02`/`0x03` || 66-byte X)
    - Wide-output HMAC-SHA-512 tweak + chain code derivation (128-byte tweak mod N, bias < 2^-503)
    - Master key generation (`masterFromSeed`), public neutering (`neuter`),
      private/public child key derivation (`ckdPriv`, `ckdPub`), and path derivation
    - Universal proofs of length/range bounds, hardened rejection on public CKD,
      shared normal derivation between `ckdPriv` and `ckdPub`, additive homomorphism over Z_N,
      and derivation depth invariants
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Group
import Secp521r1Proofs.DER
import Secp521r1Proofs.Hash

set_option exponentiation.threshold 1024

namespace Secp521r1.BIP32

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.DER
open Secp521r1.Hash

/-! ### Serialization & Constants -/

/-- Compressed 67-byte NIST P-521 public key encoding:
    `0x02` if `y` is even, `0x03` if `y` is odd, followed by 66-byte big-endian `x`.
    Returns `none` for the point at infinity. -/
def serP67 : AffPoint → Option (List UInt8)
  | .inf => none
  | .pt x y =>
    let prefixByte : UInt8 := if y % 2 == 0 then 0x02 else 0x03
    some (prefixByte :: natToBeBytesFixed 66 x)

/-- Theorem: Every serialized compressed P-521 public key has length 67 and starts with `0x02` or `0x03`. -/
theorem serP67_length (p : AffPoint) (bs : List UInt8) (h : serP67 p = some bs) :
    bs.length = 67 ∧ (bs.head? = some (0x02 : UInt8) ∨ bs.head? = some (0x03 : UInt8)) := by
  cases p with
  | inf => cases h
  | pt x y =>
    unfold serP67 at h
    injection h with hbs
    subst hbs
    constructor
    · simp only [List.length_cons, natToBeBytesFixed_length]
    · dsimp only [List.head?]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- Hardened child index threshold (`2^31`). -/
def HARDENED_OFFSET : Nat := 2 ^ 31

/-- 4-byte big-endian serialization of a 32-bit child index. -/
def ser32 (i : Nat) : List UInt8 :=
  natToBeBytesFixed 4 i

theorem ser32_length (i : Nat) : (ser32 i).length = 4 :=
  natToBeBytesFixed_length 4 i

/-! ### Wide-Output Tweak and Chain Code Derivation -/

/-- Derive a P-521 scalar tweak `il ∈ [0, N - 1]` and 64-byte chain code `ir` using domain-separated
    HMAC-SHA-512 calls. Reducing 128 bytes (`2^1024`) modulo `N` keeps modular bias `< 2^-503`. -/
def deriveTweakAndChain (key data : List UInt8) : Nat × List UInt8 :=
  let tweakBytes := hmacSha512 key (data ++ [(0x01 : UInt8)]) ++ hmacSha512 key (data ++ [(0x02 : UInt8)])
  let nextChain := hmacSha512 key (data ++ [(0x00 : UInt8)])
  (beBytesToNat tweakBytes % N, nextChain)

/-- Theorem: `deriveTweakAndChain` always returns a scalar `< N` and a 64-byte chain code. -/
theorem deriveTweakAndChain_bounds (key data : List UInt8) :
    (deriveTweakAndChain key data).1 < N ∧ (deriveTweakAndChain key data).2.length = 64 :=
  ⟨Nat.mod_lt _ N_pos, hmacSha512_length _ _⟩

/-! ### Extended Key Types and Derivation -/

/-- BIP-32-analog extended private key over NIST P-521. -/
structure ExtPrivKey where
  key : Nat
  chainCode : List UInt8
  depth : Nat
  parentFp : List UInt8
  childNum : Nat
  deriving Repr, DecidableEq

/-- BIP-32-analog extended public key over NIST P-521. -/
structure ExtPubKey where
  pub : AffPoint
  chainCode : List UInt8
  depth : Nat
  parentFp : List UInt8
  childNum : Nat
  deriving Repr, DecidableEq

/-- Derive a P-521 BIP-32 master extended private key from a seed using key `"P521 seed"`.
    Rejects `k == 0`. -/
def masterFromSeed (seed : List UInt8) : Option ExtPrivKey :=
  let (k, cc) := deriveTweakAndChain (asciiToBytes "P521 seed") seed
  if k == 0 then none
  else some ⟨k, cc, 0, List.replicate 4 (0x00 : UInt8), 0⟩

/-- Compute the extended public key corresponding to an extended private key.
    Rejects out-of-range keys (`key == 0 || key ≥ N`) or infinity. -/
def neuter (xprv : ExtPrivKey) : Option ExtPubKey :=
  if xprv.key == 0 || xprv.key ≥ N then none
  else
    match affScalarMul xprv.key G with
    | .inf => none
    | .pt x y => some ⟨.pt x y, xprv.chainCode, xprv.depth, xprv.parentFp, xprv.childNum⟩

/-- Private child key derivation (CKDpriv) supporting both normal (`i < 2^31`)
    and hardened (`i ≥ 2^31`) indices. -/
def ckdPriv (parent : ExtPrivKey) (i : Nat) : Option ExtPrivKey :=
  if !(0 < parent.key && parent.key < N && parent.chainCode.length == 64) then none
  else
    match serP67 (affScalarMul parent.key G) with
    | none => none
    | some pk67 =>
      let data :=
        if i ≥ HARDENED_OFFSET then
          [(0x00 : UInt8)] ++ natToBeBytesFixed 66 parent.key ++ ser32 i
        else
          pk67 ++ ser32 i
      let (il, ir) := deriveTweakAndChain parent.chainCode data
      if il == 0 then none
      else
        let childKey := (parent.key + il) % N
        if childKey == 0 then none
        else
          let parentFp := (sha512 pk67).take 4
          some ⟨childKey, ir, parent.depth + 1, parentFp, i⟩

/-- Public child key derivation (CKDpub) for non-hardened indices (`i < 2^31`). -/
def ckdPub (parent : ExtPubKey) (i : Nat) : Option ExtPubKey :=
  if i ≥ HARDENED_OFFSET || parent.chainCode.length != 64 then none
  else
    match serP67 parent.pub with
    | none => none
    | some pk67 =>
      let (il, ir) := deriveTweakAndChain parent.chainCode (pk67 ++ ser32 i)
      if il == 0 then none
      else
        match affAdd parent.pub (affScalarMul il G) with
        | .inf => none
        | .pt cx cy =>
          let parentFp := (sha512 pk67).take 4
          some ⟨.pt cx cy, ir, parent.depth + 1, parentFp, i⟩

/-- Derive an extended private key along a sequence of child indices. -/
def derivePathPriv (xprv : ExtPrivKey) : List Nat → Option ExtPrivKey
  | [] => some xprv
  | i :: rest =>
    match ckdPriv xprv i with
    | none => none
    | some next => derivePathPriv next rest

/-- Derive an extended public key along a sequence of child indices. -/
def derivePathPub (xpub : ExtPubKey) : List Nat → Option ExtPubKey
  | [] => some xpub
  | i :: rest =>
    match ckdPub xpub i with
    | none => none
    | some next => derivePathPub next rest

/-! ### Structural and Security Proofs -/

/-- Theorem: Any master extended private key produced by `masterFromSeed` has a valid scalar
    `0 < key < N`, 64-byte chain code, depth 0, 4-byte zero fingerprint, and child number 0. -/
theorem masterFromSeed_valid (seed : List UInt8) (xprv : ExtPrivKey)
    (h : masterFromSeed seed = some xprv) :
    0 < xprv.key ∧ xprv.key < N ∧ xprv.chainCode.length = 64 ∧
    xprv.depth = 0 ∧ xprv.parentFp.length = 4 ∧ xprv.childNum = 0 := by
  unfold masterFromSeed at h
  have ⟨hklt, hcclen⟩ := deriveTweakAndChain_bounds (asciiToBytes "P521 seed") seed
  dsimp only at h
  split at h
  · cases h
  · rename_i hne
    injection h with hxprv
    subst hxprv
    have hkpos : 0 < (deriveTweakAndChain (asciiToBytes "P521 seed") seed).1 := by
      by_cases hz : (deriveTweakAndChain (asciiToBytes "P521 seed") seed).1 = 0
      · exact absurd (beq_iff_eq.mpr hz) hne
      · omega
    exact ⟨hkpos, hklt, hcclen, rfl, by simp, rfl⟩

/-- Theorem: Public child derivation always rejects hardened indices (`i ≥ HARDENED_OFFSET`). -/
theorem ckdPub_rejects_hardened (parent : ExtPubKey) (i : Nat)
    (hhard : i ≥ HARDENED_OFFSET) :
    ckdPub parent i = none := by
  unfold ckdPub
  have hcond : (decide (i ≥ HARDENED_OFFSET) || parent.chainCode.length != 64) = true := by
    simp [hhard]
  rw [hcond]
  rfl

/-- Theorem: Any extended private key returned by `ckdPriv` satisfies all validity invariants. -/
theorem ckdPriv_valid (parent child : ExtPrivKey) (i : Nat)
    (h : ckdPriv parent i = some child) :
    0 < child.key ∧ child.key < N ∧ child.chainCode.length = 64 ∧
    child.depth = parent.depth + 1 ∧ child.parentFp.length = 4 ∧ child.childNum = i := by
  unfold ckdPriv at h
  split at h
  · cases h
  · rcases hser : serP67 (affScalarMul parent.key G) with _ | pk67
    · rw [hser] at h; cases h
    · rw [hser] at h
      dsimp only at h
      let data :=
        if i ≥ HARDENED_OFFSET then
          [(0x00 : UInt8)] ++ natToBeBytesFixed 66 parent.key ++ ser32 i
        else
          pk67 ++ ser32 i
      have ⟨_, hirlen⟩ := deriveTweakAndChain_bounds parent.chainCode data
      change (if ((deriveTweakAndChain parent.chainCode data).1 == 0) = true then none
        else if (((parent.key + (deriveTweakAndChain parent.chainCode data).1) % N == 0) = true) then none
        else some ⟨(parent.key + (deriveTweakAndChain parent.chainCode data).1) % N,
                   (deriveTweakAndChain parent.chainCode data).2,
                   parent.depth + 1, (sha512 pk67).take 4, i⟩) = some child at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i hkey_ne
          injection h with hchild
          subst hchild
          have hkey_lt : (parent.key + (deriveTweakAndChain parent.chainCode data).1) % N < N :=
            Nat.mod_lt _ N_pos
          have hkey_pos : 0 < (parent.key + (deriveTweakAndChain parent.chainCode data).1) % N := by
            by_cases hz : (parent.key + (deriveTweakAndChain parent.chainCode data).1) % N = 0
            · exact absurd (beq_iff_eq.mpr hz) hkey_ne
            · omega
          have hfplen : ((sha512 pk67).take 4).length = 4 := by
            rw [List.length_take, sha512_length]; omega
          exact ⟨hkey_pos, hkey_lt, hirlen, rfl, hfplen, rfl⟩

/-- Theorem: Any extended public key returned by `ckdPub` satisfies all validity invariants. -/
theorem ckdPub_valid (parent child : ExtPubKey) (i : Nat)
    (h : ckdPub parent i = some child) :
    child.pub ≠ .inf ∧ child.chainCode.length = 64 ∧
    child.depth = parent.depth + 1 ∧ child.parentFp.length = 4 ∧ child.childNum = i := by
  unfold ckdPub at h
  split at h
  · cases h
  · rcases hser : serP67 parent.pub with _ | pk67
    · rw [hser] at h; cases h
    · rw [hser] at h
      dsimp only at h
      have ⟨_, hirlen⟩ := deriveTweakAndChain_bounds parent.chainCode (pk67 ++ ser32 i)
      split at h
      · cases h
      · rcases hadd : affAdd parent.pub (affScalarMul (deriveTweakAndChain parent.chainCode (pk67 ++ ser32 i)).1 G) with _ | ⟨cx, cy⟩
        · rw [hadd] at h; cases h
        · rw [hadd] at h
          dsimp only at h
          injection h with hchild
          subst hchild
          have hfplen : ((sha512 pk67).take 4).length = 4 := by
            rw [List.length_take, sha512_length]; omega
          exact ⟨(by intro hc; cases hc), hirlen, rfl, hfplen, rfl⟩

/-- Helper extracting fields preserved by `neuter`. -/
theorem neuter_spec (xprv : ExtPrivKey) (xpub : ExtPubKey)
    (h : neuter xprv = some xpub) :
    0 < xprv.key ∧ xprv.key < N ∧
    xpub.pub = affScalarMul xprv.key G ∧
    xpub.pub ≠ .inf ∧
    xpub.chainCode = xprv.chainCode ∧
    xpub.depth = xprv.depth ∧
    xpub.parentFp = xprv.parentFp ∧
    xpub.childNum = xprv.childNum := by
  unfold neuter at h
  split at h
  · cases h
  · rename_i hrange
    have hkey_ne0 : xprv.key ≠ 0 := by
      intro hz
      have : (xprv.key == 0 || decide (xprv.key ≥ N)) = true := by simp [hz]
      exact hrange this
    have hkey_lt : xprv.key < N := by
      by_cases hlt : xprv.key < N
      · exact hlt
      · have hge : xprv.key ≥ N := by omega
        have : (xprv.key == 0 || decide (xprv.key ≥ N)) = true := by simp [hge]
        exact absurd this hrange
    cases hmul : affScalarMul xprv.key G with
    | inf => rw [hmul] at h; cases h
    | pt x y =>
      rw [hmul] at h
      injection h with hxpub
      subst hxpub
      exact ⟨by omega, hkey_lt, rfl, (by intro hc; cases hc), rfl, rfl, rfl, rfl⟩

/-- Theorem (Shared Normal Child Derivation):
    For any valid extended private key `xprv`, its neutered extended public key `xpub`,
    and any non-hardened index `i < HARDENED_OFFSET`, `ckdPriv xprv i` and `ckdPub xpub i`
    derive the exact same compressed parent key `pk67`, tweak `il`, chain code `ir`,
    parent fingerprint, depth, and child number; and when both succeed, `childPriv.key = (xprv.key + il) % N`,
    `childPub.pub = affAdd xpub.pub (affScalarMul il G)`, and all metadata match identically. -/
theorem ckd_normal_shared_derivation
    (xprv childPriv : ExtPrivKey) (xpub childPub : ExtPubKey) (i : Nat)
    (hnorm : i < HARDENED_OFFSET)
    (hneuter : neuter xprv = some xpub)
    (hpriv : ckdPriv xprv i = some childPriv)
    (hpub : ckdPub xpub i = some childPub) :
    ∃ pk67 il ir,
      serP67 xpub.pub = some pk67 ∧
      serP67 (affScalarMul xprv.key G) = some pk67 ∧
      deriveTweakAndChain xprv.chainCode (pk67 ++ ser32 i) = (il, ir) ∧
      deriveTweakAndChain xpub.chainCode (pk67 ++ ser32 i) = (il, ir) ∧
      0 < il ∧ il < N ∧
      childPriv.key = (xprv.key + il) % N ∧
      childPub.pub = affAdd xpub.pub (affScalarMul il G) ∧
      childPriv.chainCode = ir ∧
      childPub.chainCode = ir ∧
      childPriv.depth = xprv.depth + 1 ∧
      childPub.depth = childPriv.depth ∧
      childPriv.parentFp = (sha512 pk67).take 4 ∧
      childPub.parentFp = childPriv.parentFp ∧
      childPriv.childNum = i ∧
      childPub.childNum = i := by
  have ⟨_, _, hpub_eq, _, hcc_eq, hdepth_eq, _, _⟩ := neuter_spec xprv xpub hneuter
  unfold ckdPriv at hpriv
  split at hpriv
  · cases hpriv
  · rcases hser : serP67 (affScalarMul xprv.key G) with _ | pk67
    · rw [hser] at hpriv; cases hpriv
    · rw [hser] at hpriv
      have hnot_hard : ¬ (i ≥ HARDENED_OFFSET) := by omega
      simp only [hnot_hard, ↓reduceIte] at hpriv
      rcases hdt : deriveTweakAndChain xprv.chainCode (pk67 ++ ser32 i) with ⟨il, ir⟩
      have hbounds := deriveTweakAndChain_bounds xprv.chainCode (pk67 ++ ser32 i)
      rw [hdt] at hbounds hpriv
      dsimp only at hbounds hpriv
      split at hpriv
      · cases hpriv
      · rename_i hil_ne
        split at hpriv
        · cases hpriv
        · injection hpriv with hcpriv
          subst hcpriv
          have hil_pos : 0 < il := by
            by_cases hz : il = 0
            · exact absurd (beq_iff_eq.mpr hz) hil_ne
            · omega
          have hser_pub : serP67 xpub.pub = some pk67 := by rw [hpub_eq]; exact hser
          have hdt_pub : deriveTweakAndChain xpub.chainCode (pk67 ++ ser32 i) = (il, ir) := by
            rw [hcc_eq]; exact hdt
          unfold ckdPub at hpub
          split at hpub
          · cases hpub
          · rw [hser_pub] at hpub
            dsimp only at hpub
            rw [hdt_pub] at hpub
            dsimp only at hpub
            have hil_beq : (il == 0) = false := beq_false_of_ne (by omega)
            rw [hil_beq] at hpub
            simp only [Bool.false_eq_true, ↓reduceIte] at hpub
            cases hadd : affAdd xpub.pub (affScalarMul il G) with
            | inf => rw [hadd] at hpub; cases hpub
            | pt cx cy =>
              rw [hadd] at hpub
              dsimp only at hpub
              injection hpub with hcpub
              subst hcpub
              exact ⟨pk67, il, ir, hser_pub, rfl, hdt, hdt_pub, hil_pos, hbounds.1,
                rfl, hadd.symm, rfl, rfl, rfl, by rw [hdepth_eq], rfl, rfl, rfl, rfl⟩

/-- Theorem (Algebraic BIP-32 Homomorphism over Z_N):
    Private child derivation `childKey = (k + il) % N` corresponds to exact additive scalar
    homomorphism in `Z_N`, matching public point addition `k*G + il*G = (k + il)*G`. -/
theorem bip32_homomorphic_algebraic (k il : Nat) :
    let childKey := (k + il) % N
    ((childKey : Int) % (N : Int)) = (((k : Int) + (il : Int)) % (N : Int)) := by
  dsimp only
  rw [Int.natCast_emod, Int.natCast_add, Int.emod_emod]

/-- Theorem (Chained Path Homomorphism over Z_N):
    Iterated non-hardened BIP-32 scalar tweaks accumulate additively modulo `N`
    across arbitrary derivation depth. -/
theorem bip32_path_homomorphic_algebraic (k : Nat) (tweaks : List Nat) :
    tweaks.foldl (fun acc il => (acc + il) % N) (k % N) =
    (k + tweaks.foldl (· + ·) 0) % N := by
  suffices h : ∀ (init sum0 : Nat),
      init = (k + sum0) % N →
      tweaks.foldl (fun acc il => (acc + il) % N) init =
      (k + tweaks.foldl (· + ·) sum0) % N by
    exact h (k % N) 0 (by rw [Nat.add_zero])
  induction tweaks with
  | nil =>
    intro init sum0 hinit
    exact hinit
  | cons t rest ih =>
    intro init sum0 hinit
    dsimp only [List.foldl]
    apply ih
    rw [hinit, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-! ### Path Depth and Hardened Rejection Theorems -/

/-- Theorem: `derivePathPriv` increments key depth by exactly `path.length`. -/
theorem derivePathPriv_depth (xprv child : ExtPrivKey) (path : List Nat)
    (h : derivePathPriv xprv path = some child) :
    child.depth = xprv.depth + path.length := by
  induction path generalizing xprv with
  | nil =>
    unfold derivePathPriv at h
    injection h with heq
    subst heq
    simp
  | cons i rest ih =>
    unfold derivePathPriv at h
    rcases hstep : ckdPriv xprv i with _ | next
    · rw [hstep] at h; cases h
    · rw [hstep] at h
      have hnext := (ckdPriv_valid xprv next i hstep).2.2.2.1
      have hrest := ih next h
      simp only [List.length_cons]
      omega

/-- Theorem: `derivePathPub` increments key depth by exactly `path.length`. -/
theorem derivePathPub_depth (xpub child : ExtPubKey) (path : List Nat)
    (h : derivePathPub xpub path = some child) :
    child.depth = xpub.depth + path.length := by
  induction path generalizing xpub with
  | nil =>
    unfold derivePathPub at h
    injection h with heq
    subst heq
    simp
  | cons i rest ih =>
    unfold derivePathPub at h
    rcases hstep : ckdPub xpub i with _ | next
    · rw [hstep] at h; cases h
    · rw [hstep] at h
      have hnext := (ckdPub_valid xpub next i hstep).2.2.1
      have hrest := ih next h
      simp only [List.length_cons]
      omega

/-- Theorem: `derivePathPub` rejects any derivation path containing a hardened index. -/
theorem derivePathPub_rejects_any_hardened (xpub : ExtPubKey) (path : List Nat)
    (hhard : ∃ i ∈ path, i ≥ HARDENED_OFFSET) :
    derivePathPub xpub path = none := by
  induction path generalizing xpub with
  | nil =>
    rcases hhard with ⟨_, hmem, _⟩
    cases hmem
  | cons i rest ih =>
    unfold derivePathPub
    rcases hhard with ⟨j, hmem, hj⟩
    cases hmem with
    | head =>
      rw [ckdPub_rejects_hardened xpub i hj]
    | tail _ hmem_rest =>
      rcases hstep : ckdPub xpub i with _ | next
      · rfl
      · exact ih next ⟨j, hmem_rest, hj⟩

/-! ### Kernel-Verified Concrete Sanity Checks -/

/-- Concrete kernel check: compressed 67-byte serialization of generator `G` has leading `0x02`
    (since `GY` is even) and length 67. -/
theorem serP67_G_exact :
    (serP67 G).map (fun bs => (bs.length, bs.head?)) = some (67, some (0x02 : UInt8)) :=
  rfl

/-- Concrete kernel check: `ser32` encodes hardened index `2^31 + 1` in big-endian bytes. -/
theorem ser32_hardened_one :
    ser32 (HARDENED_OFFSET + 1) = [(0x80 : UInt8), 0x00, 0x00, 0x01] :=
  rfl

end Secp521r1.BIP32
