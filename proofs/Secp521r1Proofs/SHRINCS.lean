/-
  Formal specification and verification of SHRINCS (Shrunken SPHINCS, matching the
  `SHRINCS/shrincs-bip` draft specification) and concatenated Hybrid SHRINCS + P-521
  PQC leaf verification:
    - Pinned SHA-256 / NIST Category 1 parameters (n = 16):
      * Stateless fallback (FIPS 205 SLH-DSA, q = 2^40): (h=45, d=5, h'=9, k=10, a=13, w=16), 5,777 bytes
      * Stateful primary path (FXMSS + WOTS+C, w=16, sum=240, max height 255): 548..4,619 bytes
      * Unified 48-byte public key: pk_seed (16) || sl_root (16) || sf_root (16)
    - Universal proofs:
      * Exact parameter bounds and disjointness of stateful vs stateless signature lengths
      * `base2b` output length and digit range bounds
      * WOTS-TW and WOTS+C chain composition and universal sign-then-verify completeness
      * WOTS+C constant-sum enforcement (sum = 240)
      * `shrincsVerify` length, header, and index validation guarantees
      * Injectivity of `shrincsSfLeafSelect` (UXMSS & BXMSS) and stateful leaf non-reuse invariant
      * Black-box concatenated Hybrid SHRINCS + P-521 PQC leaf soundness & Tripwire compatibility
-/

import Secp521r1Proofs.Field
import Secp521r1Proofs.Scalar
import Secp521r1Proofs.Group
import Secp521r1Proofs.DER
import Secp521r1Proofs.Hash
import Secp521r1Proofs.SHA256
import Secp521r1Proofs.P2MR

set_option exponentiation.threshold 1024

namespace Secp521r1.SHRINCS

open Secp521r1.Field
open Secp521r1.Scalar
open Secp521r1.Group
open Secp521r1.DER
open Secp521r1.Hash
open Secp521r1.SHA256
open Secp521r1.P2MR

/-! ### Part 1: SHRINCS Parameters & Derived Constants -/

def ceildiv (a b : Nat) : Nat := (a + b - 1) / b

def WOTS_C_CHAIN_BITS  : Nat := 4
def WOTS_TW_CHAIN_BITS : Nat := 4
def SPHX_LAYER_COUNT   : Nat := 5
def SPHX_XMSS_HEIGHT   : Nat := 9
def SPHX_FORS_HEIGHT   : Nat := 13
def SPHX_FORS_COUNT    : Nat := 10
def FXMSS_HEIGHT       : Nat := 255
def BXMSS_MAX_DEPTH    : Nat := 64
def FXMSS_INDEX_BITS   : Nat := 64

def WOTS_TW_CHAIN_COUNT1 : Nat := ceildiv 128 WOTS_TW_CHAIN_BITS
def WOTS_TW_CHECKSUM_MAX : Nat := WOTS_TW_CHAIN_COUNT1 * (2 ^ WOTS_TW_CHAIN_BITS - 1)
def WOTS_TW_CHAIN_COUNT2 : Nat := 3
def WOTS_TW_CHAIN_COUNT  : Nat := WOTS_TW_CHAIN_COUNT1 + WOTS_TW_CHAIN_COUNT2
def WOTS_TW_CHAINS_SIZE  : Nat := WOTS_TW_CHAIN_COUNT * 16

def WOTS_C_CHAIN_COUNT   : Nat := ceildiv 128 WOTS_C_CHAIN_BITS
def WOTS_C_CHAINS_SIZE   : Nat := WOTS_C_CHAIN_COUNT * 16
def WOTS_C_CONSTANT_SUM  : Nat :=
  ceildiv ((WOTS_C_CHAIN_COUNT - 1) * (2 ^ WOTS_C_CHAIN_BITS - 1) +
           2 ^ WOTS_C_CHAIN_BITS - 2 ^ (WOTS_C_CHAIN_BITS * WOTS_C_CHAIN_COUNT - 128)) 2

def SPHX_XMSS_SIGNATURE_SIZE      : Nat := WOTS_TW_CHAINS_SIZE + 16 * SPHX_XMSS_HEIGHT
def HYPERTREE_SIGNATURE_SIZE      : Nat := SPHX_LAYER_COUNT * SPHX_XMSS_SIGNATURE_SIZE
def FXMSS_SIGNATURE_SIZE_MIN      : Nat := 2 + WOTS_C_CHAINS_SIZE + 16
def FXMSS_SIGNATURE_SIZE_MAX      : Nat := 2 + WOTS_C_CHAINS_SIZE + 16 * FXMSS_HEIGHT
def SHRINCS_SF_SIGNATURE_SIZE_MIN : Nat := 1 + 16 + 1 + FXMSS_SIGNATURE_SIZE_MIN
def SHRINCS_SF_SIGNATURE_SIZE_MAX : Nat := 1 + 16 + 8 + FXMSS_SIGNATURE_SIZE_MAX
def FORS_DIGEST_SIZE              : Nat := ceildiv (SPHX_FORS_COUNT * SPHX_FORS_HEIGHT) 8
def FORS_SIGNATURE_SIZE           : Nat := 16 * SPHX_FORS_COUNT * (SPHX_FORS_HEIGHT + 1)
def SPHX_TREE_INDEX_BITS          : Nat := SPHX_XMSS_HEIGHT * (SPHX_LAYER_COUNT - 1)
def SPHX_DIGEST_TREE_INDEX_SIZE   : Nat := ceildiv SPHX_TREE_INDEX_BITS 8
def SPHX_DIGEST_LEAF_INDEX_SIZE   : Nat := ceildiv SPHX_XMSS_HEIGHT 8
def SPHX_DIGEST_PREFIX_SIZE       : Nat :=
  FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE + SPHX_DIGEST_LEAF_INDEX_SIZE
def SPHX_SIGNATURE_SIZE           : Nat := 16 + FORS_SIGNATURE_SIZE + HYPERTREE_SIGNATURE_SIZE
def SHRINCS_SL_SIGNATURE_SIZE     : Nat := 1 + SPHX_SIGNATURE_SIZE

def FXMSS_SHAPE_UNBALANCED : UInt8 := 0
def FXMSS_SHAPE_BALANCED   : UInt8 := 1

-- ADRS type flags
def SL_WOTS_TW_HASH : Nat := 0
def SL_WOTS_TW_PK   : Nat := 1
def SL_XMSS_TREE    : Nat := 2
def SL_FORS_TREE    : Nat := 3
def SL_FORS_ROOTS   : Nat := 4
def SL_WOTS_TW_PRF  : Nat := 5
def SL_FORS_PRF     : Nat := 6
def SF_WOTS_C_HASH  : Nat := 16
def SF_WOTS_C_PK    : Nat := 17
def SF_FXMSS_TREE   : Nat := 18
def SF_WOTS_C_PRF   : Nat := 21
def SF_WOTS_C_GRIND : Nat := 22

theorem wots_tw_counts_exact :
    WOTS_TW_CHAIN_COUNT1 = 32 ∧ WOTS_TW_CHECKSUM_MAX = 480 ∧
    WOTS_TW_CHAIN_COUNT2 = 3 ∧ WOTS_TW_CHAIN_COUNT = 35 ∧ WOTS_TW_CHAINS_SIZE = 560 := by
  decide

theorem wots_c_counts_exact :
    WOTS_C_CHAIN_COUNT = 32 ∧ WOTS_C_CHAINS_SIZE = 512 ∧ WOTS_C_CONSTANT_SUM = 240 := by
  decide

theorem shrincs_sizes_exact :
    SPHX_XMSS_SIGNATURE_SIZE = 704 ∧
    HYPERTREE_SIGNATURE_SIZE = 3520 ∧
    FORS_DIGEST_SIZE = 17 ∧
    FORS_SIGNATURE_SIZE = 2240 ∧
    SPHX_DIGEST_PREFIX_SIZE = 24 ∧
    SPHX_SIGNATURE_SIZE = 5776 ∧
    SHRINCS_SL_SIGNATURE_SIZE = 5777 ∧
    FXMSS_SIGNATURE_SIZE_MIN = 530 ∧
    FXMSS_SIGNATURE_SIZE_MAX = 4594 ∧
    SHRINCS_SF_SIGNATURE_SIZE_MIN = 548 ∧
    SHRINCS_SF_SIGNATURE_SIZE_MAX = 4619 := by
  decide

/-- Theorem: Stateful and stateless SHRINCS signatures are strictly disjoint in byte length. -/
theorem shrincs_sf_lt_sl : SHRINCS_SF_SIGNATURE_SIZE_MAX < SHRINCS_SL_SIGNATURE_SIZE := by
  decide

theorem bxmss_depth_le_index_bits : BXMSS_MAX_DEPTH ≤ FXMSS_INDEX_BITS := by
  decide

/-! ### Part 2: `base_2b` Bit-Group Extraction with Length & Range Proofs -/

private def refillBytes (arr : Array UInt8) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, j, bits, total => (j, bits, total)
  | n + 1, j, bits, total =>
    let b := match arr[j]? with | some v => v.toNat | none => 0
    refillBytes arr n (j + 1) (bits + 8) (total * 256 + b)

private theorem refillBytes_spec (arr : Array UInt8) :
    ∀ n j bits total, total < 2 ^ bits →
      let res := refillBytes arr n j bits total
      res.2.1 = bits + 8 * n ∧ res.2.2 < 2 ^ res.2.1
  | 0, j, bits, total, hlt => by
    simp [refillBytes, hlt]
  | n + 1, j, bits, total, hlt => by
    unfold refillBytes
    dsimp only
    have hb_lt : (match arr[j]? with | some v => v.toNat | none => 0) < 256 := by
      cases arr[j]? with
      | none => decide
      | some v => exact v.toNat_lt
    have hlt' : total * 256 + (match arr[j]? with | some v => v.toNat | none => 0) < 2 ^ (bits + 8) := by
      have hpow : 2 ^ (bits + 8) = 2 ^ bits * 256 := Nat.pow_add 2 bits 8
      rw [hpow]
      have : (total + 1) * 256 ≤ 2 ^ bits * 256 := Nat.mul_le_mul_right 256 hlt
      omega
    have ih := refillBytes_spec arr n (j + 1) (bits + 8) _ hlt'
    refine ⟨?_, ih.2⟩
    have := ih.1
    omega

private def base2bLoop (arr : Array UInt8) (b : Nat) : Nat → Nat → Nat → Nat → List Nat
  | 0, _, _, _ => []
  | out + 1, j, bits, total =>
    let need := ceildiv (if b > bits then b - bits else 0) 8
    let (j1, bits1, total1) := refillBytes arr need j bits total
    let bits2 := bits1 - b
    let digit := total1 / 2 ^ bits2
    let total2 := total1 % 2 ^ bits2
    digit :: base2bLoop arr b out j1 bits2 total2

/-- Exact match to `SHRINCS/shrincs-bip` `base_2b(x, b, out_len)`. -/
def base2b (x : List UInt8) (b outLen : Nat) : List Nat :=
  base2bLoop x.toArray b outLen 0 0 0

private theorem base2bLoop_length (arr : Array UInt8) (b : Nat) :
    ∀ out j bits total, (base2bLoop arr b out j bits total).length = out
  | 0, _, _, _ => rfl
  | out + 1, j, bits, total => by
    unfold base2bLoop
    dsimp only
    rw [List.length_cons, base2bLoop_length arr b out]

theorem base2b_length (x : List UInt8) (b outLen : Nat) :
    (base2b x b outLen).length = outLen :=
  base2bLoop_length x.toArray b outLen 0 0 0

private theorem base2bLoop_lt (arr : Array UInt8) (b : Nat) :
    ∀ out j bits total, total < 2 ^ bits →
      ∀ d ∈ base2bLoop arr b out j bits total, d < 2 ^ b
  | 0, _, _, _, _, _, hd => by cases hd
  | out + 1, j, bits, total, hlt, d, hd => by
    unfold base2bLoop at hd
    dsimp only at hd
    let need := ceildiv (if b > bits then b - bits else 0) 8
    have hneed : b ≤ bits + 8 * need := by
      dsimp only [need, ceildiv]
      split <;> omega
    have href := refillBytes_spec arr need j bits total hlt
    let res := refillBytes arr need j bits total
    have hge : b ≤ res.2.1 := by dsimp only [res]; have := href.1; omega
    have hres_lt : res.2.2 < 2 ^ res.2.1 := href.2
    have hdigit_lt : res.2.2 / 2 ^ (res.2.1 - b) < 2 ^ b := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      have hpow : 2 ^ b * 2 ^ (res.2.1 - b) = 2 ^ res.2.1 := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]
      exact hres_lt
    have hrem_lt : res.2.2 % 2 ^ (res.2.1 - b) < 2 ^ (res.2.1 - b) :=
      Nat.mod_lt _ (Nat.two_pow_pos _)
    rw [List.mem_cons] at hd
    rcases hd with rfl | htail
    · exact hdigit_lt
    · exact base2bLoop_lt arr b out res.1 (res.2.1 - b) (res.2.2 % 2 ^ (res.2.1 - b)) hrem_lt d htail

theorem base2b_lt (x : List UInt8) (b outLen : Nat) :
    ∀ d ∈ base2b x b outLen, d < 2 ^ b :=
  base2bLoop_lt x.toArray b outLen 0 0 0 (by decide)

def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

private def sliceBytes (bs : List UInt8) (start len : Nat) : List UInt8 :=
  (bs.drop start).take len

private theorem sliceBytes_length {bs : List UInt8} {start len : Nat}
    (h : start + len ≤ bs.length) : (sliceBytes bs start len).length = len := by
  unfold sliceBytes
  rw [List.length_take, List.length_drop]
  omega

/-! ### Part 3: Compressed 22-Byte ADRS & Tweaked SHA-256 Functions -/

/-- 22-byte compressed SHRINCS address encoding:
    `height (1B) || index (8B) || type (1B) || word1 (4B) || word2 (4B) || word3 (4B)`. -/
def packAdrs (height index adrsType w1 w2 w3 : Nat) : List UInt8 :=
  natToBeBytesFixed 1 height ++
  natToBeBytesFixed 8 index ++
  natToBeBytesFixed 1 adrsType ++
  natToBeBytesFixed 4 w1 ++
  natToBeBytesFixed 4 w2 ++
  natToBeBytesFixed 4 w3

theorem packAdrs_length (height index adrsType w1 w2 w3 : Nat) :
    (packAdrs height index adrsType w1 w2 w3).length = 22 := by
  unfold packAdrs
  simp only [List.length_append, natToBeBytesFixed_length]

def adrsWotsTwHash (layer : Nat) (treeAddr : Nat) (kpIdx chainIdx hashIdx : Nat) : List UInt8 :=
  packAdrs layer treeAddr SL_WOTS_TW_HASH kpIdx chainIdx hashIdx

def adrsWotsTwPrf (layer : Nat) (treeAddr : Nat) (kpIdx chainIdx : Nat) : List UInt8 :=
  packAdrs layer treeAddr SL_WOTS_TW_PRF kpIdx chainIdx 0

def adrsWotsTwPk (layer : Nat) (treeAddr : Nat) (kpIdx : Nat) : List UInt8 :=
  packAdrs layer treeAddr SL_WOTS_TW_PK kpIdx 0 0

def adrsXmssTree (layer : Nat) (treeAddr : Nat) (treeH treeI : Nat) : List UInt8 :=
  packAdrs layer treeAddr SL_XMSS_TREE 0 treeH treeI

def adrsForsTree (layer : Nat) (treeAddr : Nat) (kpIdx treeH treeI : Nat) : List UInt8 :=
  packAdrs layer treeAddr SL_FORS_TREE kpIdx treeH treeI

def adrsForsRoots (layer : Nat) (treeAddr : Nat) (kpIdx : Nat) : List UInt8 :=
  packAdrs layer treeAddr SL_FORS_ROOTS kpIdx 0 0

def adrsForsPrf (layer : Nat) (treeAddr : Nat) (kpIdx treeI : Nat) : List UInt8 :=
  packAdrs layer treeAddr SL_FORS_PRF kpIdx 0 treeI

def adrsWotsCHash (nodeH nodeI chainIdx hashIdx : Nat) : List UInt8 :=
  packAdrs nodeH nodeI SF_WOTS_C_HASH 0 chainIdx hashIdx

def adrsWotsCPrf (nodeH nodeI : Nat) (treeBalanced : Bool) (treeDepth chainIdx : Nat) : List UInt8 :=
  let w1 := (if treeBalanced then 1 else 0) * 2 ^ 24 + treeDepth * 2 ^ 16
  packAdrs nodeH nodeI SF_WOTS_C_PRF w1 chainIdx 0

def adrsWotsCPk (nodeH nodeI : Nat) : List UInt8 :=
  packAdrs nodeH nodeI SF_WOTS_C_PK 0 0 0

def adrsWotsCGrindPrefix (nodeH nodeI : Nat) : List UInt8 :=
  natToBeBytesFixed 1 nodeH ++ natToBeBytesFixed 8 nodeI ++ natToBeBytesFixed 1 SF_WOTS_C_GRIND

def adrsFxmssTree (nodeH nodeI : Nat) : List UInt8 :=
  packAdrs nodeH nodeI SF_FXMSS_TREE 0 0 0

private def zeros48 : List UInt8 := List.replicate 48 (0 : UInt8)
private def zeros8  : List UInt8 := List.replicate 8 (0 : UInt8)
private def zeros4  : List UInt8 := List.replicate 4 (0 : UInt8)
private def ff48    : List UInt8 := List.replicate 48 (0xff : UInt8)

/-- Truncated 16-byte tweaked SHA-256 used for `T_sl`, `T_sf`, `T_k`, `F`, `H`, and `PRF`. -/
def tweakHash (pkSeed adrs payload : List UInt8) : List UInt8 :=
  (sha256 (pkSeed ++ zeros48 ++ adrs ++ payload)).take 16

theorem tweakHash_length (pkSeed adrs payload : List UInt8) :
    (tweakHash pkSeed adrs payload).length = 16 := by
  unfold tweakHash
  rw [List.length_take, sha256_length]
  decide

def T_sl (pkSeed adrs ml : List UInt8) : List UInt8 := tweakHash pkSeed adrs ml
def T_sf (pkSeed adrs ml : List UInt8) : List UInt8 := tweakHash pkSeed adrs ml
def T_k  (pkSeed adrs mk : List UInt8) : List UInt8 := tweakHash pkSeed adrs mk
def F_hash (pkSeed adrs m1 : List UInt8) : List UInt8 := tweakHash pkSeed adrs m1
def H_hash (pkSeed adrs m2 : List UInt8) : List UInt8 := tweakHash pkSeed adrs m2
def PRF_hash (pkSeed skSeed adrs : List UInt8) : List UInt8 := tweakHash pkSeed adrs skSeed

def H_grind (pkSeed : List UInt8) (nodeH nodeI : Nat) (digest : List UInt8) (ctr : Nat) : List UInt8 :=
  (sha256 (pkSeed ++ zeros48 ++ adrsWotsCGrindPrefix nodeH nodeI ++ digest ++ zeros8 ++ natToBeBytesFixed 2 ctr)).take 16

theorem H_grind_length (pkSeed : List UInt8) (nodeH nodeI : Nat) (digest : List UInt8) (ctr : Nat) :
    (H_grind pkSeed nodeH nodeI digest ctr).length = 16 := by
  unfold H_grind
  rw [List.length_take, sha256_length]
  decide

def H_msg_sl (r pkSeed slRoot msg : List UInt8) : List UInt8 :=
  sha256 (r ++ pkSeed ++ sha256 (r ++ pkSeed ++ slRoot ++ msg) ++ zeros4)

theorem H_msg_sl_length (r pkSeed slRoot msg : List UInt8) :
    (H_msg_sl r pkSeed slRoot msg).length = 32 :=
  sha256_length _

def H_msg_sf (r pkSeed sfRoot : List UInt8) (leafH leafI : Nat) (msg : List UInt8) : List UInt8 :=
  let leaf := natToBeBytesFixed 1 leafH ++ natToBeBytesFixed 8 leafI
  sha256 (r ++ pkSeed ++ sha256 (r ++ pkSeed ++ sfRoot ++ leaf ++ msg) ++ leaf)

theorem H_msg_sf_length (r pkSeed sfRoot : List UInt8) (leafH leafI : Nat) (msg : List UInt8) :
    (H_msg_sf r pkSeed sfRoot leafH leafI msg).length = 32 :=
  sha256_length _

def PRF_msg_sl (skPrf optRand msg : List UInt8) : List UInt8 :=
  (hmacSha256 skPrf (optRand ++ msg)).take 16

def PRF_msg_sf (skPrf pkSeed : List UInt8) (leafH leafI : Nat) (msg : List UInt8) : List UInt8 :=
  let leaf := natToBeBytesFixed 1 leafH ++ natToBeBytesFixed 8 leafI
  (hmacSha256 (skPrf ++ ff48) (pkSeed ++ leaf ++ msg)).take 16

theorem PRF_msg_sl_length (skPrf optRand msg : List UInt8) :
    (PRF_msg_sl skPrf optRand msg).length = 16 := by
  unfold PRF_msg_sl; rw [List.length_take, hmacSha256_length]; decide

theorem PRF_msg_sf_length (skPrf pkSeed : List UInt8) (leafH leafI : Nat) (msg : List UInt8) :
    (PRF_msg_sf skPrf pkSeed leafH leafI msg).length = 16 := by
  unfold PRF_msg_sf; rw [List.length_take, hmacSha256_length]; decide

/-! ### Part 4: Generic Winternitz Chain Composition, WOTS-TW, and WOTS+C -/

/-- Generic Winternitz hash chain iteration: applies `step (start + k)` for `k = 0 .. steps - 1`. -/
def chainIter (step : Nat → List UInt8 → List UInt8) (node : List UInt8) (start : Nat) :
    Nat → List UInt8
  | 0 => node
  | steps + 1 => chainIter step (step start node) (start + 1) steps

/-- Theorem: Iterating `a` steps from `start` then `b` steps from `start + a` equals `a + b` steps. -/
theorem chainIter_add (step : Nat → List UInt8 → List UInt8) :
    ∀ (a b start : Nat) (node : List UInt8),
      chainIter step (chainIter step node start a) (start + a) b =
      chainIter step node start (a + b)
  | 0, b, start, node => by simp [chainIter]
  | a + 1, b, start, node => by
    simp only [chainIter, Nat.succ_add]
    have h := chainIter_add step a b (start + 1) (step start node)
    have hidx : start + 1 + a = start + (a + 1) := by omega
    rw [hidx] at h
    exact h

def wotsTwChainIter (node : List UInt8) (start stop : Nat) (pkSeed : List UInt8)
    (layer treeAddr kpIdx chainIdx : Nat) : List UInt8 :=
  chainIter (fun j cur => F_hash pkSeed (adrsWotsTwHash layer treeAddr kpIdx chainIdx j) cur)
    node start (stop - start)

theorem wotsTwChainIter_compose (node pkSeed : List UInt8) (start mid stop : Nat)
    (layer treeAddr kpIdx chainIdx : Nat) (h1 : start ≤ mid) (h2 : mid ≤ stop) :
    wotsTwChainIter (wotsTwChainIter node start mid pkSeed layer treeAddr kpIdx chainIdx)
      mid stop pkSeed layer treeAddr kpIdx chainIdx =
    wotsTwChainIter node start stop pkSeed layer treeAddr kpIdx chainIdx := by
  unfold wotsTwChainIter
  have hc := chainIter_add
    (fun j cur => F_hash pkSeed (adrsWotsTwHash layer treeAddr kpIdx chainIdx j) cur)
    (mid - start) (stop - mid) start node
  have hm : start + (mid - start) = mid := by omega
  have hs : (mid - start) + (stop - mid) = stop - start := by omega
  rw [hm, hs] at hc
  exact hc

def wotsCChainIter (node : List UInt8) (start stop : Nat) (pkSeed : List UInt8)
    (nodeH nodeI chainIdx : Nat) : List UInt8 :=
  chainIter (fun j cur => F_hash pkSeed (adrsWotsCHash nodeH nodeI chainIdx j) cur)
    node start (stop - start)

theorem wotsCChainIter_compose (node pkSeed : List UInt8) (start mid stop : Nat)
    (nodeH nodeI chainIdx : Nat) (h1 : start ≤ mid) (h2 : mid ≤ stop) :
    wotsCChainIter (wotsCChainIter node start mid pkSeed nodeH nodeI chainIdx)
      mid stop pkSeed nodeH nodeI chainIdx =
    wotsCChainIter node start stop pkSeed nodeH nodeI chainIdx := by
  unfold wotsCChainIter
  have hc := chainIter_add
    (fun j cur => F_hash pkSeed (adrsWotsCHash nodeH nodeI chainIdx j) cur)
    (mid - start) (stop - mid) start node
  have hm : start + (mid - start) = mid := by omega
  have hs : (mid - start) + (stop - mid) = stop - start := by omega
  rw [hm, hs] at hc
  exact hc

/-- Exact match to `wots_tw_message_to_indexes`: 32 nibble digits + 3 checksum nibbles = 35 digits. -/
def wotsTwMsgToIndexes (msg : List UInt8) : List Nat :=
  let msgIdx := base2b msg WOTS_TW_CHAIN_BITS WOTS_TW_CHAIN_COUNT1
  let csum := WOTS_TW_CHECKSUM_MAX - listSum msgIdx
  let c2 := (csum / 256) % 16
  let c1 := (csum / 16) % 16
  let c0 := csum % 16
  msgIdx ++ [c2, c1, c0]

theorem wotsTwMsgToIndexes_length (msg : List UInt8) :
    (wotsTwMsgToIndexes msg).length = WOTS_TW_CHAIN_COUNT := by
  unfold wotsTwMsgToIndexes
  dsimp only
  rw [List.length_append, base2b_length]
  simp only [List.length_cons, List.length_nil]
  decide

theorem wotsTwMsgToIndexes_lt_16 (msg : List UInt8) :
    ∀ d ∈ wotsTwMsgToIndexes msg, d < 16 := by
  unfold wotsTwMsgToIndexes
  dsimp only
  intro d hd
  rw [List.mem_append] at hd
  rcases hd with h1 | h2
  · exact base2b_lt msg WOTS_TW_CHAIN_BITS WOTS_TW_CHAIN_COUNT1 d h1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with h2 | h2 | h2
    · rw [h2]; exact Nat.mod_lt _ (by decide)
    · rw [h2]; exact Nat.mod_lt _ (by decide)
    · rw [h2]; exact Nat.mod_lt _ (by decide)

private def wotsTwPkChunks (skSeed pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) :
    List (List UInt8) :=
  (List.range WOTS_TW_CHAIN_COUNT).map fun i =>
    let sk := PRF_hash pkSeed skSeed (adrsWotsTwPrf layer treeAddr kpIdx i)
    wotsTwChainIter sk 0 15 pkSeed layer treeAddr kpIdx i

def wotsTwPubkeyGen (skSeed pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) : List UInt8 :=
  T_sl pkSeed (adrsWotsTwPk layer treeAddr kpIdx) (wotsTwPkChunks skSeed pkSeed layer treeAddr kpIdx).flatten

private def wotsTwSignChunks (msg skSeed pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) :
    List (List UInt8) :=
  let idxs := (wotsTwMsgToIndexes msg).toArray
  (List.range WOTS_TW_CHAIN_COUNT).map fun i =>
    let sk := PRF_hash pkSeed skSeed (adrsWotsTwPrf layer treeAddr kpIdx i)
    let d := idxs[i]?.getD 0
    wotsTwChainIter sk 0 d pkSeed layer treeAddr kpIdx i

def wotsTwSign (msg skSeed pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) : List UInt8 :=
  (wotsTwSignChunks msg skSeed pkSeed layer treeAddr kpIdx).flatten

def wotsTwPubkeyFromSig (sig msg pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) : List UInt8 :=
  let idxs := (wotsTwMsgToIndexes msg).toArray
  let chunks := (List.range WOTS_TW_CHAIN_COUNT).map fun i =>
    let s := sliceBytes sig (i * 16) 16
    let d := idxs[i]?.getD 0
    wotsTwChainIter s d 15 pkSeed layer treeAddr kpIdx i
  T_sl pkSeed (adrsWotsTwPk layer treeAddr kpIdx) chunks.flatten

private theorem chainIter_length_16 (step : Nat → List UInt8 → List UInt8)
    (hstep : ∀ j x, (step j x).length = 16) :
    ∀ steps start node, node.length = 16 → (chainIter step node start steps).length = 16
  | 0, _, _, hn => hn
  | steps + 1, start, node, _ => chainIter_length_16 step hstep steps (start + 1) _ (hstep start node)

private theorem wotsTwChainIter_length (node pkSeed : List UInt8) (start stop layer treeAddr kpIdx chainIdx : Nat)
    (hn : node.length = 16) :
    (wotsTwChainIter node start stop pkSeed layer treeAddr kpIdx chainIdx).length = 16 :=
  chainIter_length_16 _ (fun _ _ => tweakHash_length _ _ _) _ _ _ hn

private theorem wotsCChainIter_length (node pkSeed : List UInt8) (start stop nodeH nodeI chainIdx : Nat)
    (hn : node.length = 16) :
    (wotsCChainIter node start stop pkSeed nodeH nodeI chainIdx).length = 16 :=
  chainIter_length_16 _ (fun _ _ => tweakHash_length _ _ _) _ _ _ hn

private theorem sliceBytes_flatten_fixed :
    ∀ (chunks : List (List UInt8)) (k : Nat) (i : Nat),
      (∀ c ∈ chunks, c.length = k) →
      i < chunks.length →
      sliceBytes chunks.flatten (i * k) k = chunks[i]!
  | [], _, _, _, hi => by cases hi
  | c :: rest, k, 0, hlen, _ => by
    unfold sliceBytes
    have hc : c.length = k := hlen c (List.mem_cons_self ..)
    simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons]
    rw [List.take_append_of_le_length (by omega), ← hc, List.take_length]
    rfl
  | c :: rest, k, i + 1, hlen, hi => by
    unfold sliceBytes
    have hc : c.length = k := hlen c (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, x.length = k := fun x hx => hlen x (List.mem_cons_of_mem c hx)
    have hi' : i < rest.length := by simp only [List.length_cons] at hi; omega
    simp only [List.flatten_cons]
    have hmul : (i + 1) * k = c.length + i * k := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm, hc]
    rw [hmul, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
    have hsub : c.length + i * k - c.length = i * k := by omega
    rw [hsub]
    have ih := sliceBytes_flatten_fixed rest k i hrest hi'
    unfold sliceBytes at ih
    rw [ih]
    rfl

private theorem list_getElem_toArray_lt {xs : List Nat} {i : Nat} (hi : i < xs.length)
    (hlt : ∀ d ∈ xs, d < 16) : xs.toArray[i]?.getD 0 < 16 := by
  have hiA : i < xs.toArray.size := by simpa using hi
  rw [Array.getElem?_eq_getElem hiA]
  dsimp only [Option.getD]
  exact hlt xs[i] (List.getElem_mem hi)

/-- Theorem (Universal WOTS-TW Completeness): For ANY message, seed, and hypertree position,
    recovering the WOTS-TW public key from `wotsTwSign` produces the exact `wotsTwPubkeyGen` root. -/
theorem wotsTw_pubkey_from_sign (msg skSeed pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) :
    wotsTwPubkeyFromSig (wotsTwSign msg skSeed pkSeed layer treeAddr kpIdx)
      msg pkSeed layer treeAddr kpIdx =
    wotsTwPubkeyGen skSeed pkSeed layer treeAddr kpIdx := by
  unfold wotsTwPubkeyFromSig wotsTwSign wotsTwPubkeyGen wotsTwPkChunks
  dsimp only
  congr 1
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have hchunks_len : ∀ c ∈ wotsTwSignChunks msg skSeed pkSeed layer treeAddr kpIdx, c.length = 16 := by
    intro c hc
    unfold wotsTwSignChunks at hc
    rw [List.mem_map] at hc
    rcases hc with ⟨j, _, rfl⟩
    exact wotsTwChainIter_length _ _ _ _ _ _ _ _ (tweakHash_length _ _ _)
  have hlen_chunks : (wotsTwSignChunks msg skSeed pkSeed layer treeAddr kpIdx).length = WOTS_TW_CHAIN_COUNT := by
    unfold wotsTwSignChunks; simp
  have hslice := sliceBytes_flatten_fixed (wotsTwSignChunks msg skSeed pkSeed layer treeAddr kpIdx) 16 i
    hchunks_len (by omega)
  rw [hslice]
  have hi_idx : i < (wotsTwMsgToIndexes msg).length := by rw [wotsTwMsgToIndexes_length]; exact hi
  have hd_lt : (wotsTwMsgToIndexes msg).toArray[i]?.getD 0 ≤ 15 := by
    have := list_getElem_toArray_lt hi_idx (wotsTwMsgToIndexes_lt_16 msg)
    omega
  have hget : (wotsTwSignChunks msg skSeed pkSeed layer treeAddr kpIdx)[i]! =
      wotsTwChainIter (PRF_hash pkSeed skSeed (adrsWotsTwPrf layer treeAddr kpIdx i))
        0 ((wotsTwMsgToIndexes msg).toArray[i]?.getD 0) pkSeed layer treeAddr kpIdx i := by
    unfold wotsTwSignChunks
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [hget]
  exact wotsTwChainIter_compose _ _ 0 _ 15 _ _ _ _ (Nat.zero_le _) hd_lt

/-- WOTS+C digest mapping and constant-sum verification (`sum = 240`). -/
def wotsCMapDigest (pkSeed msgDigest : List UInt8) (nodeH nodeI ctr : Nat) : Option (List Nat) :=
  let hashed := H_grind pkSeed nodeH nodeI msgDigest ctr
  let idxs := base2b hashed WOTS_C_CHAIN_BITS WOTS_C_CHAIN_COUNT
  if listSum idxs == WOTS_C_CONSTANT_SUM then some idxs else none

/-- Theorem: Any index list accepted by `wotsCMapDigest` has length 32, digit sum 240,
    and every digit `< 16`. -/
theorem wotsCMapDigest_spec (pkSeed msgDigest : List UInt8) (nodeH nodeI ctr : Nat)
    (idxs : List Nat) (h : wotsCMapDigest pkSeed msgDigest nodeH nodeI ctr = some idxs) :
    idxs.length = WOTS_C_CHAIN_COUNT ∧ listSum idxs = WOTS_C_CONSTANT_SUM ∧ ∀ d ∈ idxs, d < 16 := by
  unfold wotsCMapDigest at h
  dsimp only at h
  split at h
  · rename_i hsum
    injection h with heq
    subst heq
    exact ⟨base2b_length _ _ _, beq_iff_eq.mp hsum, base2b_lt _ _ _⟩
  · cases h

private def wotsCGrindLoop (pkSeed msgDigest : List UInt8) (nodeH nodeI : Nat) :
    Nat → Nat → Option (Nat × List Nat)
  | 0, _ => none
  | fuel + 1, ctr =>
    match wotsCMapDigest pkSeed msgDigest nodeH nodeI ctr with
    | some idxs => some (ctr, idxs)
    | none => wotsCGrindLoop pkSeed msgDigest nodeH nodeI fuel (ctr + 1)

def wotsCGrind (pkSeed msgDigest : List UInt8) (nodeH nodeI : Nat) : Option (Nat × List Nat) :=
  wotsCGrindLoop pkSeed msgDigest nodeH nodeI 65536 0

private theorem wotsCGrindLoop_sound (pkSeed msgDigest : List UInt8) (nodeH nodeI : Nat) :
    ∀ fuel start ctr idxs,
      wotsCGrindLoop pkSeed msgDigest nodeH nodeI fuel start = some (ctr, idxs) →
      ctr < start + fuel ∧ wotsCMapDigest pkSeed msgDigest nodeH nodeI ctr = some idxs
  | 0, _, _, _, h => by cases h
  | fuel + 1, start, ctr, idxs, h => by
    unfold wotsCGrindLoop at h
    cases hmap : wotsCMapDigest pkSeed msgDigest nodeH nodeI start with
    | some idxs0 =>
      rw [hmap] at h
      injection h with hp
      injection hp with hc hi
      subst hc hi
      exact ⟨by omega, hmap⟩
    | none =>
      rw [hmap] at h
      have ⟨hlt, hm⟩ := wotsCGrindLoop_sound pkSeed msgDigest nodeH nodeI fuel (start + 1) ctr idxs h
      exact ⟨by omega, hm⟩

theorem wotsCGrind_sound (pkSeed msgDigest : List UInt8) (nodeH nodeI ctr : Nat) (idxs : List Nat)
    (h : wotsCGrind pkSeed msgDigest nodeH nodeI = some (ctr, idxs)) :
    ctr < 65536 ∧ wotsCMapDigest pkSeed msgDigest nodeH nodeI ctr = some idxs := by
  have ⟨hlt, hm⟩ := wotsCGrindLoop_sound pkSeed msgDigest nodeH nodeI 65536 0 ctr idxs h
  exact ⟨by omega, hm⟩

private def wotsCPkChunks (skSeed pkSeed : List UInt8) (nodeH nodeI : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) : List (List UInt8) :=
  (List.range WOTS_C_CHAIN_COUNT).map fun i =>
    let sk := PRF_hash pkSeed skSeed (adrsWotsCPrf nodeH nodeI treeBalanced treeDepth i)
    wotsCChainIter sk 0 15 pkSeed nodeH nodeI i

def wotsCPubkeyGen (skSeed pkSeed : List UInt8) (nodeH nodeI : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) : List UInt8 :=
  T_sf pkSeed (adrsWotsCPk nodeH nodeI)
    (wotsCPkChunks skSeed pkSeed nodeH nodeI treeBalanced treeDepth).flatten

private def wotsCSignChunks (idxs : List Nat) (skSeed pkSeed : List UInt8) (nodeH nodeI : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) : List (List UInt8) :=
  let arr := idxs.toArray
  (List.range WOTS_C_CHAIN_COUNT).map fun i =>
    let sk := PRF_hash pkSeed skSeed (adrsWotsCPrf nodeH nodeI treeBalanced treeDepth i)
    let d := arr[i]?.getD 0
    wotsCChainIter sk 0 d pkSeed nodeH nodeI i

def wotsCSign (msgDigest skSeed pkSeed : List UInt8) (nodeH nodeI : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) : Option (List UInt8) :=
  match wotsCGrind pkSeed msgDigest nodeH nodeI with
  | none => none
  | some (ctr, idxs) =>
    some (natToBeBytesFixed 2 ctr ++
      (wotsCSignChunks idxs skSeed pkSeed nodeH nodeI treeBalanced treeDepth).flatten)

def wotsCPubkeyFromSig (sig msgDigest pkSeed : List UInt8) (nodeH nodeI : Nat) :
    Option (List UInt8) :=
  let ctr := beBytesToNat (sliceBytes sig 0 2)
  match wotsCMapDigest pkSeed msgDigest nodeH nodeI ctr with
  | none => none
  | some idxs =>
    let arr := idxs.toArray
    let chunks := (List.range WOTS_C_CHAIN_COUNT).map fun i =>
      let s := sliceBytes sig (2 + i * 16) 16
      let d := arr[i]?.getD 0
      wotsCChainIter s d 15 pkSeed nodeH nodeI i
    some (T_sf pkSeed (adrsWotsCPk nodeH nodeI) chunks.flatten)

private theorem beBytesToNat_natToBeBytesFixed_2 (ctr : Nat) (h : ctr < 65536) :
    beBytesToNat (natToBeBytesFixed 2 ctr) = ctr := by
  simp only [natToBeBytesFixed, List.nil_append, beBytesToNat_append, beBytesToNat_singleton,
             List.length_singleton, Nat.pow_one]
  have h1 : (UInt8.ofNat (ctr / 256 % 256)).toNat = ctr / 256 := by
    simp [UInt8.toNat_ofNat']; omega
  have h2 : (UInt8.ofNat (ctr % 256)).toNat = ctr % 256 := by
    simp [UInt8.toNat_ofNat']
  rw [h1, h2]
  omega

private theorem sliceBytes_prefix_2 (pref body : List UInt8) (hp : pref.length = 2) :
    sliceBytes (pref ++ body) 0 2 = pref := by
  unfold sliceBytes
  simp only [List.drop_zero]
  rw [List.take_append_of_le_length (by omega), ← hp, List.take_length]

private theorem sliceBytes_drop_prefix_2 (pref body : List UInt8) (hp : pref.length = 2) (k len : Nat) :
    sliceBytes (pref ++ body) (2 + k) len = sliceBytes body k len := by
  unfold sliceBytes
  rw [← hp, List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append]
  have hsub : pref.length + k - pref.length = k := by omega
  rw [hsub]

/-- Theorem (Universal WOTS+C Completeness): Whenever `wotsCSign` produces a signature,
    `wotsCPubkeyFromSig` recovers the exact `wotsCPubkeyGen` root. -/
theorem wotsC_pubkey_from_sign (msgDigest skSeed pkSeed : List UInt8) (nodeH nodeI : Nat)
    (treeBalanced : Bool) (treeDepth : Nat) (sig : List UInt8)
    (hsig : wotsCSign msgDigest skSeed pkSeed nodeH nodeI treeBalanced treeDepth = some sig) :
    wotsCPubkeyFromSig sig msgDigest pkSeed nodeH nodeI =
    some (wotsCPubkeyGen skSeed pkSeed nodeH nodeI treeBalanced treeDepth) := by
  unfold wotsCSign at hsig
  cases hg : wotsCGrind pkSeed msgDigest nodeH nodeI with
  | none => rw [hg] at hsig; cases hsig
  | some pair =>
    rcases pair with ⟨ctr, idxs⟩
    rw [hg] at hsig
    have hs : natToBeBytesFixed 2 ctr ++
        (wotsCSignChunks idxs skSeed pkSeed nodeH nodeI treeBalanced treeDepth).flatten = sig :=
      Option.some.inj hsig
    subst hs
    have ⟨hctr_lt, hmap⟩ := wotsCGrind_sound pkSeed msgDigest nodeH nodeI ctr idxs hg
    have ⟨hidxs_len, _, hidxs_lt⟩ := wotsCMapDigest_spec pkSeed msgDigest nodeH nodeI ctr idxs hmap
    unfold wotsCPubkeyFromSig
    dsimp only
    have hlen2 : (natToBeBytesFixed 2 ctr).length = 2 := natToBeBytesFixed_length 2 ctr
    rw [sliceBytes_prefix_2 _ _ hlen2, beBytesToNat_natToBeBytesFixed_2 ctr hctr_lt, hmap]
    dsimp only
    unfold wotsCPubkeyGen wotsCPkChunks
    dsimp only
    apply congrArg some
    apply congrArg (T_sf pkSeed (adrsWotsCPk nodeH nodeI))
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    rw [sliceBytes_drop_prefix_2 _ _ hlen2 (i * 16) 16]
    have hchunks_len : ∀ c ∈ wotsCSignChunks idxs skSeed pkSeed nodeH nodeI treeBalanced treeDepth,
        c.length = 16 := by
      intro c hc
      unfold wotsCSignChunks at hc
      rw [List.mem_map] at hc
      rcases hc with ⟨j, _, rfl⟩
      exact wotsCChainIter_length _ _ _ _ _ _ _ (tweakHash_length _ _ _)
    have hlen_chunks : (wotsCSignChunks idxs skSeed pkSeed nodeH nodeI treeBalanced treeDepth).length =
        WOTS_C_CHAIN_COUNT := by
      unfold wotsCSignChunks; simp
    rw [sliceBytes_flatten_fixed _ 16 i hchunks_len (by omega)]
    have hd_lt : idxs.toArray[i]?.getD 0 ≤ 15 := by
      have := list_getElem_toArray_lt (by rw [hidxs_len]; exact hi) hidxs_lt
      omega
    have hget : (wotsCSignChunks idxs skSeed pkSeed nodeH nodeI treeBalanced treeDepth)[i]! =
        wotsCChainIter (PRF_hash pkSeed skSeed (adrsWotsCPrf nodeH nodeI treeBalanced treeDepth i))
          0 (idxs.toArray[i]?.getD 0) pkSeed nodeH nodeI i := by
      unfold wotsCSignChunks
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    rw [hget]
    exact wotsCChainIter_compose _ _ 0 _ 15 _ _ _ (Nat.zero_le _) hd_lt

/-! ### Part 5: XMSS (Stateless), Hypertree, FXMSS (Stateful), FORS, SLH-DSA, and SHRINCS -/

def xmssNode (skSeed : List UInt8) (nodeIdx : Nat) : Nat → List UInt8 → Nat → Nat → List UInt8
  | 0, pkSeed, layer, treeAddr => wotsTwPubkeyGen skSeed pkSeed layer treeAddr nodeIdx
  | h + 1, pkSeed, layer, treeAddr =>
    let lchild := xmssNode skSeed (nodeIdx * 2) h pkSeed layer treeAddr
    let rchild := xmssNode skSeed (nodeIdx * 2 + 1) h pkSeed layer treeAddr
    H_hash pkSeed (adrsXmssTree layer treeAddr (h + 1) nodeIdx) (lchild ++ rchild)

def xmssSign (msg skSeed : List UInt8) (kpIdx : Nat) (pkSeed : List UInt8)
    (layer treeAddr : Nat) : List UInt8 :=
  let wotsSig := wotsTwSign msg skSeed pkSeed layer treeAddr kpIdx
  let auth := (List.range SPHX_XMSS_HEIGHT).flatMap fun j =>
    let sibIdx := (kpIdx >>> j) ^^^ 1
    xmssNode skSeed sibIdx j pkSeed layer treeAddr
  wotsSig ++ auth

def xmssPubkeyFromSig (kpIdx : Nat) (sig msg pkSeed : List UInt8)
    (layer treeAddr : Nat) : List UInt8 :=
  let wotsSig := sliceBytes sig 0 WOTS_TW_CHAINS_SIZE
  let xmssAuth := sliceBytes sig WOTS_TW_CHAINS_SIZE (SPHX_XMSS_HEIGHT * 16)
  let init := wotsTwPubkeyFromSig wotsSig msg pkSeed layer treeAddr kpIdx
  (List.range SPHX_XMSS_HEIGHT).foldl (fun node k =>
    let parent := adrsXmssTree layer treeAddr (k + 1) (kpIdx >>> (k + 1))
    let sib := sliceBytes xmssAuth (k * 16) 16
    if ((kpIdx >>> k) % 2) == 1 then H_hash pkSeed parent (sib ++ node)
    else H_hash pkSeed parent (node ++ sib)
  ) init

private def hypertreeSignLoop (skSeed pkSeed : List UInt8) :
    Nat → Nat → List UInt8 → Nat → Nat → List UInt8 → List UInt8
  | 0, _, _, _, _, acc => acc
  | rem + 1, j, msg, treeIdx, leafIdx, acc =>
    let layerSig := xmssSign msg skSeed leafIdx pkSeed j treeIdx
    let nextMsg := xmssPubkeyFromSig leafIdx layerSig msg pkSeed j treeIdx
    let nextLeaf := treeIdx % (2 ^ SPHX_XMSS_HEIGHT)
    let nextTree := treeIdx >>> SPHX_XMSS_HEIGHT
    hypertreeSignLoop skSeed pkSeed rem (j + 1) nextMsg nextTree nextLeaf (acc ++ layerSig)

def hypertreeSign (msg skSeed pkSeed : List UInt8) (treeIdx leafIdx : Nat) : List UInt8 :=
  hypertreeSignLoop skSeed pkSeed SPHX_LAYER_COUNT 0 msg treeIdx leafIdx []

private def hypertreeVerifyLoop (sig pkSeed : List UInt8) :
    Nat → Nat → List UInt8 → Nat → Nat → List UInt8
  | 0, _, msg, _, _ => msg
  | rem + 1, j, msg, treeIdx, leafIdx =>
    let layerSig := sliceBytes sig (j * SPHX_XMSS_SIGNATURE_SIZE) SPHX_XMSS_SIGNATURE_SIZE
    let nextMsg := xmssPubkeyFromSig leafIdx layerSig msg pkSeed j treeIdx
    let nextLeaf := treeIdx % (2 ^ SPHX_XMSS_HEIGHT)
    let nextTree := treeIdx >>> SPHX_XMSS_HEIGHT
    hypertreeVerifyLoop sig pkSeed rem (j + 1) nextMsg nextTree nextLeaf

def hypertreeVerify (msg sig pkSeed : List UInt8) (treeIdx leafIdx : Nat) (slRoot : List UInt8) : Bool :=
  hypertreeVerifyLoop sig pkSeed SPHX_LAYER_COUNT 0 msg treeIdx leafIdx == slRoot

/-- Stateful FXMSS node computation (structural recursion on `remDepth = treeDepth - nodeDepth`). -/
private def fxmssNodeAux (skSeed pkSeed : List UInt8) (treeBalanced : Bool) (treeDepth : Nat) :
    Nat → Nat → Nat → List UInt8
  | 0, nodeIdx, nodeH =>
    wotsCPubkeyGen skSeed pkSeed nodeH nodeIdx treeBalanced treeDepth
  | rem + 1, nodeIdx, nodeH =>
    if !treeBalanced && nodeIdx == 1 then
      wotsCPubkeyGen skSeed pkSeed nodeH nodeIdx treeBalanced treeDepth
    else
      let lchild := fxmssNodeAux skSeed pkSeed treeBalanced treeDepth rem (nodeIdx * 2) (nodeH - 1)
      let rchild := fxmssNodeAux skSeed pkSeed treeBalanced treeDepth rem (nodeIdx * 2 + 1) (nodeH - 1)
      H_hash pkSeed (adrsFxmssTree nodeH nodeIdx) (lchild ++ rchild)

def fxmssNode (skSeed : List UInt8) (nodeIdx nodeH : Nat) (pkSeed : List UInt8)
    (treeBalanced : Bool) (treeDepth : Nat) : List UInt8 :=
  let nodeDepth := FXMSS_HEIGHT - nodeH
  fxmssNodeAux skSeed pkSeed treeBalanced treeDepth (treeDepth - nodeDepth) nodeIdx nodeH

def fxmssSign (msgDigest skSeed : List UInt8) (leafIdx leafH : Nat) (pkSeed : List UInt8)
    (treeBalanced : Bool) (treeDepth : Nat) : Option (List UInt8) :=
  match wotsCSign msgDigest skSeed pkSeed leafH leafIdx treeBalanced treeDepth with
  | none => none
  | some wotsSig =>
    let leafDepth := FXMSS_HEIGHT - leafH
    let auth := (List.range leafDepth).flatMap fun level =>
      let sibIdx := (leafIdx >>> level) ^^^ 1
      let sibH := leafH + level
      fxmssNode skSeed sibIdx sibH pkSeed treeBalanced treeDepth
    some (wotsSig ++ auth)

def fxmssPubkeyFromSig (leafIdx leafH : Nat) (sig msgDigest pkSeed : List UInt8) :
    Option (List UInt8) :=
  let wotsSig := sliceBytes sig 0 (2 + WOTS_C_CHAINS_SIZE)
  let xmssAuth := sig.drop (2 + WOTS_C_CHAINS_SIZE)
  let leafDepth := FXMSS_HEIGHT - leafH
  match wotsCPubkeyFromSig wotsSig msgDigest pkSeed leafH leafIdx with
  | none => none
  | some init =>
    some ((List.range leafDepth).foldl (fun node level =>
      let ancIdx := leafIdx >>> level
      let parent := adrsFxmssTree (leafH + level + 1) (ancIdx >>> 1)
      let sib := sliceBytes xmssAuth (level * 16) 16
      if ancIdx % 2 == 0 then H_hash pkSeed parent (node ++ sib)
      else H_hash pkSeed parent (sib ++ node)
    ) init)

def forsSkGen (skSeed pkSeed : List UInt8) (layer treeAddr kpIdx nodeIdx : Nat) : List UInt8 :=
  PRF_hash pkSeed skSeed (adrsForsPrf layer treeAddr kpIdx nodeIdx)

def forsNode (skSeed : List UInt8) (nodeIdx : Nat) :
    Nat → List UInt8 → Nat → Nat → Nat → List UInt8
  | 0, pkSeed, layer, treeAddr, kpIdx =>
    let pre := forsSkGen skSeed pkSeed layer treeAddr kpIdx nodeIdx
    F_hash pkSeed (adrsForsTree layer treeAddr kpIdx 0 nodeIdx) pre
  | h + 1, pkSeed, layer, treeAddr, kpIdx =>
    let lchild := forsNode skSeed (nodeIdx * 2) h pkSeed layer treeAddr kpIdx
    let rchild := forsNode skSeed (nodeIdx * 2 + 1) h pkSeed layer treeAddr kpIdx
    H_hash pkSeed (adrsForsTree layer treeAddr kpIdx (h + 1) nodeIdx) (lchild ++ rchild)

def forsSign (msgDigest skSeed pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) : List UInt8 :=
  let idxArr := (base2b msgDigest SPHX_FORS_HEIGHT SPHX_FORS_COUNT).toArray
  (List.range SPHX_FORS_COUNT).flatMap fun i =>
    let ti := i * 2 ^ SPHX_FORS_HEIGHT + idxArr[i]?.getD 0
    let sk := forsSkGen skSeed pkSeed layer treeAddr kpIdx ti
    let auth := (List.range SPHX_FORS_HEIGHT).flatMap fun j =>
      let sibIdx := (ti >>> j) ^^^ 1
      forsNode skSeed sibIdx j pkSeed layer treeAddr kpIdx
    sk ++ auth

def forsPubkeyFromSig (sig msgDigest pkSeed : List UInt8) (layer treeAddr kpIdx : Nat) :
    List UInt8 :=
  let idxArr := (base2b msgDigest SPHX_FORS_HEIGHT SPHX_FORS_COUNT).toArray
  let roots := (List.range SPHX_FORS_COUNT).flatMap fun i =>
    let sigOff := i * 16 * (SPHX_FORS_HEIGHT + 1)
    let pre := sliceBytes sig sigOff 16
    let ti := i * 2 ^ SPHX_FORS_HEIGHT + idxArr[i]?.getD 0
    let init := F_hash pkSeed (adrsForsTree layer treeAddr kpIdx 0 ti) pre
    (List.range SPHX_FORS_HEIGHT).foldl (fun node j =>
      let parent := adrsForsTree layer treeAddr kpIdx (j + 1) (ti >>> (j + 1))
      let sib := sliceBytes sig (sigOff + 16 * (j + 1)) 16
      if ((ti >>> j) % 2) == 1 then H_hash pkSeed parent (sib ++ node)
      else H_hash pkSeed parent (node ++ sib)
    ) init
  T_k pkSeed (adrsForsRoots layer treeAddr kpIdx) roots

def slhDsaDigestMessage (r pkSeed slRoot msg : List UInt8) : List UInt8 × Nat × Nat :=
  let digest := H_msg_sl r pkSeed slRoot msg
  let forsDigest := sliceBytes digest 0 FORS_DIGEST_SIZE
  let treeDigest := sliceBytes digest FORS_DIGEST_SIZE SPHX_DIGEST_TREE_INDEX_SIZE
  let leafDigest := sliceBytes digest (FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE) SPHX_DIGEST_LEAF_INDEX_SIZE
  let treeIdx := beBytesToNat treeDigest % (2 ^ SPHX_TREE_INDEX_BITS)
  let leafIdx := beBytesToNat leafDigest % (2 ^ SPHX_XMSS_HEIGHT)
  (forsDigest, treeIdx, leafIdx)

def slhDsaSign (msg ctx skSeed skPrf pkSeed slRoot : List UInt8)
    (optRand : Option (List UInt8) := none) : List UInt8 :=
  let ctxMsg := [(0 : UInt8), UInt8.ofNat ctx.length] ++ ctx ++ msg
  let rand := match optRand with | some r => r | none => pkSeed
  let r := PRF_msg_sl skPrf rand ctxMsg
  let (forsDigest, treeIdx, leafIdx) := slhDsaDigestMessage r pkSeed slRoot ctxMsg
  let forsSig := forsSign forsDigest skSeed pkSeed 0 treeIdx leafIdx
  let forsPk := forsPubkeyFromSig forsSig forsDigest pkSeed 0 treeIdx leafIdx
  let htSig := hypertreeSign forsPk skSeed pkSeed treeIdx leafIdx
  r ++ forsSig ++ htSig

def slhDsaVerify (msg sig ctx pkSeed slRoot : List UInt8) : Bool :=
  if sig.length != SPHX_SIGNATURE_SIZE then false
  else
    let ctxMsg := [(0 : UInt8), UInt8.ofNat ctx.length] ++ ctx ++ msg
    let r := sliceBytes sig 0 16
    let forsSig := sliceBytes sig 16 FORS_SIGNATURE_SIZE
    let htSig := sliceBytes sig (16 + FORS_SIGNATURE_SIZE) HYPERTREE_SIGNATURE_SIZE
    let (forsDigest, treeIdx, leafIdx) := slhDsaDigestMessage r pkSeed slRoot ctxMsg
    let forsPk := forsPubkeyFromSig forsSig forsDigest pkSeed 0 treeIdx leafIdx
    hypertreeVerify forsPk htSig pkSeed treeIdx leafIdx slRoot

/-- Valid FXMSS 2-byte structure check: shape ∈ {0, 1}, balanced depth ≤ 64. -/
def validFxmssStructure (shape depth : UInt8) : Bool :=
  (shape == FXMSS_SHAPE_UNBALANCED) ||
  (shape == FXMSS_SHAPE_BALANCED && depth.toNat ≤ BXMSS_MAX_DEPTH)

/-- SHRINCS key generation from a 48-byte seed and 2-byte FXMSS structure `(shape, depth)`.
    Returns `(seckey82, pubkey48)`. -/
def shrincsKeygen (seed : List UInt8) (shape depth : UInt8) : Option (List UInt8 × List UInt8) :=
  if seed.length != 48 || !validFxmssStructure shape depth then none
  else
    let skSeed := sliceBytes seed 0 16
    let skPrf  := sliceBytes seed 16 16
    let pkSeed := sliceBytes seed 32 16
    let balanced := shape == FXMSS_SHAPE_BALANCED
    let slRoot := xmssNode skSeed 0 SPHX_XMSS_HEIGHT pkSeed (SPHX_LAYER_COUNT - 1) 0
    let sfRoot := fxmssNode skSeed 0 FXMSS_HEIGHT pkSeed balanced depth.toNat
    let sk := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ [shape, depth] ++ sfRoot
    let pk := pkSeed ++ slRoot ++ sfRoot
    some (sk, pk)

/-- Fast stateful-only keygen helper when `slRoot` is precomputed or externally supplied. -/
def shrincsSfRootGen (skSeed pkSeed : List UInt8) (shape depth : UInt8) : Option (List UInt8) :=
  if skSeed.length != 16 || pkSeed.length != 16 || !validFxmssStructure shape depth then none
  else
    let balanced := shape == FXMSS_SHAPE_BALANCED
    some (fxmssNode skSeed 0 FXMSS_HEIGHT pkSeed balanced depth.toNat)

def shrincsPubkeyFromSeckey (sk : List UInt8) : List UInt8 :=
  sliceBytes sk 32 32 ++ sliceBytes sk 66 16

/-- Exact match to `shrincs_sf_leaf_select(sf_structure, state_ctr)` returning `(leaf_index, leaf_height)`. -/
def shrincsSfLeafSelect (shape depth : UInt8) (stateCtr : Option Nat) : Option (Nat × Nat) :=
  if !validFxmssStructure shape depth then none
  else
    match stateCtr with
    | none => none
    | some ctr =>
      if depth.toNat == 0 then none
      else if shape == FXMSS_SHAPE_UNBALANCED then
        if ctr == depth.toNat then some (0, FXMSS_HEIGHT - depth.toNat)
        else if ctr < depth.toNat then some (1, FXMSS_HEIGHT - 1 - ctr)
        else none
      else
        if depth.toNat ≥ FXMSS_INDEX_BITS || ctr < 2 ^ depth.toNat then
          some (ctr, FXMSS_HEIGHT - depth.toNat)
        else none

/-- Exact match to `shrincs_sign` (stateful when `stateCtr` selects a leaf, stateless fallback otherwise). -/
def shrincsSign (msg ctx sk : List UInt8) (stateCtr : Option Nat)
    (optRand : Option (List UInt8) := none) : Option (List UInt8) :=
  if sk.length != 82 || ctx.length > 255 then none
  else
    let skSeed := sliceBytes sk 0 16
    let skPrf  := sliceBytes sk 16 16
    let pkSeed := sliceBytes sk 32 16
    let slRoot := sliceBytes sk 48 16
    let shape  := sk[64]?.getD 255
    let depth  := sk[65]?.getD 0
    let sfRoot := sliceBytes sk 66 16
    if !validFxmssStructure shape depth then none
    else
      let balanced := shape == FXMSS_SHAPE_BALANCED
      match shrincsSfLeafSelect shape depth stateCtr with
      | none =>
        some (UInt8.ofNat FXMSS_HEIGHT :: slhDsaSign (sfRoot ++ msg) ctx skSeed skPrf pkSeed slRoot optRand)
      | some (leafIdx, leafH) =>
        let boundMsg := [(0 : UInt8), UInt8.ofNat ctx.length] ++ ctx ++ slRoot ++ msg
        let r := PRF_msg_sf skPrf pkSeed leafH leafIdx boundMsg
        let digest := H_msg_sf r pkSeed sfRoot leafH leafIdx boundMsg
        match fxmssSign digest skSeed leafIdx leafH pkSeed balanced depth.toNat with
        | none => none
        | some fxmssSig =>
          let leafDepth := FXMSS_HEIGHT - leafH
          let idxBytes := natToBeBytesFixed (ceildiv (min leafDepth FXMSS_INDEX_BITS) 8) leafIdx
          some (UInt8.ofNat leafH :: (r ++ idxBytes ++ fxmssSig))

/-- Exact match to `shrincs_verify(message, signature, ctx, shrincs_pubkey)`. -/
def shrincsVerify (msg sig ctx pk : List UInt8) : Bool :=
  if pk.length != 48 || ctx.length > 255 then false
  else
    match sig with
    | [] => false
    | indByte :: sigTail =>
      let pkSeed := sliceBytes pk 0 16
      let slRoot := sliceBytes pk 16 16
      let sfRoot := sliceBytes pk 32 16
      let ind := indByte.toNat
      if ind == FXMSS_HEIGHT then
        slhDsaVerify (sfRoot ++ msg) sigTail ctx pkSeed slRoot
      else if ind < FXMSS_HEIGHT then
        if sig.length < SHRINCS_SF_SIGNATURE_SIZE_MIN || sig.length > SHRINCS_SF_SIGNATURE_SIZE_MAX then
          false
        else
          let r := sliceBytes sig 1 16
          let leafH := ind
          let leafDepth := FXMSS_HEIGHT - leafH
          let leafIdxSize := ceildiv (min leafDepth FXMSS_INDEX_BITS) 8
          let leafIdx := beBytesToNat (sliceBytes sig 17 leafIdxSize)
          if leafDepth < FXMSS_INDEX_BITS && leafIdx ≥ 2 ^ leafDepth then false
          else
            let fxmssSig := sig.drop (17 + leafIdxSize)
            if fxmssSig.length != 2 + WOTS_C_CHAINS_SIZE + leafDepth * 16 then false
            else
              let boundMsg := [(0 : UInt8), UInt8.ofNat ctx.length] ++ ctx ++ slRoot ++ msg
              let digest := H_msg_sf r pkSeed sfRoot leafH leafIdx boundMsg
              match fxmssPubkeyFromSig leafIdx leafH fxmssSig digest pkSeed with
              | none => false
              | some root => root == sfRoot
      else false

/-! ### Part 6: Structural Safety, Leaf-Select Injectivity, and Stateful Non-Reuse Proofs -/

theorem shrincsVerify_rejects_bad_pk_len (msg sig ctx pk : List UInt8) (h : pk.length ≠ 48) :
    shrincsVerify msg sig ctx pk = false := by
  unfold shrincsVerify
  have hne : (pk.length != 48) = true := bne_iff_ne.mpr h
  simp [hne]

theorem shrincsVerify_rejects_empty_sig (msg ctx pk : List UInt8) :
    shrincsVerify msg [] ctx pk = false := by
  unfold shrincsVerify
  split <;> rfl

theorem shrincsVerify_stateless_exact_len (msg ctx pk : List UInt8) (ind : UInt8) (tail : List UInt8)
    (hind : ind.toNat = FXMSS_HEIGHT)
    (hok : shrincsVerify msg (ind :: tail) ctx pk = true) :
    (ind :: tail).length = SHRINCS_SL_SIGNATURE_SIZE := by
  unfold shrincsVerify at hok
  split at hok
  · cases hok
  · dsimp only at hok
    rw [hind] at hok
    simp only [beq_self_eq_true, ↓reduceIte] at hok
    unfold slhDsaVerify at hok
    split at hok
    · cases hok
    · rename_i hlen
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
      simp only [List.length_cons, hlen]
      rfl

theorem shrincsVerify_stateful_bounds (msg ctx pk : List UInt8) (ind : UInt8) (tail : List UInt8)
    (hind : ind.toNat < FXMSS_HEIGHT)
    (hok : shrincsVerify msg (ind :: tail) ctx pk = true) :
    SHRINCS_SF_SIGNATURE_SIZE_MIN ≤ (ind :: tail).length ∧
    (ind :: tail).length ≤ SHRINCS_SF_SIGNATURE_SIZE_MAX := by
  unfold shrincsVerify at hok
  split at hok
  · cases hok
  · dsimp only at hok
    have hne : (ind.toNat == FXMSS_HEIGHT) = false := beq_false_of_ne (by omega)
    rw [hne] at hok
    simp only [Bool.false_eq_true, ↓reduceIte, hind] at hok
    split at hok
    · cases hok
    · rename_i hbounds
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbounds
      omega

theorem shrincsSfLeafSelect_depth0_none (shape : UInt8) (ctr : Option Nat) :
    shrincsSfLeafSelect shape 0 ctr = none := by
  unfold shrincsSfLeafSelect
  split
  · rfl
  · cases ctr with
    | none => rfl
    | some c => simp

/-- Theorem (Injectivity of Stateful Leaf Selection): For any valid FXMSS tree shape and depth
    (UXMSS or BXMSS), two distinct state counters NEVER select the same `(leaf_index, leaf_height)`. -/
theorem shrincsSfLeafSelect_injective (shape depth : UInt8) (c1 c2 : Nat) (pos : Nat × Nat)
    (h1 : shrincsSfLeafSelect shape depth (some c1) = some pos)
    (h2 : shrincsSfLeafSelect shape depth (some c2) = some pos) :
    c1 = c2 := by
  unfold shrincsSfLeafSelect at h1 h2
  cases hval : validFxmssStructure shape depth with
  | false => simp only [hval, Bool.not_false, ↓reduceIte] at h1; cases h1
  | true =>
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1 h2
    cases hd0 : (depth.toNat == 0) with
    | true => simp only [hd0, ↓reduceIte] at h1; cases h1
    | false =>
      simp only [hd0, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have hdepth_le : depth.toNat ≤ FXMSS_HEIGHT := by
        have := depth.toNat_lt; unfold FXMSS_HEIGHT; omega
      cases hunb : (shape == FXMSS_SHAPE_UNBALANCED) with
      | true =>
        simp only [hunb, ↓reduceIte] at h1 h2
        cases e1 : (c1 == depth.toNat) <;> cases e2 : (c2 == depth.toNat) <;>
          simp only [e1, e2, Bool.false_eq_true, ↓reduceIte] at h1 h2
        · -- both != depth
          split at h1
          · split at h2
            · rw [← h1] at h2; injection h2 with hp; injection hp with _ hh; omega
            · cases h2
          · cases h1
        · -- c1 != depth, c2 == depth
          split at h1
          · rw [← h1] at h2; injection h2 with hp; injection hp with hi _; omega
          · cases h1
        · -- c1 == depth, c2 != depth
          split at h2
          · rw [← h1] at h2; injection h2 with hp; injection hp with hi _; omega
          · cases h2
        · -- both == depth
          have hc1 := beq_iff_eq.mp e1; have hc2 := beq_iff_eq.mp e2; omega
      | false =>
        simp only [hunb, Bool.false_eq_true, ↓reduceIte] at h1 h2
        split at h1
        · split at h2
          · rw [← h1] at h2; injection h2 with hp; injection hp with hc _; exact hc.symm
          · cases h2
        · cases h1

/-- Stateful SHRINCS signer state machine enforcing strict one-time leaf non-reuse
    and irreversible stateless fallback when state is lost or exhausted. -/
structure StatefulSigner where
  sfShape   : UInt8
  sfDepth   : UInt8
  nextCtr   : Nat
  usedCtrs  : List Nat
  stateLost : Bool

def StatefulSigner.init (shape depth : UInt8) : StatefulSigner :=
  { sfShape := shape, sfDepth := depth, nextCtr := 0, usedCtrs := [], stateLost := false }

def StatefulSigner.inv (st : StatefulSigner) : Prop :=
  ∀ c ∈ st.usedCtrs, c < st.nextCtr

def StatefulSigner.reserveLeaf (st : StatefulSigner) : Option ((Nat × Nat) × StatefulSigner) :=
  if st.stateLost then none
  else
    match shrincsSfLeafSelect st.sfShape st.sfDepth (some st.nextCtr) with
    | none => none
    | some pos =>
      some (pos, { st with
        nextCtr := st.nextCtr + 1
        usedCtrs := st.nextCtr :: st.usedCtrs })

def StatefulSigner.markStateLost (st : StatefulSigner) : StatefulSigner :=
  { st with stateLost := true }

theorem StatefulSigner.init_inv (shape depth : UInt8) :
    (StatefulSigner.init shape depth).inv := by
  intro c hc; cases hc

theorem StatefulSigner.reserveLeaf_preserves_inv (st st' : StatefulSigner) (pos : Nat × Nat)
    (hinv : st.inv) (hres : st.reserveLeaf = some (pos, st')) :
    st'.inv := by
  unfold StatefulSigner.reserveLeaf at hres
  split at hres
  · cases hres
  · cases hsel : shrincsSfLeafSelect st.sfShape st.sfDepth (some st.nextCtr) with
    | none => rw [hsel] at hres; cases hres
    | some p =>
      rw [hsel] at hres
      injection hres with hp
      injection hp with _ hst
      subst hst
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hmem
      · dsimp only; omega
      · have := hinv c hmem; dsimp only; omega

/-- Theorem (Stateful Non-Reuse Safety): Under the signer invariant, every reserved leaf
    position `(leaf_index, leaf_height)` is guaranteed to be distinct from the leaf position
    of EVERY previously issued signature counter. -/
theorem StatefulSigner.reserveLeaf_never_reuses_leaf (st st' : StatefulSigner) (pos : Nat × Nat)
    (hinv : st.inv) (hres : st.reserveLeaf = some (pos, st')) :
    ∀ oldCtr ∈ st.usedCtrs,
      shrincsSfLeafSelect st.sfShape st.sfDepth (some oldCtr) ≠ some pos := by
  unfold StatefulSigner.reserveLeaf at hres
  split at hres
  · cases hres
  · cases hsel : shrincsSfLeafSelect st.sfShape st.sfDepth (some st.nextCtr) with
    | none => rw [hsel] at hres; cases hres
    | some p =>
      rw [hsel] at hres
      injection hres with hp
      injection hp with hpos _
      subst hpos
      intro oldCtr hold heq
      have hlt := hinv oldCtr hold
      have heqCtr := shrincsSfLeafSelect_injective st.sfShape st.sfDepth oldCtr st.nextCtr p heq hsel
      omega

/-- Theorem (Irreversible Stateless Fallback): Once state is marked lost, stateful signing
    is permanently refused, forcing fallback to the stateless SLH-DSA path. -/
theorem StatefulSigner.markStateLost_refuses_stateful (st : StatefulSigner) :
    (st.markStateLost).reserveLeaf = none := by
  simp [StatefulSigner.markStateLost, StatefulSigner.reserveLeaf]

/-! ### Part 7: Concatenated Hybrid SHRINCS + P-521 PQC Leaf Verification -/

/-- P-521 BIP-340-style x-only Schnorr signature verification using tagged SHA-512. -/
def schnorrVerifyP521 (rx s : Nat) (msg ctx : List UInt8) (px : Nat) : Bool :=
  if rx ≥ P || s ≥ N || px ≥ P then false
  else
    let rhs := fAdd (fSub (fMul (fMul px px) px) (fMul 3 px)) CURVE_B
    match feSqrtNat rhs with
    | none => false
    | some py0 =>
      let py := if py0 % 2 == 0 then py0 else fNeg py0
      let pk := AffPoint.pt px py
      let chalPayload := natToBeBytesFixed 66 rx ++ natToBeBytesFixed 66 px ++ ctx ++ msg
      let e := beBytesToNat (taggedSha512 (asciiToBytes "BIP0340/challenge") chalPayload) % N
      let negE := (N - e) % N
      match affAdd (affScalarMul s G) (affScalarMul negE pk) with
      | .inf => false
      | .pt rrx rry => rry % 2 == 0 && rrx == rx

structure HybridPqcPubKey where
  shrincsPk   : List UInt8
  p521XOnlyPk : Nat

structure HybridPqcSig where
  shrincsSig : List UInt8
  p521Rx     : Nat
  p521S      : Nat

/-- Black-box concatenated hybrid PQC leaf verifier (per `SHRINCS.md`):
    accepts iff BOTH the SHRINCS signature AND the P-521 Schnorr signature verify. -/
def verifyHybridPqcLeaf (pk : HybridPqcPubKey) (msg ctx : List UInt8) (sig : HybridPqcSig) : Bool :=
  shrincsVerify msg sig.shrincsSig ctx pk.shrincsPk &&
  schnorrVerifyP521 sig.p521Rx sig.p521S msg ctx pk.p521XOnlyPk

theorem verifyHybridPqcLeaf_iff (pk : HybridPqcPubKey) (msg ctx : List UInt8) (sig : HybridPqcSig) :
    verifyHybridPqcLeaf pk msg ctx sig = true ↔
    shrincsVerify msg sig.shrincsSig ctx pk.shrincsPk = true ∧
    schnorrVerifyP521 sig.p521Rx sig.p521S msg ctx pk.p521XOnlyPk = true := by
  simp [verifyHybridPqcLeaf]

theorem verifyHybridPqcLeaf_implies_shrincs (pk : HybridPqcPubKey) (msg ctx : List UInt8)
    (sig : HybridPqcSig) (h : verifyHybridPqcLeaf pk msg ctx sig = true) :
    shrincsVerify msg sig.shrincsSig ctx pk.shrincsPk = true :=
  ((verifyHybridPqcLeaf_iff pk msg ctx sig).mp h).1

theorem verifyHybridPqcLeaf_implies_p521 (pk : HybridPqcPubKey) (msg ctx : List UInt8)
    (sig : HybridPqcSig) (h : verifyHybridPqcLeaf pk msg ctx sig = true) :
    schnorrVerifyP521 sig.p521Rx sig.p521S msg ctx pk.p521XOnlyPk = true :=
  ((verifyHybridPqcLeaf_iff pk msg ctx sig).mp h).2

/-- Theorem (Hybrid PQC Leaf Tripwire Immunity): A hybrid SHRINCS + P-521 leaf placed under
    `LEAF_VER_PQC` remains authorized by P2MR consensus in EVERY `TripwireState` and at EVERY
    block height, even after `LEAF_VER_ECC` is permanently disabled. -/
theorem hybrid_pqc_leaf_immune_to_tripwire (st : TripwireState) (h : Nat)
    (pk : HybridPqcPubKey) (msg ctx : List UInt8) (sig : HybridPqcSig)
    (hvalid : verifyHybridPqcLeaf pk msg ctx sig = true) :
    leafAllowed st h LEAF_VER_PQC = true ∧
    shrincsVerify msg sig.shrincsSig ctx pk.shrincsPk = true ∧
    schnorrVerifyP521 sig.p521Rx sig.p521S msg ctx pk.p521XOnlyPk = true :=
  ⟨pqc_leaf_always_allowed st h, (verifyHybridPqcLeaf_iff pk msg ctx sig).mp hvalid⟩

end Secp521r1.SHRINCS
