/-
  Percolator.Verify.AbstractCompShares
  Companion share projection paired with `AbstractWorld` (Issue #176).

  `sharesOf track c` reads every pool, vault and receipt account owned by a tracked companion program
  (`InsuranceModule` pools and receipts, `PercolatorVault` vaults and receipts) out of an `AccountDb`.
  `CompWorld` pairs that projection with the Core `AbstractWorld`, `AbsRelS` is the paired abstraction
  relation, and `refines_pair` lifts a Core-side forward simulation plus a share-side effect to `CompWorld`.
-/
import Percolator.InsuranceModule
import Percolator.PercolatorVault
import Percolator.Verify.AbstractWorld
import LeanSVM.Verify.AgaveAuto
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompShares

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld

/-! ## 1. Share Records and the Canonical Projection -/

/-- The four companion account kinds that carry share state. -/
inductive ShareKind where
  | insPool | insReceipt | vault | vaultReceipt
  deriving DecidableEq

/-- Share state of one companion account. Pools and vaults hold `shares = totalShares`, and a vault holds
    `pending = totalPendingShares`. Receipts hold their own `shares`, queued `pending` and `exitCap`. -/
structure ShareRec where
  prog : Pubkey
  kind : ShareKind
  bound : Pubkey
  shares : Nat
  pending : Nat
  exitCap : Nat

/-- A receipt record (insurance or vault). -/
def ShareRec.isReceipt (r : ShareRec) : Prop := r.kind = .insReceipt ∨ r.kind = .vaultReceipt

/-- One little-endian `u64` share word of an account, as a natural number. -/
def shareWord (a : ChainAcct) (off : UInt64) : Nat := (byteArrayReadU64 a.data off.toNat).toNat

/-- Typed share record of one account, defined for accounts owned by a tracked program only. -/
def shareRecOf (track : List Pubkey) (a : ChainAcct) : Option ShareRec :=
  if a.owner ∈ track then
    if a.data.size = InsPoolOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_INS_POOL then
      some ⟨a.owner, .insPool, Pubkey.zero, shareWord a InsPoolOff.totalShares, 0, 0⟩
    else if a.data.size = InsRecOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT then
      some ⟨a.owner, .insReceipt, byteArrayReadPubkey a.data InsRecOff.pool.toNat, shareWord a InsRecOff.shares,
        shareWord a InsRecOff.pendingWithdrawShares, shareWord a InsRecOff.exitCapPayout⟩
    else if a.data.size = PvOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PVAULT then
      some ⟨a.owner, .vault, Pubkey.zero, shareWord a PvOff.totalShares, shareWord a PvOff.totalPendingShares, 0⟩
    else if a.data.size = PvRecOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_PVREC then
      some ⟨a.owner, .vaultReceipt, byteArrayReadPubkey a.data PvRecOff.vault.toNat, shareWord a PvRecOff.shares,
        shareWord a PvRecOff.pendingWithdrawShares, shareWord a PvRecOff.exitCapPayout⟩
    else none
  else none

/-- Canonical share projection of an `AccountDb`. -/
def sharesOf (track : List Pubkey) (c : AccountDb) (k : Pubkey) : Option ShareRec :=
  (c.accts k).bind (shareRecOf track)

theorem shareRecOf_congr {track : List Pubkey} {a a' : ChainAcct} (hO : a'.owner = a.owner)
    (hD : a'.data = a.data) : shareRecOf track a' = shareRecOf track a := by
  simp only [shareRecOf, shareWord, hO, hD]

theorem shareRecOf_untracked {track : List Pubkey} {a : ChainAcct} (h : a.owner ∉ track) :
    shareRecOf track a = none := by
  simp only [shareRecOf, h, ite_false]

theorem shareRecOf_empty {track : List Pubkey} {a : ChainAcct} (h : a.data.size = 0) :
    shareRecOf track a = none := by
  have h1 : InsPoolOff.size.toNat ≠ 0 := by decide
  have h2 : InsRecOff.size.toNat ≠ 0 := by decide
  have h3 : PvOff.size.toNat ≠ 0 := by decide
  have h4 : PvRecOff.size.toNat ≠ 0 := by decide
  simp only [shareRecOf, h, h1.symm, h2.symm, h3.symm, h4.symm, false_and, ite_false, ite_self]

/-- An insurance receipt owned by a tracked program projects to its exact share words. -/
theorem shareRecOf_insReceipt {track : List Pubkey} {a : ChainAcct} (hT : a.owner ∈ track)
    (hS : a.data.size = InsRecOff.size.toNat) (hM : byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT) :
    shareRecOf track a = some ⟨a.owner, .insReceipt, byteArrayReadPubkey a.data InsRecOff.pool.toNat,
      shareWord a InsRecOff.shares, shareWord a InsRecOff.pendingWithdrawShares,
      shareWord a InsRecOff.exitCapPayout⟩ := by
  have h1 : InsRecOff.size.toNat ≠ InsPoolOff.size.toNat := by decide
  simp only [shareRecOf, hT, hS, hM, h1, false_and, true_and, ite_true, ite_false]

/-- A vault owned by a tracked program projects to its exact supply words. -/
theorem shareRecOf_vault {track : List Pubkey} {a : ChainAcct} (hT : a.owner ∈ track)
    (hS : a.data.size = PvOff.size.toNat) (hM : byteArrayReadU32 a.data 0 = MAGIC_PVAULT) :
    shareRecOf track a =
      some ⟨a.owner, .vault, Pubkey.zero, shareWord a PvOff.totalShares, shareWord a PvOff.totalPendingShares, 0⟩ := by
  have h1 : PvOff.size.toNat ≠ InsPoolOff.size.toNat := by decide
  have h2 : PvOff.size.toNat ≠ InsRecOff.size.toNat := by decide
  simp only [shareRecOf, hT, hS, hM, h1, h2, false_and, true_and, ite_true, ite_false]

/-- A vault receipt owned by a tracked program projects to its exact share words. -/
theorem shareRecOf_vaultReceipt {track : List Pubkey} {a : ChainAcct} (hT : a.owner ∈ track)
    (hS : a.data.size = PvRecOff.size.toNat) (hM : byteArrayReadU32 a.data 0 = MAGIC_PVREC) :
    shareRecOf track a = some ⟨a.owner, .vaultReceipt, byteArrayReadPubkey a.data PvRecOff.vault.toNat,
      shareWord a PvRecOff.shares, shareWord a PvRecOff.pendingWithdrawShares, shareWord a PvRecOff.exitCapPayout⟩ := by
  have h1 : PvRecOff.size.toNat ≠ InsPoolOff.size.toNat := by decide
  have h2 : PvRecOff.size.toNat ≠ InsRecOff.size.toNat := by decide
  have h3 : PvRecOff.size.toNat ≠ PvOff.size.toNat := by decide
  simp only [shareRecOf, hT, hS, hM, h1, h2, h3, false_and, true_and, ite_true, ite_false]

/-! ## 2. Account Frames Are Share Frames -/

/-- Outside the dirty set of an `AccountFrame`, the share projection is unchanged. -/
theorem sharesOf_frame_at {track : List Pubkey} {c c' : AccountDb} {dirty : Pubkey → Prop}
    (hF : AgaveAuto.AccountFrame c c' dirty) {k : Pubkey} (hk : ¬ dirty k) :
    sharesOf track c' k = sharesOf track c k := by
  unfold sharesOf
  cases hLk : c.accts k with
  | some a =>
    obtain ⟨a', ha', hO, hD, _⟩ := hF.present k a hk hLk
    simp only [ha', Option.bind_some, shareRecOf_congr hO hD]
  | none =>
    cases hLk' : c'.accts k with
    | none => rfl
    | some a' =>
      simp only [Option.bind_some, Option.bind_none, shareRecOf_empty (hF.absent k hk hLk a' hLk').2]

/-- One committed write to an account owned by `prog` before and after, with every other account framed. -/
def OneWrite (prog : Pubkey) (c c' : AccountDb) : Prop :=
  ∃ rec a a', c.accts rec = some a ∧ c'.accts rec = some a' ∧ a.owner = prog ∧ a'.owner = prog ∧
    AgaveAuto.AccountFrame c c' (fun k => k = rec)

/-- A single write to an untracked program's account leaves the whole share projection unchanged. -/
theorem sharesOf_of_oneWrite {track : List Pubkey} {prog : Pubkey} {c c' : AccountDb}
    (hW : OneWrite prog c c') (hN : prog ∉ track) : sharesOf track c' = sharesOf track c := by
  obtain ⟨rec, a, a', hOld, hNew, hO, hO', hF⟩ := hW
  funext k
  by_cases hk : k = rec
  · subst hk
    simp only [sharesOf, hOld, hNew, Option.bind_some, shareRecOf_untracked (hO ▸ hN),
      shareRecOf_untracked (hO' ▸ hN)]
  · exact sharesOf_frame_at hF hk

/-! ## 3. Paired World, Paired Abstraction Relation and Product Refinement -/

/-- Core `AbstractWorld` paired with the companion share projection. -/
structure CompWorld where
  core : AbstractWorld
  shares : Pubkey → Option ShareRec

/-- Paired abstraction relation: Core `AbsRel` plus the canonical share projection. -/
def AbsRelS (progId : Pubkey) (track : List Pubkey) (c : AccountDb) (x : CompWorld) : Prop :=
  AbsRel progId c x.core ∧ x.shares = sharesOf track c

theorem AbsRelS.total (progId : Pubkey) (track : List Pubkey) (c : AccountDb) :
    ∃ x, AbsRelS progId track c x :=
  ⟨⟨abstractOf progId c, sharesOf track c⟩, absRel_abstractOf progId c, rfl⟩

theorem AbsRelS.unique {progId : Pubkey} {track : List Pubkey} {c : AccountDb} {x y : CompWorld}
    (hx : AbsRelS progId track c x) (hy : AbsRelS progId track c y) : x = y := by
  cases x
  cases y
  congr 1
  · exact hx.1.unique hy.1
  · exact hx.2.trans hy.2.symm

/-- Share map of a companion world. -/
abbrev Shares := Pubkey → Option ShareRec

/-- Share-side identity relation (the step leaves every tracked share record unchanged). -/
def ShareId (sh sh' : Shares) : Prop := sh' = sh

/-- Product step on `CompWorld`: a Core-side step paired with a share-side relation. -/
def PairStep (A : AbstractWorld → AbstractWorld → Prop) (S : Shares → Shares → Prop)
    (x x' : CompWorld) : Prop :=
  A x.core x'.core ∧ S x.shares x'.shares

/-- A Core-side forward simulation and a share-side effect give a forward simulation into `CompWorld`. -/
theorem refines_pair {progId : Pubkey} {track : List Pubkey} {C : AccountDb → AccountDb → Prop}
    {A : AbstractWorld → AbstractWorld → Prop}
    {S : Shares → Shares → Prop}
    (hA : RefinesStep (AbsRel progId) C A)
    (hS : ∀ c c', C c c' → S (sharesOf track c) (sharesOf track c')) :
    RefinesStep (AbsRelS progId track) C (PairStep A S) := by
  intro c c' x hR hC
  obtain ⟨w', hR', hStep⟩ := hA c c' x.core hR.1 hC
  exact ⟨⟨w', sharesOf track c'⟩, ⟨hR', rfl⟩, hStep, hR.2 ▸ hS c c' hC⟩

/-- `refines_pair` with a share-side effect that may use the pre-state abstraction relation. -/
theorem refines_pair_rel {progId : Pubkey} {track : List Pubkey} {C : AccountDb → AccountDb → Prop}
    {A : AbstractWorld → AbstractWorld → Prop} {S : Shares → Shares → Prop}
    (hA : RefinesStep (AbsRel progId) C A)
    (hS : ∀ c c' w, AbsRel progId c w → C c c' → S (sharesOf track c) (sharesOf track c')) :
    RefinesStep (AbsRelS progId track) C (PairStep A S) := by
  intro c c' x hR hC
  obtain ⟨w', hR', hStep⟩ := hA c c' x.core hR.1 hC
  exact ⟨⟨w', sharesOf track c'⟩, ⟨hR', rfl⟩, hStep, hR.2 ▸ hS c c' x.core hR.1 hC⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompShares."
end Percolator.Verify.AbstractCompShares
