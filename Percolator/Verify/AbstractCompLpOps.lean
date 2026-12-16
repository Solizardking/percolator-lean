/-
  Percolator.Verify.AbstractCompLpOps
  Pillar 3 (M9) Compiled Companion Refinement for `InsuranceLp` & `BufferLp` into `AbstractWorld`.

  Defines `AbstractLpOp` and `AbstractLpStep` covering compiled `InsuranceModule` companion-owned
  queue/request and cancel handlers under `compProgId` (grounded in actual `InsPool`/`InsReceipt`
  account bytes, including post-`ResolveMarket` `status = 2` delayed exit requests for `#174`),
  and proves `compiled_compLp_refines : RefinesStep (AbsRel coreProgId) CompiledCompLpStep AbstractLpStep`.
  The Core side of a queue op is the identity on `AbstractWorld`. Its share side is the exact receipt
  update of `AbstractCompQueueShares` (Issue #176). Top-level Core Ops 8/9/24/25 are Core steps
  (`AbstractCore21TierA`), not companion steps: on an LP market `insuranceAuth = poolPda` they can only
  be reached through the module's own CPI.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractShareLedgerOpsH
import Percolator.Verify.AbstractCompQueueShares
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompLpOps

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCompShares
open Percolator.Verify.AbstractCompQueueShares

/-! ## 1. Abstract Companion LP Operations & Step Relation -/

/-- Companion LP pool flavor (`0 = InsuranceLp`, `1 = BufferLp`). -/
inductive LpPoolKind where
  | insurance | buffer
  deriving DecidableEq
/-- Wire kind byte passed to `InsuranceModule` handlers (`0` insurance, `1` buffer). -/
def LpPoolKind.code : LpPoolKind → UInt8
  | .insurance => 0
  | .buffer => 1
/-- Layer-2 companion LP queue operations of `InsuranceLp` and `BufferLp`. -/
inductive AbstractLpOp where
  | requestWithdraw (kind : LpPoolKind) (poolKey recKey : Pubkey) (reqShares curShares delaySlots : Nat)
  | cancelWithdraw (recKey : Pubkey)
/-- Core-side transition over `AbstractWorld` for each `AbstractLpOp`. Queue request/cancel transitions
    leave the Core `AbstractWorld` unchanged (`w' = w`) and allow post-`ResolveMarket` (`status = 2`)
    delayed exit requests. Their share-side effect is `AbstractCompQueueShares.InsQueueUpd`. -/
def AbstractLpOpStep : AbstractLpOp → AbstractWorld → AbstractWorld → Prop
  | .requestWithdraw _ _ _ reqShares curShares delaySlots, w, w' =>
    reqShares ≤ curShares ∧ 0 < delaySlots ∧ w' = w
  | .cancelWithdraw _, w, w' => w' = w
/-- Inductive Layer-2 step relation for compiled `InsuranceLp` & `BufferLp` companion ops. -/
inductive AbstractLpStep : AbstractWorld → AbstractWorld → Prop where
  | mk (op : AbstractLpOp) {w w' : AbstractWorld} (step : AbstractLpOpStep op w w') : AbstractLpStep w w'

/-! ## 2. Companion-Only Account-Isolation Frame Lemma -/

/-- Any single-account write to a companion-owned account (`compProgId ≠ coreProgId`,
    `compProgId ≠ splTokenProgId`) preserves `AbsRel coreProgId` identically (`w' = w`):
    it NEVER modifies Core's `Dex`/`Market`/`Portfolio` accounts or any SPL vault balance. -/
theorem absRel_of_comp_only_frame {coreProgId compProgId rec : Pubkey}
    {c c' : AccountDb} {w : AbstractWorld} {a a' : ChainAcct}
    (hR : AbsRel coreProgId c w) (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
    (hSlot : c'.slot = c.slot) (hOld : c.accts rec = some a) (hNew : c'.accts rec = some a')
    (hOwn : a.owner = compProgId) (hOwn' : a'.owner = compProgId)
    (hFrame : AgaveAuto.AccountFrame c c' (fun k => k = rec)) : AbsRel coreProgId c' w := by
  have hClean (k : Pubkey) (hk : k ≠ rec) :
      (∀ x, c.accts k = some x → ∃ x', c'.accts k = some x' ∧ x'.owner = x.owner ∧ x'.data = x.data) ∧
      (c.accts k = none → ∀ x', c'.accts k = some x' → x'.data.size = 0) :=
    ⟨fun x hx => let ⟨x', hx', hO, hD, _⟩ := hFrame.present k x hk hx
                 ⟨x', hx', hO, hD⟩,
     fun hN x' hx' => (hFrame.absent k hk hN x' hx').2⟩
  refine ⟨hR.slotEq.trans (congrArg UInt64.toNat hSlot.symm), ?_, ?_, ?_, ?_⟩
  · intro k d
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.dexRel k d).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeCore (hOwn.symm.trans h.1.1)) (fun h => hNeCore (hOwn'.symm.trans h.1.1))
    · exact dex_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 d
  · intro k m
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.mktRel k m).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeCore (hOwn.symm.trans h.1.1)) (fun h => hNeCore (hOwn'.symm.trans h.1.1))
    · exact mkt_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 m
  · intro k p
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.pflRel k p).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeCore (hOwn.symm.trans h.1.1)) (fun h => hNeCore (hOwn'.symm.trans h.1.1))
    · exact pfl_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 p
  · intro k bal
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.splRel k bal).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeSpl (hOwn.symm.trans h.1.1)) (fun h => hNeSpl (hOwn'.symm.trans h.1.1))
    · exact spl_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 bal

/-! ## 3. Compiled Companion Handler Refinement Theorems -/

/-- **Op 4 Refinement (`RequestWithdraw`)**: compiled `InsuranceModule.handleRequestWithdrawK`
    for both `InsuranceLp` (`kind = 0`) and `BufferLp` (`kind = 1`) refines
    `AbstractLpOp.requestWithdraw` under `AbsRel coreProgId`, including post-`ResolveMarket`
    (`status = 2`) delayed exit requests. -/
theorem compiled_lp_requestWithdraw_refines {coreProgId compProgId : Pubkey}
    {c : AccountDb} {w : AbstractWorld} {kind : LpPoolKind}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hR : AbsRel coreProgId c w)
    (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : InsuranceModule.handleRequestWithdrawK kind.code ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨rec, a, a', hOld, hNew, hOwn, _, _, hOwnEq, _, _, _, _, hPendLe, hDelay, hFrame, _, _⟩ :=
    ins_request_commit_effect hB hRun
  have hR' := absRel_of_comp_only_frame (c' := commitTx c metas signers post)
    hR hNeCore hNeSpl rfl hOld hNew hOwn (hOwnEq.trans hOwn) hFrame
  let poolKey := byteArrayReadPubkey a.data InsRecOff.pool.toNat
  let reqSh := (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat
  let curSh := (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat
  exact ⟨w, hR', .mk (.requestWithdraw kind poolKey rec reqSh curSh (insDelayOf c poolKey)) ⟨hPendLe, hDelay, rfl⟩⟩

/-- **Op 5 Refinement (`CancelWithdraw`)**: compiled `InsuranceModule.handleCancelWithdraw`
    refines `AbstractLpOp.cancelWithdraw` under `AbsRel coreProgId`. -/
theorem compiled_lp_cancelWithdraw_refines {coreProgId compProgId : Pubkey}
    {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState} (hR : AbsRel coreProgId c w)
    (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨rec, a, a', hOld, hNew, hOwn, _, _, hOwnEq, _, _, _, _, _, hFrame, _⟩ :=
    ins_cancel_commit_effect hB hRun
  have hR' := absRel_of_comp_only_frame (c' := commitTx c metas signers post)
    hR hNeCore hNeSpl rfl hOld hNew hOwn (hOwnEq.trans hOwn) hFrame
  exact ⟨w, hR', .mk (.cancelWithdraw rec) rfl⟩

/-! ## 4. Combined Compiled Companion LP Step & Forward Simulation -/

/-- Compiled concrete step relation for `InsuranceLp` & `BufferLp` companion queue ops (under
    `compProgId`), with zero ghost parameters. -/
inductive CompiledCompLpStep (coreProgId compProgId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | requestWithdraw {c metas signers ix post} (kind : LpPoolKind)
      (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix)
      (hRun : InsuranceModule.handleRequestWithdrawK kind.code ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)
  | cancelWithdraw {c metas signers ix post}
      (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix)
      (hRun : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)

/-- Master Layer-1 forward simulation: `CompiledCompLpStep ⊑ AbstractLpStep`. -/
theorem compiled_compLp_refines (coreProgId compProgId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId) (CompiledCompLpStep coreProgId compProgId hCpi) AbstractLpStep := by
  intro c c' w hR hStep
  cases hStep with
  | requestWithdraw _ hNeC hNeS hB hRun => exact compiled_lp_requestWithdraw_refines hR hNeC hNeS hB hRun
  | cancelWithdraw hNeC hNeS hB hRun => exact compiled_lp_cancelWithdraw_refines hR hNeC hNeS hB hRun

/-- Every companion LP queue step is the identity on the Core `AbstractWorld`. -/
theorem abstractLpStep_core_eq {w w' : AbstractWorld} (h : AbstractLpStep w w') : w' = w := by
  rcases h with ⟨op, hOp⟩
  cases op with
  | requestWithdraw _ _ _ _ _ _ => exact hOp.2.2
  | cancelWithdraw _ => exact hOp

/-- Share side of every compiled companion LP step: an exact insurance receipt queue update. -/
theorem compiled_compLp_shares {coreProgId compProgId : Pubkey} {hCpi : VerifyCpiHandler}
    {track : List Pubkey} {c c' : AccountDb} (hT : compProgId ∈ track)
    (hStep : CompiledCompLpStep coreProgId compProgId hCpi c c') :
    InsQueueUpd (sharesOf track c) (sharesOf track c') := by
  cases hStep with
  | requestWithdraw _ _ _ hB hRun => exact ins_request_shares hT hB hRun
  | cancelWithdraw _ _ hB hRun => exact ins_cancel_shares hT hB hRun

/-- Paired forward simulation: `CompiledCompLpStep ⊑ AbstractLpStep × InsQueueUpd` over `CompWorld`. -/
theorem compiled_compLp_refinesS (coreProgId compProgId : Pubkey) (hCpi : VerifyCpiHandler)
    {track : List Pubkey} (hT : compProgId ∈ track) :
    RefinesStep (AbsRelS coreProgId track) (CompiledCompLpStep coreProgId compProgId hCpi)
      (PairStep AbstractLpStep InsQueueUpd) :=
  refines_pair (compiled_compLp_refines coreProgId compProgId hCpi) fun _ _ h => compiled_compLp_shares hT h
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompLpOps."
end Percolator.Verify.AbstractCompLpOps
