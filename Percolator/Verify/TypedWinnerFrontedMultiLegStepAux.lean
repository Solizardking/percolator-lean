import Percolator.Verify.TypedWinnerFrontedMultiLegFixture
import Percolator.Verify.TypedVaultLpOracleAmmHandler
import LeanSVM.Verify.Hygiene

/-!
Shared single-pass post-CPI kernel checker (`op23PostCpiChecks` + `op23PostCpiChecks_elim`),
CPI writeback frame (`cpiFrame_of_allowed_gen`), and `QuadFrame` helpers for Issue #168
multi-leg witnesses (both long-taker and short-taker).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedMultiLegStepAux

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedTradeWire3 (QuadFrame)
open Percolator.Verify.TypedWinnerFrontedOp23Helpers Percolator.Verify.TypedWinnerFrontedOp23

/-- Single-pass boolean check for all post-CPI obligations (`mMcRet`, `mSetup_ok`, `mRead_ok`,
    `mWrite_ok`, `mPtrs_eq`, `mTailVals`) so `OracleAmmMatcher.dispatch` is evaluated once. -/
def op23PostCpiChecks (f : MatcherFront) (sC : SvmState) (px fq : UInt64) (side : UInt8)
    (longPtr shortPtr : Ptr) : Bool :=
  (sC.readU32 (f.mcData + AmmOff.magic) == MAGIC_MRET) &&
  (sC.readU32 (f.mcData + AmmOff.status) == 0) &&
  (sC.readU64 (f.mcData + AmmOff.seq) == f.reqSeq) &&
  (sC.readU64 (f.mcData + AmmOff.quotesBase) == px) &&
  (sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) == fq) &&
  decide (80 ≤ sC.stackSp.toNat) && decide (sC.stackSp.toNat ≤ STACK_MEM_HI.toNat) &&
  decide (f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat) &&
  decide (sC.stackSp.toNat ≤ f.ctxBuf.toNat) &&
  (sC.slot == 100) &&
  match matcherBackSetup f sC with
  | .err _ _ => false
  | .ok () sL =>
    (sL.slot == sC.slot) &&
    decide (sL.stackSp.toNat ≤ sC.stackSp.toNat) &&
    decide (752 ≤ sL.stackSp.toNat) && decide (sL.stackSp.toNat ≤ STACK_MEM_HI.toNat) &&
    (sL.stackSp.toNat % 8 == 0) &&
    match matcherOfferRead f.ctxBuf 0 sL with
    | .err _ _ => false
    | .ok o _ =>
      (o.mcData == f.mcData) && (o.k == 1) &&
      (o.mode == 1) && (o.takerIsLong == side) &&
      (o.maxQty == fq) && (o.limitPrice == 0) &&
      decide (o.argsBuf.toNat + 40 ≤ sC.stackSp.toNat) &&
      (o.argsBuf == sC.stackSp - 40 - 40) &&
      (f.dData == ACC_MEM_LO + 96) &&
      (f.takerData == ACC_MEM_LO + 10568) &&
      (f.lpData == ACC_MEM_LO + 32216) &&
      (f.mcData == ACC_MEM_LO + 53864) &&
      (AccountView.dataPtr o.mkt == ACC_MEM_LO + 66056) &&
      (AccountView.keyPtr o.mkt == ACC_MEM_LO + 65976) &&
      (offerLongPfl f.takerData f.lpData o.mode o.takerIsLong == longPtr) &&
      (offerShortPfl f.takerData f.lpData o.mode o.takerIsLong == shortPtr) &&
      match matcherOfferWrite o px fq sL with
      | .err _ _ => false
      | .ok () _ => true

/-- Generic CPI writeback frame from `oracleAmmWriteAllowed` bounds on a `TxSlotBundle`. -/
theorem cpiFrame_of_allowed_gen {c0 : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c0 metas sg ix pid 8)
    (hNd5 : b.nonDup ⟨5, by decide⟩ = true)
    {sM sC cs' : SvmState} {f : MatcherFront}
    (hSys : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hCallEq :
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      sM.cpiHandler sM.mem inv = (0, fun x =>
        if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
          commitCpiCalleeWritable sM.mem inv cs' x
        else sM.mem x))
    (hWrBounds :
      let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
        sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
      inv.infos.all (fun info =>
        !cpiMetaAllowsWrite sM.mem inv info ||
        (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true)
    (hB5 : b.dataPtr 5 = ACC_MEM_LO + 53864)
    (hSz5 : (b.acct ⟨5, by decide⟩).data.size = 1856) :
    MemStackOr sM sC (dirtyData b [⟨5, by decide⟩]) := by
  let inv := decodeCpiInvocation sM.mem f.wire.1 f.wire.2.1 f.wire.2.2 0 0
    sM.callerProgramId sM.txDataAllocated sM.callerSlotPrivileges
  obtain ⟨_, _, _, proposal, hCall, _, _, _, _, hWb, _, _⟩ :=
    sysInvokeSignedC_ok0_elim _ _ _ _ _ sM sC hSys
  have hPropEq : proposal = fun x =>
      if TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x then
        commitCpiCalleeWritable sM.mem inv cs' x
      else sM.mem x :=
    (Prod.mk.inj (hCall.symm.trans hCallEq)).2
  intro x hx
  have hNotDirty : ¬ dirtyData b [⟨5, by decide⟩] x := (not_or.mp hx).2
  have hNotAllow : TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed sM.mem inv x = false := by
    unfold TypedVaultLpOracleAmmHandler.oracleAmmWriteAllowed
    rw [List.any_eq_false]
    intro info hMem hT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hT
    dsimp only at hWrBounds
    have hAll := List.all_eq_true.mp hWrBounds info hMem
    change (!cpiMetaAllowsWrite sM.mem inv info ||
      (info.dataPtr == ACC_MEM_LO + 53864 && info.dataLen == 1856)) = true at hAll
    simp only [hT.1.1, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hAll
    apply hNotDirty
    refine ⟨⟨5, by decide⟩, List.mem_cons_self, hNd5, ?_⟩
    unfold inSpanNat at hT ⊢
    rw [hB5, hSz5]
    rw [hAll.1, hAll.2] at hT
    exact hT.2
  rw [hWb]
  split
  · rw [hPropEq]
    dsimp only
    rw [hNotAllow]
    rfl
  · rfl

theorem frameSetup_aux_gen {f : MatcherFront} {sC sL : SvmState}
    (h1 : 80 ≤ sC.stackSp.toNat) (h2 : sC.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h3 : f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat)
    (hSetup : matcherBackSetup f sC = .ok () sL) :
    MemStackOr sC sL (fun _ => False) :=
  fun x hx =>
    (TypedVaultLpOracleAmmHandler.matcherBackSetup_above_stack_mem h1 h2 h3 hSetup).1 x
      (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))

theorem quadFrame_val_gen :
    QuadFrame (ACC_MEM_LO + 96) (ACC_MEM_LO + 66056) (ACC_MEM_LO + 10568) (ACC_MEM_LO + 32216) :=
  ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   Or.inl (by decide)⟩

theorem quadFrame_val_swap :
    QuadFrame (ACC_MEM_LO + 96) (ACC_MEM_LO + 66056) (ACC_MEM_LO + 32216) (ACC_MEM_LO + 10568) :=
  ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    Or.inl (by decide), Or.inl (by decide), Or.inr (by decide)⟩,
   Or.inr (by decide)⟩

theorem matcherOfferRead_state_eq {ctx i : UInt64} {s s' : SvmState} {o : MatcherOffer}
    (hr : matcherOfferRead ctx i s = .ok o s') : s' = s := by
  unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8 at hr
  simp only [Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure] at hr
  injection hr with _ hs'
  exact hs'.symm

/-- Unpacks `op23PostCpiChecks` into all post-CPI proof obligations in O(1) without re-evaluating CPI. -/
theorem op23PostCpiChecks_elim {f : MatcherFront} {sC : SvmState} {px fq : UInt64} {side : UInt8}
    {longPtr shortPtr : Ptr}
    (h : op23PostCpiChecks f sC px fq side longPtr shortPtr = true) :
    let sL := match matcherBackSetup f sC with | .ok _ s => s | .err _ s => s
    let o := match matcherOfferRead f.ctxBuf 0 sL with | .ok o _ => o | .err _ _ => ⟨0,0,0,0,0,0,0,0,0,0⟩
    let sK := match matcherOfferWrite o px fq sL with | .ok _ s => s | .err _ s => s
    (sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
     sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
     sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧
     sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
     sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq) ∧
    matcherBackSetup f sC = .ok () sL ∧
    matcherOfferRead f.ctxBuf 0 sL = .ok o sL ∧
    matcherOfferWrite o px fq sL = .ok () sK ∧
    (f.dData = ACC_MEM_LO + 96 ∧ f.takerData = ACC_MEM_LO + 10568 ∧
     f.lpData = ACC_MEM_LO + 32216 ∧ f.mcData = ACC_MEM_LO + 53864 ∧
     AccountView.dataPtr o.mkt = ACC_MEM_LO + 66056 ∧
     o.mode = 1 ∧ o.takerIsLong = side ∧ o.maxQty = fq ∧ o.limitPrice = 0) ∧
    (80 ≤ sC.stackSp.toNat ∧ sC.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
     f.ctxBuf.toNat + 40 ≤ STACK_MEM_HI.toNat ∧
     sL.slot = sC.slot ∧ o.mcData = f.mcData ∧ o.k = 1 ∧
     sL.stackSp.toNat ≤ sC.stackSp.toNat ∧
     752 ≤ sL.stackSp.toNat ∧ sL.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
     sL.stackSp.toNat % 8 = 0 ∧
     sC.stackSp.toNat ≤ f.ctxBuf.toNat ∧
     o.argsBuf.toNat + 40 ≤ sC.stackSp.toNat ∧
     o.argsBuf = sC.stackSp - 40 - 40 ∧
     f.dData = ACC_MEM_LO + 96 ∧ AccountView.dataPtr o.mkt = ACC_MEM_LO + 66056 ∧
     offerLongPfl f.takerData f.lpData o.mode o.takerIsLong = longPtr ∧
     offerShortPfl f.takerData f.lpData o.mode o.takerIsLong = shortPtr ∧
     sC.slot = 100 ∧ AccountView.keyPtr o.mkt = ACC_MEM_LO + 65976) := by
  unfold op23PostCpiChecks at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, hRest⟩ := h
  cases hS : matcherBackSetup f sC with
  | err _ _ =>
    rw [hS] at hRest
    exact Bool.noConfusion hRest
  | ok u sL =>
    cases u
    rw [hS] at hRest
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRest
    obtain ⟨⟨⟨⟨⟨h11, h12⟩, h13⟩, h14⟩, h15⟩, hRest2⟩ := hRest
    cases hR : matcherOfferRead f.ctxBuf 0 sL with
    | err _ _ =>
      rw [hR] at hRest2
      exact Bool.noConfusion hRest2
    | ok o sL' =>
      have hsL' := matcherOfferRead_state_eq hR
      rw [hsL'] at hR
      rw [hR] at hRest2
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hRest2
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h16, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩, h25⟩,
        h26⟩, h27⟩, h28⟩, h29⟩, h30⟩, h31⟩, hRest3⟩ := hRest2
      cases hW : matcherOfferWrite o px fq sL with
      | err _ _ =>
        rw [hW] at hRest3
        exact Bool.noConfusion hRest3
      | ok u sK =>
        cases u
        simp only [hR, hW]
        exact ⟨⟨h1, h2, h3, h4, h5⟩, trivial, trivial, trivial,
          ⟨h24, h25, h26, h27, h28, h18, h19, h20, h21⟩,
          ⟨h6, h7, h8, h11, h16, h17, h12, h13, h14, h15, h9, h22, h23, h24, h28, h30, h31, h10, h29⟩⟩

#print axioms op23PostCpiChecks_elim
#print axioms cpiFrame_of_allowed_gen
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedMultiLegStepAux."

end Percolator.Verify.TypedWinnerFrontedMultiLegStepAux
