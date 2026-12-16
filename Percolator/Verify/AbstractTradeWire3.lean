/-
  Percolator.Verify.AbstractTradeWire3
  Discharges the remaining 2 of 6 `TradeOpsPres` obligations of
  `Percolator.Verify.TypedChainComposition.TradeOpsPres`, plus H2b per-opening-leg
  intermediate IM enforcement on the compiled `handleTradeWithMatcher`:
    1. `handleTrade_pres : HandlerPres w .trade` (Op 11)
    2. `handleTradeWithMatcher_pres : HandlerPres w .tradeWithMatcher` (Op 23)
    3. `handleTradeWithMatcher_h2b_im_enforced` (mode 0 & mode 4 intermediate IM)
-/
import Percolator.Verify.AbstractTradeWire3Op23
namespace Percolator.Verify.AbstractTradeWire3
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxCommitAuto
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.MathAuto (toNat_add_eq toNat_sub_eq toNat_mul_eq checkedAdd64_lift)
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open AbstractKernelInvPfl (closeCap_frame portfolioReads)
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedVaultWire (DirtyOK stepFacts_core)
open TypedArrayAuto
attribute [local svm_symexec_rule] step_kernelClock
section Op23Matcher
open CpiInvokeAuto
/-- Shared decomposition of compiled `handleTradeWithMatcher` under `AgaveTxBounds` + `CpiPolicyAgave`:
    drives both `handleTradeWithMatcher_pres` (`StepFacts`) and `handleTradeWithMatcher_h2b_im_enforced`! -/
theorem handleTradeWithMatcher_core_spec {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) : ∃
    (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState) (_hM7 : 7 ≤ metas.length), 1 ≤ k
    ∧ k ≤ MAX_LEGS ∧
    (∀ w : TypedWorld, w.progId = progId → w.Inv c → StepFacts w (.live .trade) c (commitTx c metas signers sPost)) ∧
    ((∃ extra : AccountView, cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5) extra
    ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨
    cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5) 0 0 request (((32 + k * 48) <<<
    8) ||| 1) beforeCpi = .ok () afterCpi) ∧ (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic =
    MAGIC_MRET ∧ (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
    (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧ MatcherSettlementIm
    ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1) ((fullBundle hB progId).dataPtr 3) args 0
    settlePre sPost ∧ AccountFrame c (commitTx c metas signers sPost) (fun key => key = (fullBundle hB progId).key ⟨1,
    by omega⟩ ∨ key = (fullBundle hB progId).key ⟨3, by omega⟩ ∨ ∃ a, c.accts key = some a ∧ ¬ IsPflAcct progId a) := by
  obtain ⟨c0, p0⟩ := op23_run_spec hB hPol hRun
  have hk1Nat : 1 ≤ c0.k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp c0.hk1
  have hMLen := c0.hMLen
  refine ⟨c0.k8.toUInt64, c0.reqSeq, c0.reqBuf, c0.ctxBuf, c0.sPrepCpi, c0.afterCpi, c0.settlePre,
    by omega, c0.hk1, c0.hk8, ?_, c0.hCpiWit, c0.hMag, c0.hStat, c0.hSeq, p0.hImTrace, p0.frame⟩
  rintro w rfl hInv
  obtain ⟨_, v, _, _, _, _, hv, hvSpec, _⟩ := id hInv
  refine commitTx_tradeStepFacts (fullBundle hB w.progId) (cpi := [5])
    (mktSlots := (List.finRange c0.k8.toUInt64.toNat).map fun idx => ⟨6 + idx.val, by omega⟩)
    c0.dex c0.taker c0.lp (p0.hDPreEq ▸ p0.hDOut) (p0.hP1Pre.trans p0.hP1Out)
    (p0.hP3Pre.trans p0.hP3Out) ?_ (c0.hSettleMemPre.trans_union p0.hLoopStack)
    (fun i hi => by simpa [Fin.ext_iff, Fin.exists_iff] using hi) ?_ hInv
  · intro im him
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp him
    exact ⟨c0.mkts j.val j.isLt, p0.hMktPreEq j.val j.isLt ▸ p0.hMktsOut j.val j.isLt⟩
  · intro i hi
    obtain rfl : i = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hi)
    refine ⟨fun hEq => ?_, ⟨c0.mcAcct, c0.hMcSome, c0.hMcOwnEq ▸ c0.hProg4Ne⟩, p0.hSlot5Magic⟩
    cases c0.hMcSome.symm.trans (hEq ▸ hv)
    exact c0.hNotSpl (c0.hMcOwnEq.symm.trans hvSpec.1)
theorem handleTradeWithMatcher_credit_spec {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) : ∃
    length : 7 ≤ metas.length, TradeCreditEvidence (fullBundle hB progId) sPost ⟨0, by omega⟩ ⟨1, by omega⟩
    ⟨3, by omega⟩ := by
  obtain ⟨c0, p0⟩ := op23_run_spec hB hPol hRun
  have hk1Nat : 1 ≤ c0.k8.toUInt64.toNat := UInt64.le_iff_toNat_le.mp c0.hk1
  have hMLen := c0.hMLen
  have fullCredit : TradeCreditFlow ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1)
      ((fullBundle hB progId).dataPtr 3) (fullBundle hB progId).sPre sPost 0 := by
    have credit := p0.hLoopCredit
    unfold TradeCreditFlow at credit ⊢
    rwa [p0.hDPreEq, p0.hLPreEq, p0.hRPreEq] at credit
  have noContext : ∀ a, (commitTx c metas signers sPost).accts ((fullBundle hB progId).key ⟨5, by omega⟩) = some a →
      ¬ IsPflAcct progId a := by
    intro a lookup live
    rcases p0.hSlot5Magic a lookup with small | magic
    · have size := live.2.1
      change a.data.size = 976 at size
      omega
    · exact (by decide : MAGIC_MRET ≠ MAGIC_PORTFOLIO) (magic.symm.trans live.2.2)
  exact ⟨by omega, credit_evidence_of_memory (fullBundle hB progId) (cpi := [5])
    (markets := (List.finRange c0.k8.toUInt64.toNat).map fun j => ⟨6 + j.val, by omega⟩)
    c0.dex c0.taker c0.lp (by simp [Fin.ext_iff]) (p0.hP1Pre.trans p0.hP1Out) (p0.hP3Pre.trans p0.hP3Out)
    c0.linkL c0.linkR fullCredit
    (fun i hi => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact c0.mkts j.val j.isLt)
    (c0.hSettleMemPre.trans_union p0.hLoopStack)
    (fun i hi => by simpa [Fin.ext_iff, Fin.exists_iff] using hi)
    (fun i hi => by
      obtain rfl : i = ⟨5, by omega⟩ := Fin.ext (List.mem_singleton.mp hi)
      exact ⟨⟨c0.mcAcct, c0.hMcSome, c0.hMcOwnEq ▸ c0.hProg4Ne⟩, noContext⟩)
    p0.frame⟩
/-- Shared unpacked prefix of `handleTrade` (Op 11): owns slots 0, 1, 2, 4, links portfolios to dex,
and exposes the remaining `tradeCore`/`tradeNettedCore` body. -/
theorem handleTrade_unpacked (progId : Pubkey) {c metas signers ix hCpi sPost} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) : ∃
    (len : 6 ≤ metas.length) (sMid : SvmState) (args : Ptr), Owned (fullBundle hB progId) ⟨0, by omega⟩ Dex.size
    MAGIC_DEX ∧ Owned (fullBundle hB progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET ∧ Owned (fullBundle hB progId)
    ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧ Owned (fullBundle hB progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧
    (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 2)).dex =
    (fullBundle hB progId).key ⟨0, by omega⟩ ∧
    (PortfolioHeader.read (fullBundle hB progId).sPre ((fullBundle hB progId).dataPtr 4)).dex =
    (fullBundle hB progId).key ⟨0, by omega⟩ ∧ SymExec.MemBelowSpOr (fullBundle hB progId).sPre sMid (fun _ => False) ∧
    StackStep (fullBundle hB progId).sPre sMid 88 ∧ sMid.slot = (fullBundle hB progId).sPre.slot ∧ (tradeNettedCore
    ((fullBundle hB progId).dataPtr 0) ((fullBundle hB progId).dataPtr 1) ((fullBundle hB progId).dataPtr 2)
    ((fullBundle hB progId).dataPtr 4) args sMid = .ok () sPost ∨ tradeCore ((fullBundle hB progId).dataPtr 0)
    ((fullBundle hB progId).dataPtr 1) ((fullBundle hB progId).dataPtr 2) ((fullBundle hB progId).dataPtr 4) args sMid =
    .ok () sPost) := by
  let b := fullBundle hB progId
  change handleTrade ACC_MEM_LO (b.sPreCpi hCpi) = .ok () sPost at hRun
  unfold handleTrade at hRun
  obtain ⟨accs, _, unpack, hRun⟩ := (bind_ok_iff ..).mp hRun
  unfold TradePrefixAccs.unpack at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, _, parse, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, len, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := (b.validInputWithCpi hCpi).parse6_ok parse
  rw [show b.specs.length = metas.length from txAccSpecs_length c metas signers] at len
  svm_symexec unpack 15 using [@AccountView.requireNonDup, @LeanSVM.requireNonDup]
  obtain ⟨_, _, dup, unpack⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, -⟩ := (AccountView.resolveDup_ok_iff ..).mp dup
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp unpack
  svm_symexec hRun 12
  svm_peel_body hRun with guards
  have canonical (i : Fin metas.length) := nonDup_of_marker_above hB progId i.isLt (s := b.sPreCpi hCpi)
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have dex : Owned b ⟨0, by omega⟩ Dex.size MAGIC_DEX :=
    .of_checks (canonical ⟨0, by omega⟩ hreq) (by decide) hrequireWritable howned howned_1 howned_2
  have market : Owned b ⟨1, by omega⟩ Market.size MAGIC_MARKET :=
    .of_checks (canonical ⟨1, by omega⟩ hreq_1) (by decide) hrequireWritable_1 howned_3 howned_1_1 howned_2_1
  have left : Owned b ⟨2, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨2, by omega⟩ hreq_2) (by decide) hrequireWritable_2 howned_4 howned_1_2 howned_2_2
  have right : Owned b ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO :=
    .of_checks (canonical ⟨4, by omega⟩ hreq_4) (by decide) hrequireWritable_3 howned_5 howned_1_3 howned_2_3
  obtain ⟨_, hRun⟩ := pureIteBind hRun
  have hLo : 3456 ≤ (b.sPreCpi hCpi).stackSp.toNat := (by decide : 3456 ≤ STACK_MEM_HI.toNat)
  have hHi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  svm_symexec +split hRun
  all_goals
    have hm : SymExec.MemBelowSpOr (b.sPreCpi hCpi) s₁₅ (fun _ => False) := by svm_frame_close
    have hMem : SymExec.MemBelowSpOr b.sPre s₁₅ (fun _ => False) :=
      fun x hx => (hm x hx).trans (congrFun (b.sPreCpi_mem hCpi) x)
    refine ⟨len, s₁₅, args, dex, market, left, right,
      checked_portfolio_dex_cpi b (i := ⟨2, by omega⟩) dex.nd hkey_1,
      checked_portfolio_dex_cpi b (i := ⟨4, by omega⟩) dex.nd hkey_2,
      hMem, hstack, hframe.slotEq, ?_⟩
    first | exact Or.inl hRun | exact Or.inr hRun
theorem handleTrade_core_spec (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) : ∃
    (len : 6 ≤ metas.length) (k : Nat), Owned (fullBundle hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX ∧ Owned
    (fullBundle hB w.progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET ∧ Owned (fullBundle hB w.progId) ⟨2, by omega⟩
    PflOff.size MAGIC_PORTFOLIO ∧ Owned (fullBundle hB w.progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧ TradeStep
    ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1) ((fullBundle hB w.progId).dataPtr 2)
    ((fullBundle hB w.progId).dataPtr 4) (fullBundle hB w.progId).sPre sPost k := by
  let b := fullBundle hB w.progId
  obtain ⟨len, sMid, args, dex, market, left, right, _, _, hMem, hSt, hSl, hBody⟩ :=
    handleTrade_unpacked w.progId hB hRun
  have qf := dataSlots_frame dex market left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have before := TradeStep.ofStack qf (Nat.le_refl _) hMem hSt hSl
  have room : StackRoom sMid 3368 :=
    ⟨Nat.le_trans (by decide : 3368 ≤ STACK_MEM_HI.toNat - 88) hSt.1, Nat.le_trans hSt.2 (Nat.le_refl _)⟩
  rcases hBody with hBody | hBody
  · exact ⟨len, _, dex, market, left, right, before.trans (tradeNettedCore_spec qf room hBody).1⟩
  · exact ⟨len, _, dex, market, left, right, before.trans (tradeCore_spec qf (room.mono (by decide)) hBody).1⟩
theorem handleTrade_credit_spec (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) : ∃
    (len : 6 ≤ metas.length) (k : Nat), Owned (fullBundle hB w.progId) ⟨0, by omega⟩ Dex.size MAGIC_DEX ∧ Owned
    (fullBundle hB w.progId) ⟨1, by omega⟩ Market.size MAGIC_MARKET ∧ Owned (fullBundle hB w.progId) ⟨2, by omega⟩
    PflOff.size MAGIC_PORTFOLIO ∧ Owned (fullBundle hB w.progId) ⟨4, by omega⟩ PflOff.size MAGIC_PORTFOLIO ∧ TradeStep
    ((fullBundle hB w.progId).dataPtr 0) ((fullBundle hB w.progId).dataPtr 1) ((fullBundle hB w.progId).dataPtr 2)
    ((fullBundle hB w.progId).dataPtr 4) (fullBundle hB w.progId).sPre sPost k ∧ TradeCreditEvidence
    (fullBundle hB w.progId) sPost ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ := by
  let b := fullBundle hB w.progId
  obtain ⟨len, k, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  obtain ⟨_, _, _, _, _, _, _, linkL, linkR, _⟩ := handleTrade_unpacked w.progId hB hRun
  have memory : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex market left right)
  have frame := trade_account_frame hB len dex market memory
  have evidence := credit_evidence_of_memory b (cpi := []) (markets := [⟨1, by omega⟩])
    dex left right (by simp [Fin.ext_iff]) body.effect.pl body.effect.ps linkL linkR body.credit
    (fun i hi => List.mem_singleton.mp hi ▸ market) (memory.weaken fun _ => Or.inr)
    (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hi ⊢
      omega) (fun _ h => nomatch h) frame
  exact ⟨len, k, dex, market, left, right, body, evidence⟩
/-- **Op 11 (`handleTrade`) obligation of `TradeOpsPres`. -/
theorem handleTrade_pres (w : TypedWorld) : HandlerPres w .trade := by
  intro c metas signers ix hCpi sPost hB hInv _ _ _ hRun _
  obtain ⟨len, k, dex, market, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  exact commitTx_tradeStepFacts b (mktSlots := [⟨1, by omega⟩]) (cpi := []) dex left right
    body.effect.dex body.effect.pl body.effect.ps (fun _ hm => List.mem_singleton.mp hm ▸ ⟨market, body.effect.mkt⟩)
    ((body.frame.to_memStackOr (Nat.le_refl _)).weaken fun _ h =>
      .inr (dataSlots_wall dex market left right _ h))
    (fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff] at hi ⊢
      omega)
    (fun _ h => nomatch h) hInv
/-- Op 23 chain-step preservation. -/
theorem handleTradeWithMatcher_pres (w : TypedWorld) : HandlerPres w .tradeWithMatcher := by
  intro c metas signers ix hCpi sPost hB hInv hPol _ _hSig hRun _
  obtain ⟨_, _, _, _, _, _, _, _, _, _, facts, _⟩ := handleTradeWithMatcher_core_spec hB hPol hRun
  obtain ⟨hd, hm, hp, auth⟩ := facts w rfl hInv
  exact ⟨hd, hm, hp, fun _ => auth rfl⟩
/-- **H2b Per-Opening-Leg Intermediate Margin Theorem** on compiled `handleTradeWithMatcher`:
    proves BOTH `mode = 0` (`PortImOk corePost long corePre.slot ∧ PortImOk corePost short corePre.slot`)
    AND `mode = 4` (`NettedOpenImEnforced market long short args corePre corePost`)
    are enforced after each opening leg BEFORE entering the next leg `(i + 1)`. -/
theorem handleTradeWithMatcher_h2b_im_enforced {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () sPost) : ∃
    (dex taker lp prog ctx : AccountView) (k seq : UInt64) (request args : Ptr)
    (beforeCpi afterCpi settlePre : SvmState), 1 ≤ k ∧ k ≤ MAX_LEGS ∧ ((∃ extra : AccountView, cpiCallMatcher prog ctx
    extra lp request (((32 + k * 48) <<< 8) ||| 3) beforeCpi = .ok () afterCpi) ∨ cpiCallMatcher prog ctx 0 0 request
    (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).magic = MAGIC_MRET ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).status = 0 ∧
    (MatcherRetHeader.read afterCpi (AccountView.dataPtr ctx)).seq = seq ∧
    Percolator.Verify.AbstractTradeAndLiqSpecs.MatcherSettlement (AccountView.dataPtr dex) (AccountView.dataPtr taker)
    (AccountView.dataPtr lp) args 0 settlePre sPost ∧ MatcherSettlementIm (AccountView.dataPtr dex)
    (AccountView.dataPtr taker) (AccountView.dataPtr lp) args 0 settlePre sPost := by
  obtain ⟨k, seq, request, args, beforeCpi, afterCpi, settlePre, _hM7, hk1, hk8, _,
    hCpiWit, hMag, hSt, hSeq, hIm, _⟩ :=
    handleTradeWithMatcher_core_spec hB hPol hRun
  exact ⟨_, _, _, _, _, k, seq, request, args, beforeCpi, afterCpi, settlePre,
    hk1, hk8, hCpiWit, hMag, hSt, hSeq, hIm.toMatcherSettlement, hIm⟩
end Op23Matcher
end Percolator.Verify.AbstractTradeWire3
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractTradeWire3."
