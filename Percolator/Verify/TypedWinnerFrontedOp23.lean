import Percolator.Verify.TypedWinnerFrontedOp23Core
import LeanSVM.Verify.Hygiene

/-!
Chain-level (`AccountDb` / `commitTx`) lift of compiled Op 23 (`Core.dispatch` `handleTradeWithMatcher`
with compiled `OracleAmmMatcher.entrypoint` CPI) closing a winning Long (`mode = 1`, `takerIsLong = 1`)
against a Short LP on a market with arbitrary `maxFrontBps` and `insFronted`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedOp23

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedReduceOnlyForward
open Percolator.Verify.TypedReduceOnlyOffMark
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedEntrypointDispatch
open Percolator.Verify.TypedTradeWire3 (QuadFrame QuadWall)
open Percolator.Verify.TypedAdlReduceMath Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedOp23BatchDispatch Percolator.Verify.TypedOp23OracleAmmQuote
open Percolator.Verify.TypedOp23OracleAmmDispatch Percolator.Verify.TypedOp23SettledDeltas
open Percolator.Verify.TypedOp23SettledMath Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedOp23SettledDispatchOffer
open Percolator.Verify.TypedOp23SettledOracleAmmHyps
open Percolator.Verify.TypedOp23LpGrowTwoTxLink
open Percolator.Verify.TypedVaultLpOracleAmmFront
open Percolator.Verify.TypedWinnerFrontedOp23Helpers
open Percolator.Verify.TypedWinnerFrontedOp23Core

/-- Canonical `TxSlotBundle` for single-market Op 23 against `OracleAmmMatcher`. -/
def op23Bundle {c0 : Chain}
    {pid dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} (hc0 : ChainDataBounded c0)
    (hDistinct : [dexKey, pflWKey, ownerWKey, lpPflKey, matcherProgKey, matcherCtxKey, mktKey, feedKey].Nodup)
    (hIxSz : ix.size ≤ PACKET_DATA_SIZE) :
    TxSlotBundle c0 (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey)
      [ownerWKey] ix pid 8 :=
  AgaveConstructiveStep.ofChainDataBounded (progId := pid)
    (metas := op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey)
    (signers := [ownerWKey]) hc0 (by simp [op23AmmMetas, MAX_TX_ACCOUNTS]) hIxSz hDistinct

private theorem op23_extract_readbacks
    {c0 : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {dexKey pflWKey lpPflKey mktKey : Pubkey}
    {hCpi : VerifyCpiHandler} {d0 m0 fW0 fLp0 : ChainAcct}
    {dData mData wData lpData : Ptr} {fq px curSlot : UInt64}
    {D : Dex} {M : Market} {HL HS : PortfolioHeader} {LL LS : Leg} {slotL slotS : UInt64}
    {sCore t1 : SvmState}
    (b : TxSlotBundle c0 metas sg ix pid 8) (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hk0 : b.key ⟨0, by decide⟩ = dexKey) (hk1 : b.key ⟨1, by decide⟩ = pflWKey)
    (hk3 : b.key ⟨3, by decide⟩ = lpPflKey) (hk6 : b.key ⟨6, by decide⟩ = mktKey)
    (hDf : DataFrame b op23Dirty t1) (hPreMemEq : (b.sPreCpi hCpi).mem = b.sPre.mem)
    (hPreCoreMc : MemStackOr (b.sPreCpi hCpi) sCore (dirtyData b [⟨5, by decide⟩]))
    (hA0 : b.acct ⟨0, by decide⟩ = d0) (hA1 : b.acct ⟨1, by decide⟩ = fW0)
    (hA3 : b.acct ⟨3, by decide⟩ = fLp0) (hA6 : b.acct ⟨6, by decide⟩ = m0)
    (hSz : d0.data.size = Dex.size.toNat ∧ fW0.data.size = portfolioLayout.totalSize.toNat ∧
      fLp0.data.size = portfolioLayout.totalSize.toNat ∧ m0.data.size = Market.size.toNat)
    (hFd : dData = b.dataPtr 0) (hFt : wData = b.dataPtr 1)
    (hFlp : lpData = b.dataPtr 3) (hFm : mData = b.dataPtr 6)
    (hiL : slotL.toNat < 8)
    (hOut : SettledTradeOutcome dData mData wData lpData fq px curSlot D M HL HS LL LS slotL slotS t1)
    (hSibL : ∀ j : UInt64, j.toNat < 8 → j ≠ slotL →
      Leg.read t1 (legPtrAt wData j) = Leg.read sCore (legPtrAt wData j)) :
    let c1 := commitTx c0 metas sg t1
    ∃ d1 m1 fW1 fLp1,
      c1.accts dexKey = some d1 ∧ c1.accts mktKey = some m1 ∧
      c1.accts pflWKey = some fW1 ∧ c1.accts lpPflKey = some fLp1 ∧
      d1.owner = d0.owner ∧ m1.owner = m0.owner ∧ fW1.owner = fW0.owner ∧ fLp1.owner = fLp0.owner ∧
      d1.data.size = d0.data.size ∧ m1.data.size = m0.data.size ∧
      fW1.data.size = fW0.data.size ∧ fLp1.data.size = fLp0.data.size ∧
      Dex.readBytes d1.data = postTradeDex D M HL HS LL LS ∧
      Market.readBytes m1.data = postTradeMkt M HL HS LL LS fq ∧
      PortfolioHeader.readBytes fW1.data = postTradeHdrL M HL HS LL LS fq px curSlot ∧
      portfolioLayout.readSlotBytes fW1.data slotL.toNat = postTradeLegL M HL HS LL LS fq curSlot ∧
      (∀ j, j < 8 → j ≠ slotL.toNat →
        portfolioLayout.readSlotBytes fW1.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
      PortfolioHeader.readBytes fLp1.data = postTradeHdrS M HL HS LL LS fq px curSlot := by
  have rb0 := hDf.readback ⟨0, by decide⟩ (by simp [op23Dirty])
  have rb1 := hDf.readback ⟨1, by decide⟩ (by simp [op23Dirty])
  have rb3 := hDf.readback ⟨3, by decide⟩ (by simp [op23Dirty])
  have rb6 := hDf.readback ⟨6, by decide⟩ (by simp [op23Dirty])
  refine ⟨_, _, _, _, hk0 ▸ rb0.lookup, hk6 ▸ rb6.lookup, hk1 ▸ rb1.lookup, hk3 ▸ rb3.lookup,
    rb0.owner_eq.trans (congrArg ChainAcct.owner hA0),
    rb6.owner_eq.trans (congrArg ChainAcct.owner hA6),
    rb1.owner_eq.trans (congrArg ChainAcct.owner hA1),
    rb3.owner_eq.trans (congrArg ChainAcct.owner hA3),
    rb0.data_size_eq.trans (congrArg (fun a => a.data.size) hA0),
    rb6.data_size_eq.trans (congrArg (fun a => a.data.size) hA6),
    rb1.data_size_eq.trans (congrArg (fun a => a.data.size) hA1),
    rb3.data_size_eq.trans (congrArg (fun a => a.data.size) hA3),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := rb0.readStruct (svm_codec Dex) (hA0 ▸ Nat.le_of_eq hSz.1.symm)
    rw [← hFd] at h
    exact h.trans hOut.1
  · have h := rb6.readStruct (svm_codec Market) (hA6 ▸ Nat.le_of_eq hSz.2.2.2.symm)
    rw [← hFm] at h
    exact h.trans hOut.2.1
  · have h := rb1.readStruct (svm_codec PortfolioHeader)
      (hA1 ▸ Nat.le_trans (by decide) (Nat.le_of_eq hSz.2.1.symm))
    rw [← hFt] at h
    exact h.trans hOut.2.2.1
  · have h := leg_readback_eq rb1 (hA1 ▸ Nat.le_of_eq hSz.2.1.symm) hiL
    rw [UInt64.ofNat_toNat, ← hFt] at h
    exact h.trans hOut.2.2.2.2.1
  · intro j hj hNe
    have h := leg_readback_eq rb1 (hA1 ▸ Nat.le_of_eq hSz.2.1.symm) hj
    have hJ : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hj (by decide))
    have hNeU : UInt64.ofNat j ≠ slotL := fun heq => hNe (hJ.symm.trans (congrArg UInt64.toNat heq))
    have hPreL := (portfolioLayout.readBytes_pre b (hNd ⟨1, by decide⟩)
      (hA1 ▸ Nat.le_of_eq hSz.2.1.symm)).2.1 j hj
    rw [h, ← hFt, hSibL (UInt64.ofNat j) (hJ.symm ▸ hj) hNeU, hFt,
      leg_read_pre_of_mcFrame b hNd hPreMemEq (hA1 ▸ hSz.2.1) hPreCoreMc hj, ← hA1]
    exact hPreL.symm
  · have h := rb3.readStruct (svm_codec PortfolioHeader)
      (hA3 ▸ Nat.le_trans (by decide) (Nat.le_of_eq hSz.2.2.1.symm))
    rw [← hFlp] at h
    exact h.trans hOut.2.2.2.1

/-- Chain-level compiled Op 23 (`handleTradeWithMatcher` + compiled `OracleAmmMatcher.entrypoint` CPI)
    closing a winning Long (`mode = 1`, `takerIsLong = 1`) against a Short LP on a market with
    arbitrary `maxFrontBps` and `insFronted`, lifting directly to `commitTx`. -/
theorem op23_oracleAmm_close_commit_step
    {c0 : Chain} {pid dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {d0 m0 fW0 fLp0 : ChainAcct}
    {ammCtx : Ptr} {sM sC tAmm : SvmState} {f : MatcherFront} {px fq : UInt64}
    (b : TxSlotBundle c0 (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey
      matcherCtxKey mktKey feedKey) [ownerWKey] ix pid 8)
    (hNd : ∀ i : Fin 8, b.nonDup i = true)
    (hc0 : ChainDataBounded c0) (hIxSz : ix.size ≤ PACKET_DATA_SIZE)
    (hd0 : c0.accts dexKey = some d0) (hfW0 : c0.accts pflWKey = some fW0)
    (hfLp0 : c0.accts lpPflKey = some fLp0) (hm0 : c0.accts mktKey = some m0)
    (hSz : d0.data.size = Dex.size.toNat ∧ fW0.data.size = portfolioLayout.totalSize.toNat ∧
      fLp0.data.size = portfolioLayout.totalSize.toNat ∧ m0.data.size = Market.size.toNat)
    (hMcSz : AmmOff.size.toNat ≤ (b.acct ⟨5, by decide⟩).data.size)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = IxOp.tradeWithMatcher)
    (front : matcherFront ACC_MEM_LO (b.sPreCpi hCpi) = .ok f sM)
    (syscall : sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM = .ok 0 sC)
    (hCpiFrame : MemStackOr sM sC (dirtyData b [⟨5, by decide⟩]))
    (retAgree : sC.readU32 (f.mcData + AmmOff.magic) = tAmm.readU32 (ammCtx + AmmOff.magic) ∧
      sC.readU32 (f.mcData + AmmOff.status) = tAmm.readU32 (ammCtx + AmmOff.status) ∧
      sC.readU64 (f.mcData + AmmOff.seq) = tAmm.readU64 (ammCtx + AmmOff.seq) ∧
      sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
      sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq)
    (ammHdr : tAmm.readU32 (ammCtx + AmmOff.magic) = MAGIC_MRET ∧
      tAmm.readU32 (ammCtx + AmmOff.status) = 0 ∧
      tAmm.readU64 (ammCtx + AmmOff.seq) = f.reqSeq ∧
      tAmm.readU64 (ammCtx + AmmOff.quotesBase) = px ∧
      tAmm.readU64 (ammCtx + (AmmOff.quotesBase + 8)) = fq)
    (tail : SettledMatcherTailReady f sC px fq)
    (hMode : tail.offer.mode = 1) (hSide : tail.offer.takerIsLong = 1)
    (hMkt : AccountView.dataPtr tail.offer.mkt = b.dataPtr 6)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 1)
    (H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      f.takerData f.lpData tail.offer.argsBuf tail.sCore) :
    let metas := op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey
    let s0 := b.sPreCpi hCpi
    ∃ t1 : SvmState,
      handleTradeWithMatcher ACC_MEM_LO s0 = .ok () t1 ∧
      Core.dispatch ACC_MEM_LO s0 = .ok () t1 ∧
      Core.entrypoint ACC_MEM_LO s0 = (0, t1) ∧
      let c1 := commitTx c0 metas [ownerWKey] t1
      ChainDataBounded c1 ∧
      (∃ d1 m1 fW1 fLp1,
        c1.accts dexKey = some d1 ∧ c1.accts mktKey = some m1 ∧
        c1.accts pflWKey = some fW1 ∧ c1.accts lpPflKey = some fLp1 ∧
        d1.owner = d0.owner ∧ m1.owner = m0.owner ∧ fW1.owner = fW0.owner ∧ fLp1.owner = fLp0.owner ∧
        d1.data.size = d0.data.size ∧ m1.data.size = m0.data.size ∧
        fW1.data.size = fW0.data.size ∧ fLp1.data.size = fLp0.data.size ∧
        Dex.readBytes d1.data = postTradeDex H.D H.M H.HL H.HS H.LL H.LS ∧
        Market.readBytes m1.data = postTradeMkt H.M H.HL H.HS H.LL H.LS fq ∧
        PortfolioHeader.readBytes fW1.data = postTradeHdrL H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot ∧
        portfolioLayout.readSlotBytes fW1.data H.slotL.toNat =
          postTradeLegL H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot ∧
        (∀ j, j < 8 → j ≠ H.slotL.toNat →
          portfolioLayout.readSlotBytes fW1.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
        PortfolioHeader.readBytes fLp1.data = postTradeHdrS H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot) ∧
      (∀ k, k ≠ dexKey → k ≠ pflWKey → k ≠ lpPflKey → k ≠ matcherCtxKey → k ≠ mktKey →
        c1.accts k = c0.accts k) := by
  dsimp only
  have hA0 : b.acct ⟨0, by decide⟩ = d0 := by
    change c0.acctOrEmpty dexKey = d0
    unfold Chain.acctOrEmpty
    rw [hd0]
  have hA1 : b.acct ⟨1, by decide⟩ = fW0 := by
    change c0.acctOrEmpty pflWKey = fW0
    unfold Chain.acctOrEmpty
    rw [hfW0]
  have hA3 : b.acct ⟨3, by decide⟩ = fLp0 := by
    change c0.acctOrEmpty lpPflKey = fLp0
    unfold Chain.acctOrEmpty
    rw [hfLp0]
  have hA6 : b.acct ⟨6, by decide⟩ = m0 := by
    change c0.acctOrEmpty mktKey = m0
    unfold Chain.acctOrEmpty
    rw [hm0]
  obtain ⟨hFd, hFt, hFlp, hFmc, hFrontMem⟩ := front_ptrs_of_bundle b (by simp [op23AmmMetas]) front
  have hCtxSpan : SpanValid f.mcData AmmOff.size := by
    have hSp5 := (b.slot_spanValid (hNd ⟨5, by decide⟩)).1
    have hSzLt : (b.acct ⟨5, by decide⟩).data.size < 2 ^ 64 := by
      have := b.hB.2.1 (b.accMeta ⟨5, by decide⟩) (List.getElem_mem (by simp [op23AmmMetas]))
      change (b.acct ⟨5, by decide⟩).data.size + _ < _ at this
      omega
    have hEnd := hSp5.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at hEnd
    exact ⟨hFmc ▸ hSp5.1, hFmc ▸ (Nat.lt_of_le_of_lt (Nat.add_le_add_left hMcSz _) hEnd)⟩
  have hValid := b.validInputWithCpi hCpi
  have hIxLenNat : (UInt64.ofNat ix.size).toNat = ix.size :=
    UInt64.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt hIxSz (by decide))
  have hOpMem : (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 23 :=
    bundle_ix0_eq b hLen hOp
  obtain ⟨t1, hHandler, hDisp, hEntry, hWrMem, hCoreMem, hOut', hQtyEq, hPxEq, hSibL'⟩ :=
    op23_dispatch_abstract front syscall hCtxSpan retAgree ammHdr tail hMode hSide hQuoteOk H
      hValid.parseIxOnly_valid (hIxLenNat.symm ▸ hLen) hOpMem
  rw [hQtyEq, hPxEq] at hOut'
  have hPreCoreMc : MemStackOr (b.sPreCpi hCpi) tail.sCore (dirtyData b [⟨5, by decide⟩]) :=
    (hFrontMem.weaken (fun _ => False.elim)).trans_same
      (hCpiFrame.trans_same ((tail.frame.trans_same hWrMem).weaken (fun _ => False.elim)))
  have hPreCoreMem : MemStackOr (b.sPreCpi hCpi) tail.sCore (dirtyData b op23Dirty) :=
    hPreCoreMc.weaken (fun x ⟨i, hi, hnd, hIn⟩ => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      refine ⟨i, ?_, hnd, hIn⟩
      simp only [op23Dirty, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hi]
      exact Or.inr (Or.inr (Or.inr (Or.inl trivial))))
  have hCoreDirty : MemStackOr tail.sCore t1 (dirtyData b op23Dirty) := fun x hx =>
    hCoreMem x (fun h => hx (h.elim Or.inl (fun hw => Or.inr (by
      rw [hFd, hFt, hFlp, hMkt] at hw
      exact quadWall_sub_dirty b hNd (hA0 ▸ Nat.le_of_eq hSz.1.symm)
        (hA1 ▸ Nat.le_of_eq hSz.2.1.symm) (hA3 ▸ Nat.le_of_eq hSz.2.2.1.symm)
        (hA6 ▸ Nat.le_of_eq hSz.2.2.2.symm) hw))))
  have hPreMemEq : (b.sPreCpi hCpi).mem = b.sPre.mem :=
    serializeTxWithCpi_mem c0 _ [ownerWKey] ix pid hCpi
  have hDf := TxCommitFrame.of_memStackOr (sPre := b.sPreCpi hCpi) (b := b) (dirty := op23Dirty)
    hPreMemEq (hPreCoreMem.trans_same hCoreDirty) (op23_writable b hNd) (op23_absent b)
  obtain ⟨d1, m1, fW1, fLp1, hRb⟩ :=
    op23_extract_readbacks b hNd rfl rfl rfl rfl hDf hPreMemEq hPreCoreMc hA0 hA1 hA3 hA6 hSz
      hFd hFt hFlp hMkt H.hiL hOut' hSibL'
  have hUnch : ∀ k, k ≠ dexKey → k ≠ pflWKey → k ≠ lpPflKey → k ≠ matcherCtxKey → k ≠ mktKey →
      (commitTx c0 (op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey
        mktKey feedKey) [ownerWKey] t1).accts k = c0.accts k := by
    intro k hk0 hk1 hk3 hk5 hk6
    apply hDf.unchanged
    simp only [dirtyKeys, op23Dirty, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    exact ⟨hk0, hk1, hk3, hk5, hk6⟩
  exact ⟨t1, hHandler, hDisp, hEntry, hDf.chainDataBounded hc0, ⟨d1, m1, fW1, fLp1, hRb⟩, hUnch⟩

#print axioms op23_oracleAmm_close_commit_step
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedOp23."

end Percolator.Verify.TypedWinnerFrontedOp23
