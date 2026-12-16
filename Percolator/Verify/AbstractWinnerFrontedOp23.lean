import Percolator.Verify.AbstractWinnerFrontedOp23Core
import Percolator.Verify.AbstractLiveWinnerRealize
import LeanSVM.Verify.Hygiene

/-!
Chain-level (`AccountDb` / `commitTx`) lift of compiled Op 23 (`handleTradeWithMatcher` +
compiled `OracleAmmMatcher.entrypoint` CPI) for `mode = 1` and BOTH taker directions
(`takerIsLong = 1` and `0`), plus post-trade metadata preservation and fronting-slice arithmetic
(Issues #162 and #168).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractWinnerFrontedOp23

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractReduceOnlyCoreHelpers
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedAdlReduceMath
open Percolator.Verify.AbstractOp23SettledDeltas Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.AbstractOp23SettledOracleAmmHyps
open Percolator.Verify.AbstractVaultLpOracleAmmFront
open Percolator.Verify.AbstractLiveRefresh Percolator.Verify.AbstractLiveWinnerRealize
open Percolator.Verify.AbstractWinnerFrontedOp23Core

/-- Chain-level compiled Op 23 (`handleTradeWithMatcher` + `OracleAmmMatcher.entrypoint` CPI)
    closing a winning Long (`takerIsLong = 1`) OR Short (`takerIsLong = 0`) leg in `mode = 1`
    against an AMM LP on a market with arbitrary `maxFrontBps` and `insFronted`. -/
theorem op23_oracleAmm_close_both_sides_commit_step
    {c0 : Chain} {pid dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey : Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {d0 m0 fW0 fLp0 : ChainAcct}
    {sM sC : SvmState} {f : MatcherFront} {px fq : UInt64}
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
    (mcRet : sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧
      sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
      sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧
      sC.readU64 (f.mcData + AmmOff.quotesBase) = px ∧
      sC.readU64 (f.mcData + (AmmOff.quotesBase + 8)) = fq)
    (tail : SettledMatcherTailReady f sC px fq)
    (hMode : tail.offer.mode = 1)
    (hSide : tail.offer.takerIsLong = 1 ∨ tail.offer.takerIsLong = 0)
    (hMkt : AccountView.dataPtr tail.offer.mkt = b.dataPtr 6)
    (hQuoteOk : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat ∧ 0 < fq.toNat ∧
      fq.toNat ≤ tail.offer.maxQty.toNat ∧ offerLimitOk px tail.offer.limitPrice 1 tail.offer.takerIsLong)
    (H : SettledMultiHyps 752 1 f.dData (AccountView.dataPtr tail.offer.mkt)
      (offerLongPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      (offerShortPfl f.takerData f.lpData 1 tail.offer.takerIsLong)
      tail.offer.argsBuf tail.sCore) :
    let metas := op23AmmMetas dexKey pflWKey ownerWKey lpPflKey matcherProgKey matcherCtxKey mktKey feedKey
    let s0 := b.sPreCpi hCpi
    let side := tail.offer.takerIsLong
    let slotT := if side = 1 then H.slotL else H.slotS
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
        PortfolioHeader.readBytes fW1.data =
          postTradeTakerHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot side ∧
        portfolioLayout.readSlotBytes fW1.data slotT.toNat =
          postTradeTakerLeg H.M H.HL H.HS H.LL H.LS fq tail.sCore.slot side ∧
        (∀ j, j < 8 → j ≠ slotT.toNat →
          portfolioLayout.readSlotBytes fW1.data j = portfolioLayout.readSlotBytes fW0.data j) ∧
        PortfolioHeader.readBytes fLp1.data =
          postTradeLpHdr H.M H.HL H.HS H.LL H.LS fq px tail.sCore.slot side) ∧
      (∀ k, k ≠ dexKey → k ≠ pflWKey → k ≠ lpPflKey → k ≠ matcherCtxKey → k ≠ mktKey →
        c1.accts k = c0.accts k) := by
  dsimp only
  have hAcct (i : Fin 8) (k : Pubkey) (a : ChainAcct) (hk : b.key i = k) (ha : c0.accts k = some a) :
      b.acct i = a := by
    change c0.acctOrEmpty (b.key i) = a
    unfold Chain.acctOrEmpty
    rw [hk, ha]
  have hA0 : b.acct ⟨0, by decide⟩ = d0 := hAcct ⟨0, by decide⟩ dexKey d0 rfl hd0
  have hA1 : b.acct ⟨1, by decide⟩ = fW0 := hAcct ⟨1, by decide⟩ pflWKey fW0 rfl hfW0
  have hA3 : b.acct ⟨3, by decide⟩ = fLp0 := hAcct ⟨3, by decide⟩ lpPflKey fLp0 rfl hfLp0
  have hA6 : b.acct ⟨6, by decide⟩ = m0 := hAcct ⟨6, by decide⟩ mktKey m0 rfl hm0
  obtain ⟨_, _, _, _, hFd0, hFt0, hFlp0, hFmc0, _, _, _, hFrontMem0, _⟩ :=
    matcherFront_wire b.hB (by simp [op23AmmMetas]) front
  have hFd : f.dData = b.dataPtr 0 := hFd0
  have hFt : f.takerData = b.dataPtr 1 := hFt0
  have hFlp : f.lpData = b.dataPtr 3 := hFlp0
  have hFmc : f.mcData = b.dataPtr 5 := hFmc0
  have hFrontMem : MemStackOr (b.sPreCpi hCpi) sM (fun _ => False) :=
    fun x hx => hFrontMem0 x (Nat.le_of_not_lt (not_or.mp hx).1)
  have hCtxSpan : SpanValid f.mcData AmmOff.size := by
    have hSp5 := (b.slot_spanValid (hNd ⟨5, by decide⟩)).1
    have hSzLt : (b.acct ⟨5, by decide⟩).data.size < 2 ^ 64 := by
      have := b.hB.2.1 (b.accMeta ⟨5, by decide⟩) (List.getElem_mem (by simp [op23AmmMetas]))
      change (b.acct ⟨5, by decide⟩).data.size + _ < _ at this
      omega
    have hEnd := hSp5.2
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hSzLt] at hEnd
    exact ⟨hFmc ▸ hSp5.1, hFmc ▸ (Nat.lt_of_le_of_lt (Nat.add_le_add_left hMcSz _) hEnd)⟩
  have hOpMem : (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8) = 23 := by
    have h0 : (b.sPreCpi hCpi).readU8 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 0) = 23 :=
      (serializeTxWithCpi_readU8 c0 _ [ownerWKey] ix pid hCpi _).trans
        ((ChainLiveness.serializeTx_ix_readU8 c0 _ [ownerWKey] ix pid b.hB 0 hLen).trans hOp)
    rwa [u64_add_0] at h0
  obtain ⟨t1, hHandler, hDisp, hEntry, hWrMem, hCoreMem, hOut', hQtyEq, hPxEq, hSibT'⟩ :=
    op23_dispatch_both_sides front syscall hCtxSpan mcRet tail hMode hSide hQuoteOk H
      (b.validInputWithCpi hCpi).parseIxOnly_valid
      ((UInt64.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt hIxSz (by decide))).symm ▸ hLen) hOpMem
  rw [hQtyEq, hPxEq] at hOut'
  have hPreCoreMc : MemStackOr (b.sPreCpi hCpi) tail.sCore (dirtyData b [⟨5, by decide⟩]) :=
    (hFrontMem.weaken (fun _ => False.elim)).trans_same
      (hCpiFrame.trans_same ((tail.frame.trans_same hWrMem).weaken (fun _ => False.elim)))
  have hPreCoreMem : MemStackOr (b.sPreCpi hCpi) tail.sCore (dirtyData b op23Dirty) :=
    hPreCoreMc.weaken fun x ⟨i, hi, hnd, hIn⟩ => by
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hi
      refine ⟨i, ?_, hnd, hIn⟩
      simp only [op23Dirty, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, hi]
      exact Or.inr (Or.inr (Or.inr (Or.inl trivial)))
  have hCoreDirty : MemStackOr tail.sCore t1 (dirtyData b op23Dirty) := fun x hx =>
    hCoreMem x (fun h => hx (h.elim Or.inl (fun hw => Or.inr (by
      rw [hFd, hFt, hFlp, hMkt] at hw
      exact quadWall_sub_dirty b hNd (hA0 ▸ Nat.le_of_eq hSz.1.symm)
        (hA1 ▸ Nat.le_of_eq hSz.2.1.symm) (hA3 ▸ Nat.le_of_eq hSz.2.2.1.symm)
        (hA6 ▸ Nat.le_of_eq hSz.2.2.2.symm) hw))))
  have hPreMemEq : (b.sPreCpi hCpi).mem = b.sPre.mem := serializeTxWithCpi_mem c0 _ [ownerWKey] ix pid hCpi
  have hDf := TxCommitFrame.of_memStackOr (sPre := b.sPreCpi hCpi) (b := b) (dirty := op23Dirty)
    hPreMemEq (hPreCoreMem.trans_same hCoreDirty) (op23_writable b hNd) (op23_absent b)
  have rb0 := hDf.readback ⟨0, by decide⟩ (by simp [op23Dirty])
  have rb1 := hDf.readback ⟨1, by decide⟩ (by simp [op23Dirty])
  have rb3 := hDf.readback ⟨3, by decide⟩ (by simp [op23Dirty])
  have rb6 := hDf.readback ⟨6, by decide⟩ (by simp [op23Dirty])
  have hB1 : offerTakerBuys 1 1 = false := rfl
  have hB0 : offerTakerBuys 1 0 = true := rfl
  refine ⟨t1, hHandler, hDisp, hEntry, hDf.chainDataBounded hc0,
    ⟨_, _, _, _, rb0.lookup, rb6.lookup, rb1.lookup, rb3.lookup,
      rb0.owner_eq.trans (congrArg ChainAcct.owner hA0),
      rb6.owner_eq.trans (congrArg ChainAcct.owner hA6),
      rb1.owner_eq.trans (congrArg ChainAcct.owner hA1),
      rb3.owner_eq.trans (congrArg ChainAcct.owner hA3),
      rb0.data_size_eq.trans (congrArg (fun a => a.data.size) hA0),
      rb6.data_size_eq.trans (congrArg (fun a => a.data.size) hA6),
      rb1.data_size_eq.trans (congrArg (fun a => a.data.size) hA1),
      rb3.data_size_eq.trans (congrArg (fun a => a.data.size) hA3),
      (hFd ▸ rb0.readStruct (svm_codec Dex) (hA0 ▸ Nat.le_of_eq hSz.1.symm)).trans hOut'.1,
      (hMkt ▸ rb6.readStruct (svm_codec Market) (hA6 ▸ Nat.le_of_eq hSz.2.2.2.symm)).trans hOut'.2.1,
      ?_, ?_, ?_, ?_⟩,
    fun k hk0 hk1 hk3 hk5 hk6 => hDf.unchanged (key := k) (by
      simp only [dirtyKeys, op23Dirty, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false, not_or]
      exact ⟨hk0, hk1, hk3, hk5, hk6⟩)⟩
  · have h := hFt ▸ rb1.readStruct (svm_codec PortfolioHeader)
      (hA1 ▸ Nat.le_trans (by decide) (Nat.le_of_eq hSz.2.1.symm))
    rcases hSide with h1 | h0
    · have ho := hOut'.2.2.1
      simp only [h1, offerLongPfl, hB1, Bool.false_eq_true, ↓reduceIte] at ho
      simp only [postTradeTakerHdr, h1, ↓reduceIte]
      exact h.trans ho
    · have ho := hOut'.2.2.2.1
      simp only [h0, offerShortPfl, hB0, ↓reduceIte] at ho
      simp only [postTradeTakerHdr, h0, show (0 : UInt8) ≠ 1 by decide, ↓reduceIte]
      exact h.trans ho
  · rcases hSide with h1 | h0
    · have ho := hOut'.2.2.2.2.1
      simp only [h1, offerLongPfl, hB1, Bool.false_eq_true, ↓reduceIte] at ho
      simp only [postTradeTakerLeg, h1, ↓reduceIte]
      have h := leg_readback_eq rb1 (hA1 ▸ Nat.le_of_eq hSz.2.1.symm) H.hiL
      dsimp only at h
      rw [UInt64.ofNat_toNat, ← hFt] at h
      exact h.trans ho
    · have ho := hOut'.2.2.2.2.2.1
      simp only [h0, offerShortPfl, hB0, ↓reduceIte] at ho
      simp only [postTradeTakerLeg, h0, show (0 : UInt8) ≠ 1 by decide, ↓reduceIte]
      have h := leg_readback_eq rb1 (hA1 ▸ Nat.le_of_eq hSz.2.1.symm) H.hiS
      dsimp only at h
      rw [UInt64.ofNat_toNat, ← hFt] at h
      exact h.trans ho
  · intro j hj hNe
    have h := leg_readback_eq rb1 (hA1 ▸ Nat.le_of_eq hSz.2.1.symm) hj
    dsimp only at h
    have hJ : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hj (by decide))
    have hNeU : UInt64.ofNat j ≠ (if tail.offer.takerIsLong = 1 then H.slotL else H.slotS) :=
      fun heq => hNe (hJ.symm.trans (congrArg UInt64.toNat heq))
    have hPreL := (portfolioLayout.readBytes_pre b (hNd ⟨1, by decide⟩)
      (hA1 ▸ Nat.le_of_eq hSz.2.1.symm)).2.1 j hj
    dsimp only at hPreL
    rw [h, ← hFt, hSibT' (UInt64.ofNat j) (hJ.symm ▸ hj) hNeU, hFt,
      leg_read_pre_of_mcFrame b hNd hPreMemEq (hA1 ▸ hSz.2.1) hPreCoreMc hj, ← hA1]
    exact hPreL.symm
  · have h := hFlp ▸ rb3.readStruct (svm_codec PortfolioHeader)
      (hA3 ▸ Nat.le_trans (by decide) (Nat.le_of_eq hSz.2.2.1.symm))
    rcases hSide with h1 | h0
    · have ho := hOut'.2.2.2.1
      simp only [h1, offerShortPfl, hB1, Bool.false_eq_true, ↓reduceIte] at ho
      simp only [postTradeLpHdr, h1, ↓reduceIte]
      exact h.trans ho
    · have ho := hOut'.2.2.1
      simp only [h0, offerLongPfl, hB0, ↓reduceIte] at ho
      simp only [postTradeLpHdr, h0, show (0 : UInt8) ≠ 1 by decide, ↓reduceIte]
      exact h.trans ho

/-- Metadata preservation across `postTradeDex`, `postTradeMkt`, `postTradeHdrL`, and `postTradeHdrS`. -/
private def dexMeta (D : Dex) := (D.magic, D.quoteMint, D.vaultPda, D.decimals, D.vaultBump)
private def mktMeta (M : Market) := (M.magic, M.dex, M.status, M.marketId)
private def hdrMeta (H : PortfolioHeader) := (H.magic, H.dex, H.owner)

/-- `postTrade*` preserves Dex, Market, and PortfolioHeader metadata fields. -/
theorem postTrade_meta_eq (D : Dex) (M : Market) (HL HS : PortfolioHeader) (LL LS : Leg)
    (fq px curSlot : UInt64) :
    let D1 := postTradeDex D M HL HS LL LS
    let M1 := postTradeMkt M HL HS LL LS fq
    let H1L := postTradeHdrL M HL HS LL LS fq px curSlot
    let H1S := postTradeHdrS M HL HS LL LS fq px curSlot
    D1.magic = D.magic ∧ D1.quoteMint = D.quoteMint ∧ D1.vaultPda = D.vaultPda ∧
    D1.decimals = D.decimals ∧ D1.vaultBump = D.vaultBump ∧
    M1.magic = M.magic ∧ M1.dex = M.dex ∧ M1.status = M.status ∧ M1.marketId = M.marketId ∧
    H1L.magic = HL.magic ∧ H1L.dex = HL.dex ∧ H1L.owner = HL.owner ∧
    H1S.magic = HS.magic ∧ H1S.dex = HS.dex ∧ H1S.owner = HS.owner := by
  have hMD (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg) :
      dexMeta (settleMidD D' M' H' L') = dexMeta D' := by
    unfold dexMeta settleMidD AbstractWindDownLosingLeg.waterfallD AbstractWindDownLosingLeg.creditedD
    repeat (first | rfl | split)
  have hMM (M' : Market) (H' : PortfolioHeader) (L' : Leg) :
      mktMeta (settleMidM M' H' L') = mktMeta M' := by
    unfold mktMeta settleMidM AbstractWindDownLosingLeg.waterfallM AbstractWindDownLosingLeg.creditedM
    repeat (first | rfl | split)
  have hRD (D' : Dex) (M' : Market) (pp : UInt64) :
      dexMeta (AbstractOp23SettledMath.realizeD D' M' pp) = dexMeta D' := by
    unfold dexMeta AbstractOp23SettledMath.realizeD
    repeat (first | rfl | split)
  have hRM (M' : Market) (pp : UInt64) :
      mktMeta (AbstractOp23SettledMath.realizeM M' pp) = mktMeta M' := by
    unfold mktMeta AbstractOp23SettledMath.realizeM
    repeat (first | rfl | split)
  have hRH (H' : PortfolioHeader) (M' : Market) (pp : UInt64) :
      hdrMeta (AbstractOp23SettledMath.realizeH H' M' pp) = hdrMeta H' := by
    unfold hdrMeta AbstractOp23SettledMath.realizeH
    repeat (first | rfl | split)
  have hSM (D' : Dex) (M' : Market) (H' : PortfolioHeader) (L' : Leg) :
      dexMeta (settleFullD D' M' H' L') = dexMeta D' ∧
      mktMeta (settleFullM M' H' L') = mktMeta M' ∧
      hdrMeta (settleFullH M' H' L') = hdrMeta H' :=
    ⟨(hRD _ _ _).trans (hMD _ _ _ _), (hRM _ _).trans (hMM _ _ _), hRH _ _ _⟩
  have hRedM (M' : Market) (rL rS : UInt64) :
      mktMeta (reducedMktAdl M' LL LS fq rL rS) = mktMeta M' := by
    unfold mktMeta reducedMktAdl AbstractReduceOnlyCoreHelpers.debitedMkt baseRedMktAdl
    repeat (first | rfl | split)
  have hRedHL (H' : PortfolioHeader) (L' : Leg) (M' : Market) (r : UInt64) :
      hdrMeta (applySpreadToLongHdr (reducedHdrAdl H' L' M' r) fq px M.markPrice) = hdrMeta H' := by
    unfold hdrMeta applySpreadToLongHdr reducedHdrAdl
    repeat (first | rfl | split)
  have hRedHS (H' : PortfolioHeader) (L' : Leg) (M' : Market) (r : UInt64) :
      hdrMeta (applySpreadToShortHdr (reducedHdrAdl H' L' M' r) fq px M.markPrice) = hdrMeta H' := by
    unfold hdrMeta applySpreadToShortHdr reducedHdrAdl
    repeat (first | rfl | split)
  have sL := hSM D M HL LL
  have sS := hSM (settleFullD D M HL LL) (settleFullM M HL LL) HS LS
  have hD : dexMeta (postTradeDex D M HL HS LL LS) = dexMeta D := sS.1.trans sL.1
  have hM : mktMeta (postTradeMkt M HL HS LL LS fq) = mktMeta M :=
    (hRedM _ _ _).trans (sS.2.1.trans sL.2.1)
  have hHL : hdrMeta (postTradeHdrL M HL HS LL LS fq px curSlot) = hdrMeta HL :=
    (hRedHL _ _ _ _).trans sL.2.2
  have hHS : hdrMeta (postTradeHdrS M HL HS LL LS fq px curSlot) = hdrMeta HS :=
    (hRedHS _ _ _ _).trans sS.2.2
  simp only [dexMeta, mktMeta, hdrMeta, Prod.mk.injEq] at hD hM hHL hHS
  exact ⟨hD.1, hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2,
    hHL.1, hHL.2.1, hHL.2.2, hHS.1, hHS.2.1, hHS.2.2⟩

#print axioms op23_oracleAmm_close_both_sides_commit_step
#print axioms postTrade_meta_eq
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerFrontedOp23."

end Percolator.Verify.AbstractWinnerFrontedOp23
