/-
  Percolator.Verify.AbstractCoreOp10Op11
  Commit-level readbacks for compiled `handleRefreshLeg` (Op 10) and `handleTrade` (Op 11),
  connecting `AbstractTradeWire1` and `AbstractTradeWire3` to `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreTradeBridge
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.AbstractPortfolioSumsKernels
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractCoreOp10Op11
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreTradeBridge

theorem acct_untouched_of_frame {c c' : AccountDb} {P : Pubkey → Prop}
    (hAc : AccountFrame c c' P) {k : Pubkey} (hk : ¬ P k) : AcctUntouched c c' k :=
  ⟨fun a ha => by
    obtain ⟨a', ha', hO, hD, _⟩ := hAc.present k a hk ha
    exact ⟨a', ha', hO, hD⟩,
   fun hN a' ha' => (hAc.absent k hk hN a' ha').2⟩

/-! ## 1. Op 10 (`handleRefreshLeg`) Commit Readback -/

/-- Commit-level effect of `handleRefreshLeg` (Op 10) for any `progId`. -/
theorem refresh_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey mktKey pflKey : Pubkey) (d d' : Dex) (m m' : Market) (p p' : PortfolioState),
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d', markets := mapUpdate w.markets mktKey m'
        portfolios := mapUpdate w.portfolios pflKey p' } ∧
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios pflKey = some p ∧
      m.dex = dexKey ∧ p.hdr.dex = dexKey ∧
      (MktGlobalInv m → DexBucketsConserved d → KeepsInv d m d' m') ∧
      m'.dex = m.dex ∧ p'.hdr.dex = p.hdr.dex ∧
      m'.buffer = m.buffer ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid ∧
      p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
        p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey →
        AcctUntouched c (commitTx c metas signers post) k) := by
  unfold handleRefreshLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  svm_peel_step h
  obtain ⟨slot, sC, hClk, h⟩ := (bind_ok_iff ..).mp h
  have hR0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi (k := 96) (by omega)
  have hSt := o13_clock (hR0.mono (by omega)) hClk
  have hSp : StackRoom sC (40 + 8 + 8) := StackStep.room_after (need := 40 + 8 + 8) (k := 40) hR0 hSt.2
  have hCertAll : TxCert (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) ∧
      (Market.read post (u.b.dataPtr 1)).buffer = (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).buffer ∧
      (Market.read post (u.b.dataPtr 1)).cumBadDebtPaid =
        (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).cumBadDebtPaid ∧
      CreditDelta (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 2) := by
    have hClkM := Market.read_eq_of_memStackOr u.pf.vm hSt.1 (fun _ _ h => h)
    suffices hC : TxCert sC post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) ∧
        (Market.read post (u.b.dataPtr 1)).buffer = (Market.read sC (u.b.dataPtr 1)).buffer ∧
        (Market.read post (u.b.dataPtr 1)).cumBadDebtPaid = (Market.read sC (u.b.dataPtr 1)).cumBadDebtPaid ∧
        CreditDelta sC post (u.b.dataPtr 0) (u.b.dataPtr 2) by
      exact ⟨txcert_stack u.pf hSt.1 hC.1, hC.2.1.trans (congrArg Market.buffer hClkM),
        hC.2.2.1.trans (congrArg Market.cumBadDebtPaid hClkM), (stack_credit u.pf hSt.1).trans hC.2.2.2⟩
    svm_peel_all h
    obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hs, hFR⟩ := findLegLoop_spec (h := hFind)
    subst sF
    svm_peel_step h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
    obtain ⟨_, sR, hReqMkt, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, hSR⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hReqMkt
    subst sR
    rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
    all_goals
      svm_peel_step h
      rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
      · svm_peel_step h
        rcases dmp_ifRun h with ⟨-, h⟩ | ⟨-, h⟩
        all_goals
          svm_peel_step h
          obtain ⟨_, _, hk, h⟩ := (bind_ok_iff ..).mp h
          obtain ⟨-, hstep⟩ := mulDiv64CeilSat_spec (by decide) (hSp.mono (by omega)) hk
          svm_peel_all h
          have f := u.pf.leg hi
          have c1 := (Ctx.init : Ctx sC sC (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)
            (legPtrAt (u.b.dataPtr 2) slotIdx) _ _ _ _).stackOnly f hstep.2.1
          obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl ((storeU8_ok_iff ..).mpr rfl)
          have c2 := c1.wL f (by decide) (by decide) (c1.rl ▸ r1) w1
          obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h
          have c3 := c2.wL f (by decide) (by decide) (c2.rl ▸ r2) w2
          exact ⟨o10_probe_cert u.pf hi _ hstep.2.1 ((storeU8_ok_iff ..).mpr rfl) h,
            congrArg Market.buffer c3.rm, congrArg Market.cumBadDebtPaid c3.rm,
            probe_credit u.pf hi _ hstep.2.1 ((storeU8_ok_iff ..).mpr rfl) h⟩
      · svm_peel_step h
        obtain ⟨_, mid, hSet, hFree⟩ := (bind_ok_iff ..).mp h
        obtain ⟨loss, winner⟩ :=
          TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge (u.b.dataPtr 0) (u.b.dataPtr 1)
            (u.b.dataPtr 2) slotIdx false
        obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, _, market⟩, noLoss⟩ :=
          settleAndRefreshLeg_core u.pf hi _ false _ _ _ rfl rfl rfl rfl hSp loss winner hSet
        obtain ⟨sf, hsf, hb, hc⟩ := market.badDebt
        have hz : sf = 0 := hsf (Classical.byContradiction fun bad => Bool.false_ne_true (noLoss bad))
        have hFM := (AbstractTradeWire3.freeLegIfEmpty_pres u.pf hi hFree).2.1
        refine ⟨(o13_settle_cert u.pf hi hSp (o10_first hFR hi) hSet).1.trans (o13_free_cert u.pf hi hFree),
          ?_, ?_, (CreditDelta.trans (AbstractPortfolioSumsT2.settleAndRefreshLeg_credit u.pf hi
            (hSp.mono (by decide)) hSet) (free_credit u.pf hi hFree))⟩
        · rw [hFM, ctx.rm, hb, hz, minU_zero_left, UInt64.sub_zero]
        · rw [hFM, ctx.rm, hc, hz, minU_zero_left, UInt64.add_zero]
  have hCert := hCertAll.1
  have hMem0 := serializeTxWithCpi_mem c metas signers ix progId hCpi
  have hFrame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    fun x hx => ((hCert.1.weaken (fun _ hf => dmp_foot_dirty u hf)) x hx).trans (congrFun hMem0 x)
  have r0 := (TxCommitFrame.readback_of_header (b := u.b) (i := 0) ⟨u.hnd 0, u.wD⟩
    (u.b.hdr_unchanged_of_inDirtyDataSlots hFrame (u.hnd 0))).1
  have r1 := (TxCommitFrame.readback_of_header (b := u.b) (i := 1) ⟨u.hnd 1, u.wM⟩
    (u.b.hdr_unchanged_of_inDirtyDataSlots hFrame (u.hnd 1))).1
  have r2 := (TxCommitFrame.readback_of_header (b := u.b) (i := 2) ⟨u.hnd 2, u.wP⟩
    (u.b.hdr_unchanged_of_inDirtyDataSlots hFrame (u.hnd 2))).1
  have fD : Dex.size.toNat ≤ (u.b.acct 0).data.size :=
    Nat.le_of_eq (u.szD.symm.trans (congrArg (·.data.size) (dmp_acct_eq u.b u.hD).symm))
  have fM : Market.size.toNat ≤ (u.b.acct 1).data.size :=
    Nat.le_of_eq (u.szM.symm.trans (congrArg (·.data.size) (dmp_acct_eq u.b u.hM).symm))
  have fP : PflOff.size.toNat ≤ (u.b.acct 2).data.size :=
    Nat.le_of_eq (u.szP.symm.trans (congrArg (·.data.size) (dmp_acct_eq u.b u.hP).symm))
  have rD' : dexOf ((commitTx c metas signers post).acctOrEmpty (u.b.key 0)) = Dex.read post (u.b.dataPtr 0) :=
    r0.readStruct (svm_codec Dex) fD
  have rM' : mktOf ((commitTx c metas signers post).acctOrEmpty (u.b.key 1)) = Market.read post (u.b.dataPtr 1) :=
    r1.readStruct (svm_codec Market) fM
  obtain ⟨rP', rL'⟩ := r2.readArray portfolioLayout (by rwa [portfolioLayout_totalSize])
  have hD0 : Dex.read (u.b.sPreCpi hCpi) (u.b.dataPtr 0) = dexOf u.oD := (dmp_dex_mem hMem0 _).trans u.rdD.symm
  have hM0 : Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) = mktOf u.oM := (dmp_mkt_mem hMem0 _).trans u.rdM.symm
  have hP0 : PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2) = pflOf u.oP :=
    (dmp_hdr_mem hMem0 _).trans u.rdP.symm
  have hId := hCert.2.1
  have hK := hCert.2.2.1
  unfold DMId at hId
  rw [hD0, hM0, hP0] at hId
  rw [hD0, hM0] at hK
  have hIsD' : IsDexAcct progId ((commitTx c metas signers post).acctOrEmpty (u.b.key 0)) :=
    ⟨r0.owner_eq.trans (dmp_acct_eq u.b u.hD ▸ u.ownD), r0.data_size_eq.trans (dmp_acct_eq u.b u.hD ▸ u.szD),
     (congrArg Dex.magic rD').trans (hId.1.trans u.magD)⟩
  have hIsM' : IsMktAcct progId ((commitTx c metas signers post).acctOrEmpty (u.b.key 1)) :=
    ⟨r1.owner_eq.trans (dmp_acct_eq u.b u.hM ▸ u.ownM), r1.data_size_eq.trans (dmp_acct_eq u.b u.hM ▸ u.szM),
     (congrArg Market.magic rM').trans (hId.2.1.trans u.magM)⟩
  have hIsP' : IsPflAcct progId ((commitTx c metas signers post).acctOrEmpty (u.b.key 2)) :=
    ⟨r2.owner_eq.trans (dmp_acct_eq u.b u.hP ▸ u.ownP),
     r2.data_size_eq.trans (dmp_acct_eq u.b u.hP ▸ portfolioLayout_totalSize ▸ u.szP),
     (congrArg PortfolioHeader.magic rP').trans (hId.2.2.2.1.trans u.magP)⟩
  have hAvoid : SlotsAvoid c metas signers (fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2)
      (u.b.inDirtyDataSlots [0, 1, 2]) :=
    SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => match idx, hlt with
      | 0, _ => Or.inl rfl | 1, _ => Or.inr (Or.inl rfl) | 2, _ => Or.inr (Or.inr rfl)
  have hAg : AccountFrame c (commitTx c metas signers post)
      (fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) := by
    have hMemS : MemStackOr (serializeTx c metas signers ix progId) post (u.b.inDirtyDataSlots [0, 1, 2]) := hFrame
    svm_agave_close
  exact ⟨u.b.key 0, u.b.key 1, u.b.key 2, dexOf u.oD, Dex.read post (u.b.dataPtr 0),
    mktOf u.oM, Market.read post (u.b.dataPtr 1), ⟨pflOf u.oP, fun j => legOf u.oP j.val⟩,
    ⟨PortfolioHeader.read post (u.b.dataPtr 2), fun j => Leg.read post (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j.val))⟩,
    absRel_dmp_step hR rfl u.hD (dex_size_val ▸ u.szD) u.hM (mkt_size_val ▸ u.szM) u.hP (pfl_size_val ▸ u.szP)
      r0.lookup hIsD' rD' r1.lookup hIsM' rM' r2.lookup hIsP' rP' (fun j => rL' j.val j.isLt)
      (fun k h0 h1 h2 => acct_untouched_of_frame hAg fun h => h.elim h0 fun h' => h'.elim h1 h2),
    (hR.dexRel _ _).mpr ⟨u.oD, u.hD, ⟨u.ownD, u.szD, u.magD⟩, rfl⟩,
    (hR.mktRel _ _).mpr ⟨u.oM, u.hM, ⟨u.ownM, u.szM, u.magM⟩, rfl⟩,
    (hR.pflRel _ _).mpr ⟨u.oP, u.hP, ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩, rfl, fun _ => rfl⟩,
    (congrArg Market.dex u.rdM).trans u.mktDex, (congrArg PortfolioHeader.dex u.rdP).trans u.pflDex,
    hK, hId.2.2.1, hId.2.2.2.2, hCertAll.2.1.trans (congrArg Market.buffer hM0),
    hCertAll.2.2.1.trans (congrArg Market.cumBadDebtPaid hM0), by
      have hc := hCertAll.2.2.2
      unfold CreditDelta at hc
      rwa [hD0, hP0] at hc,
    fun k h0 h1 h2 => acct_untouched_of_frame hAg fun h => h.elim h0 fun h' => h'.elim h1 h2⟩

/-! ## 2. Op 11 (`handleTrade`) Commit Readback -/

/-- Commit-level effect of `handleTrade` (Op 11) for any `progId`. -/
theorem trade_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey mktKey pflLKey pflSKey : Pubkey) (d d' : Dex) (m m' : Market) (pL pL' pS pS' : PortfolioState),
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d', markets := mapUpdate w.markets mktKey m'
        portfolios := mapUpdate (mapUpdate w.portfolios pflLKey pL') pflSKey pS' } ∧
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧
      w.portfolios pflLKey = some pL ∧ w.portfolios pflSKey = some pS ∧
      pflLKey ≠ pflSKey ∧ pL.hdr.dex = dexKey ∧ pS.hdr.dex = dexKey ∧
      DexPres d d' ∧ MktPres m m' ∧ pL'.hdr.dex = pL.hdr.dex ∧ pS'.hdr.dex = pS.hdr.dex ∧
      m'.buffer = m.buffer ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid ∧
      pL'.hdr.capital.toNat + pL'.hdr.totalLockedMm.toNat +
        pS'.hdr.capital.toNat + pS'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
        pL.hdr.capital.toNat + pL.hdr.totalLockedMm.toNat +
        pS.hdr.capital.toNat + pS.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflLKey → k ≠ pflSKey →
        AcctUntouched c (commitTx c metas signers post) k) := by
  let b := fullBundle hB progId
  obtain ⟨len, sMid, args, dex, market, left, right, linkL, linkR, hMemPre, hSt, hSl, hBody⟩ :=
    handleTrade_unpacked progId hB hRun
  have qf := dataSlots_frame dex market left right (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have room : StackRoom sMid 3368 :=
    ⟨Nat.le_trans (by decide : 3368 ≤ STACK_MEM_HI.toNat - 88) hSt.1, Nat.le_trans hSt.2 (Nat.le_refl _)⟩
  have hStep : AbstractTradeWire3.TradeStep (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 4) sMid post 3368 := by
    rcases hBody with hN | hC
    · exact (tradeDispatch_spec (mode := 4) true qf room (by simpa using hN)).1
    · exact (tradeDispatch_spec (mode := 0) true qf room (by simpa using hC)).1
  have hPreEq : MemStackOr b.sPre sMid (fun _ => False) := hMemPre.to_memStackOr (Nat.le_refl _)
  have hWall : MemStackOr b.sPre post (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (hPreEq.weaken fun _ => False.elim).trans_same
      ((hStep.frame.to_memStackOr room.2).weaken (dataSlots_wall dex market left right))
  have hAvoid : SlotsAvoid c metas signers
      (fun k => k = b.key ⟨0, by omega⟩ ∨ k = b.key ⟨1, by omega⟩ ∨
        k = b.key ⟨2, by omega⟩ ∨ k = b.key ⟨4, by omega⟩) (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    SlotsAvoid.of_dirtyDataSlots fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with h | h | h | h
      · exact Or.inl (congrArg b.key (Fin.ext h))
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext h)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext h))))
      · exact Or.inr (Or.inr (Or.inr (congrArg b.key (Fin.ext h))))
  have hAg := accountFrame_of_avoid (pid := progId) hB rfl hWall hAvoid
  have r0 := (TxCommitFrame.readback_of_header (b := b) (i := ⟨0, by omega⟩) ⟨dex.nd, dex.wr⟩
    (b.hdr_unchanged_of_inDirtyDataSlots hWall dex.nd)).1
  have r1 := (TxCommitFrame.readback_of_header (b := b) (i := ⟨1, by omega⟩) ⟨market.nd, market.wr⟩
    (b.hdr_unchanged_of_inDirtyDataSlots hWall market.nd)).1
  have r2 := (TxCommitFrame.readback_of_header (b := b) (i := ⟨2, by omega⟩) ⟨left.nd, left.wr⟩
    (b.hdr_unchanged_of_inDirtyDataSlots hWall left.nd)).1
  have r4 := (TxCommitFrame.readback_of_header (b := b) (i := ⟨4, by omega⟩) ⟨right.nd, right.wr⟩
    (b.hdr_unchanged_of_inDirtyDataSlots hWall right.nd)).1
  have rD' : dexOf ((commitTx c metas signers post).acctOrEmpty (b.key ⟨0, by omega⟩)) = Dex.read post (b.dataPtr 0) :=
    r0.readStruct (svm_codec Dex) (Nat.le_of_eq dex.is.2.1.symm)
  have rM' : mktOf ((commitTx c metas signers post).acctOrEmpty (b.key ⟨1, by omega⟩)) =
      Market.read post (b.dataPtr 1) :=
    r1.readStruct (svm_codec Market) (Nat.le_of_eq market.is.2.1.symm)
  obtain ⟨rL', rLL'⟩ := r2.readArray portfolioLayout (Nat.le_of_eq left.is.2.1.symm)
  obtain ⟨rR', rRL'⟩ := r4.readArray portfolioLayout (Nat.le_of_eq right.is.2.1.symm)
  have hD0 : Dex.read sMid (b.dataPtr 0) = dexOf (b.acct ⟨0, by omega⟩) :=
    (Dex.read_eq_of_memStackOr qf.pfL.vd hPreEq fun _ _ h => h).trans
      (Dex.readBytes_eq_read_pre b dex.nd (Nat.le_of_eq dex.is.2.1.symm)).symm
  have hM0 : Market.read sMid (b.dataPtr 1) = mktOf (b.acct ⟨1, by omega⟩) :=
    (Market.read_eq_of_memStackOr qf.pfL.vm hPreEq fun _ _ h => h).trans
      (Market.readBytes_eq_read_pre b market.nd (Nat.le_of_eq market.is.2.1.symm)).symm
  have hLPre := PortfolioHeader.readBytes_eq_read_pre b left.nd
    (Nat.le_trans (by decide) (Nat.le_of_eq left.is.2.1.symm))
  have hRPre := PortfolioHeader.readBytes_eq_read_pre b right.nd
    (Nat.le_trans (by decide) (Nat.le_of_eq right.is.2.1.symm))
  have hL0 : PortfolioHeader.read sMid (b.dataPtr 2) = pflOf (b.acct ⟨2, by omega⟩) :=
    (PortfolioHeader.read_eq_of_memStackOr (qf.pfL.vp.mono (by decide)) hPreEq fun _ _ h => h).trans hLPre.symm
  have hR0 : PortfolioHeader.read sMid (b.dataPtr 4) = pflOf (b.acct ⟨4, by omega⟩) :=
    (PortfolioHeader.read_eq_of_memStackOr (qf.pfS.vp.mono (by decide)) hPreEq fun _ _ h => h).trans hRPre.symm
  obtain ⟨hDP, hMP, hLP, hRP, _⟩ := hStep.effect
  dsimp only at hDP hMP hLP hRP
  rw [hD0] at hDP
  rw [hM0] at hMP
  have hLM : (PortfolioHeader.read post (b.dataPtr 2)).magic = (pflOf (b.acct ⟨2, by omega⟩)).magic :=
    hLP.1.trans (congrArg PortfolioHeader.magic hL0)
  have hLD : (PortfolioHeader.read post (b.dataPtr 2)).dex = (pflOf (b.acct ⟨2, by omega⟩)).dex :=
    hLP.2.1.trans (congrArg PortfolioHeader.dex hL0)
  have hRM : (PortfolioHeader.read post (b.dataPtr 4)).magic = (pflOf (b.acct ⟨4, by omega⟩)).magic :=
    hRP.1.trans (congrArg PortfolioHeader.magic hR0)
  have hRD : (PortfolioHeader.read post (b.dataPtr 4)).dex = (pflOf (b.acct ⟨4, by omega⟩)).dex :=
    hRP.2.1.trans (congrArg PortfolioHeader.dex hR0)
  exact ⟨b.key ⟨0, by omega⟩, b.key ⟨1, by omega⟩, b.key ⟨2, by omega⟩, b.key ⟨4, by omega⟩,
    dexOf (b.acct ⟨0, by omega⟩), Dex.read post (b.dataPtr 0),
    mktOf (b.acct ⟨1, by omega⟩), Market.read post (b.dataPtr 1),
    ⟨pflOf (b.acct ⟨2, by omega⟩), fun j => legOf (b.acct ⟨2, by omega⟩) j.val⟩,
    ⟨PortfolioHeader.read post (b.dataPtr 2), fun j => Leg.read post (legPtrAt (b.dataPtr 2) (UInt64.ofNat j.val))⟩,
    ⟨pflOf (b.acct ⟨4, by omega⟩), fun j => legOf (b.acct ⟨4, by omega⟩) j.val⟩,
    ⟨PortfolioHeader.read post (b.dataPtr 4), fun j => Leg.read post (legPtrAt (b.dataPtr 4) (UInt64.ofNat j.val))⟩,
    absRel_trade1_step hR rfl dex.old (dex_size_val ▸ dex.is.2.1) market.old (mkt_size_val ▸ market.is.2.1)
      left.old (pfl_size_val ▸ left.is.2.1) right.old (pfl_size_val ▸ right.is.2.1)
      r0.lookup ⟨r0.owner_eq.trans dex.is.1, r0.data_size_eq.trans dex.is.2.1,
        (congrArg Dex.magic rD').trans (hDP.1.trans dex.is.2.2)⟩ rD'
      r1.lookup ⟨r1.owner_eq.trans market.is.1, r1.data_size_eq.trans market.is.2.1,
        (congrArg Market.magic rM').trans (hMP.1.trans market.is.2.2)⟩ rM'
      r2.lookup ⟨r2.owner_eq.trans left.is.1, r2.data_size_eq.trans left.is.2.1,
        (congrArg PortfolioHeader.magic rL').trans (hLM.trans left.is.2.2)⟩ rL' (fun j => rLL' j.val j.isLt)
      r4.lookup ⟨r4.owner_eq.trans right.is.1, r4.data_size_eq.trans right.is.2.1,
        (congrArg PortfolioHeader.magic rR').trans (hRM.trans right.is.2.2)⟩ rR' (fun j => rRL' j.val j.isLt)
      (fun k h0 h1 h2 h4 => acct_untouched_of_frame hAg fun h =>
        h.elim h0 fun h' => h'.elim h1 fun h'' => h''.elim h2 h4),
    (hR.dexRel _ _).mpr ⟨_, dex.old, dex.is, rfl⟩, (hR.mktRel _ _).mpr ⟨_, market.old, market.is, rfl⟩,
    (hR.pflRel _ _).mpr ⟨_, left.old, left.is, rfl, fun _ => rfl⟩,
    (hR.pflRel _ _).mpr ⟨_, right.old, right.is, rfl, fun _ => rfl⟩,
    b.key_ne (by simp [Fin.ext_iff]) left.nd right.nd,
    hLPre.symm ▸ linkL, hRPre.symm ▸ linkR, hDP, hMP, hLD, hRD,
    hStep.badDebt.1.trans (congrArg Market.buffer hM0),
    hStep.badDebt.2.trans (congrArg Market.cumBadDebtPaid hM0), by
      have hCr := hStep.credit
      unfold TradeCreditFlow at hCr
      rw [hD0, hL0, hR0] at hCr
      dsimp only
      omega,
    fun k h0 h1 h2 h4 => acct_untouched_of_frame hAg fun h =>
      h.elim h0 fun h' => h'.elim h1 fun h'' => h''.elim h2 h4⟩

end Percolator.Verify.AbstractCoreOp10Op11

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreOp10Op11."
