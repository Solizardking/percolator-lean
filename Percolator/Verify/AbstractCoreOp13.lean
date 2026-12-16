/-
  Percolator.Verify.AbstractCoreOp13
  Commit-level readback for compiled `handleClearDeadLeg` (Op 13), connecting
  `DMPCtx` + `TxCert` + `AgaveAuto.AccountFrame` to `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractTradeWire1
import Percolator.Verify.AbstractBufferShortfallKernels
import Percolator.Verify.AbstractPortfolioSumsKernels
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreOp13

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractBufferShortfallKernels

local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

private theorem o13_tail_badDebt {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot : UInt64) {s post : SvmState} (hSp : MathSpecs.StackRoom s 40)
    (h : (do
      Leg.set_side (legPtrAt p i) SIDE_FLAT
      Leg.set_rawBasis (legPtrAt p i) 0
      let _ ← Market.sub_activeLegs m 1
      syncLegMargins m p i curSlot
      freeLegIfEmpty p i : SolanaM Unit) s = .ok () post) :
    (Market.read post m).buffer = (Market.read s m).buffer ∧
    (Market.read post m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p i)) := .init
  obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨r1, w1⟩ := Leg.read_after_set_side _ _ _ _ f.vl h1
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
  have hSp := hSp.of_sp_eq (storeU8_sp h1)
  obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨r2, w2⟩ := Leg.read_after_set_rawBasis _ _ _ _ f.vl h2
  have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
  have hSp := hSp.of_sp_eq (storeU64_sp h2)
  obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨r3, -, -, -, w3⟩ := Market.read_after_sub_activeLegs m 1 _ _ _ _ f.vm h3
  have c := c.wM f (by decide) (by decide) (c.rm ▸ r3) w3
  have hSp := hSp.of_sp_eq (AbstractKernelInvPfl.subU64At_sp h3)
  obtain ⟨_, s4, h4, h5⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, _, _, c4, _⟩ := syncLegMargins_spec pf hi curSlot s3 s4 c.rd c.rm c.rh c.rl hSp h4
  have hFM := (AbstractTradeWire3.freeLegIfEmpty_pres pf hi h5).2.1
  exact ⟨by rw [hFM, c4.rm], by rw [hFM, c4.rm]⟩

private theorem o13_rest_badDebt {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (curSlot rawB : UInt64) (side : UInt8) (wd : Bool) {s post : SvmState} (hSp : MathSpecs.StackRoom s 56)
    (h : o13Rest m p i curSlot rawB side wd s = .ok () post) :
    (Market.read post m).buffer = (Market.read s m).buffer ∧
    (Market.read post m).cumBadDebtPaid = (Market.read s m).cumBadDebtPaid := by
  unfold o13Rest at h
  generalize hL : (side == SIDE_LONG) = isLong at h
  cases isLong
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, _, readC, _, stC⟩ := closeSide_effect false pf.vm (hSp.mono (by omega)) close
    have hT := o13_tail_badDebt pf hi curSlot (stC.room_after (need := 40) (hSp.mono (by omega))) tail
    refine ⟨?_, ?_⟩
    · rw [hT.1, readC]
      rfl
    · rw [hT.2, readC]
      rfl
  · simp only [↓reduceIte] at h
    obtain ⟨⟨⟩, mid, close, tail⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, _, readC, _, stC⟩ := closeSide_effect true pf.vm (hSp.mono (by omega)) close
    have hT := o13_tail_badDebt pf hi curSlot (stC.room_after (need := 40) (hSp.mono (by omega))) tail
    refine ⟨?_, ?_⟩
    · rw [hT.1, readC]
      rfl
    · rw [hT.2, readC]
      rfl

theorem clearDeadLeg_core_poly {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (u : DMPCtx c metas signers ix progId) (idx : UInt64), idx.toNat < 8 ∧
      (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 ∧
      (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT ∧
      TxCert (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) ∧
      (∃ sf : UInt64,
        (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).marketId =
          (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).marketId ∧
        SettlementExact (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1))
          (PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2))
          (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)) sf ∧
        ChargeEffect (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1))
          (Market.read post (u.b.dataPtr 1)) sf) ∧
      CreditDelta (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 2) := by
  unfold handleClearDeadLeg at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  have pf : PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
      (AccountView.dataPtr (u.b.slotPtr 2)) := u.pf
  have hSp0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi
    (k := 2048) (Nat.le_refl _)
  svm_peel_step h
  bdn curSlot sc hClk
  obtain ⟨hClkM, hClkS⟩ := o13_clock (hSp0.mono (by omega)) hClk
  svm_peel_step h
  bdn slotIdx sF hFind
  obtain ⟨rfl, hFR⟩ := findLegLoop_spec _ _ _ _ _ _ hFind
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct := o10_first hFR hi
  iterate 2 svm_peel_step h
  have same := Leg.read_eq_of_memStackOr (pf.leg hi).vl hClkM (fun _ _ h => h)
  have hLeg0 : Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) slotIdx) =
      Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) slotIdx) :=
    Leg.read_eq_of_mem_agree (pf.leg hi).vl
      (fun x _ => (congrFun (serializeTxWithCpi_mem c metas signers ix progId hCpi) x).symm)
  have active : (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) slotIdx)).active ≠ 0 := by
    intro zero
    apply hAct
    change (Leg.read sF (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx)).active = 0
    rw [same]
    exact (congrArg Leg.active hLeg0).trans zero
  have side : (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) slotIdx)).side ≠ SIDE_FLAT := by
    intro flat
    apply hg.1
    change (Leg.read sF (legPtrAt (AccountView.dataPtr (u.b.slotPtr 2)) slotIdx)).side = SIDE_FLAT
    rw [same]
    exact (congrArg Leg.side hLeg0).trans flat
  bdn sf s2 hSettle
  obtain ⟨hEff, hExact⟩ := compiled_settle_charge_effect pf hi curSlot true rfl rfl rfl rfl
    (o13_room hSp0 hClkS (by omega)) hSettle
  obtain ⟨c2, hS2, hAct2⟩ := o13_settle_cert pf hi (o13_room hSp0 hClkS (by omega)) hAct hSettle
  obtain ⟨s3, hm3, hst3, hRest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := curSlot)
    (o13_room hSp0 (hClkS.trans hS2) (by omega)) h
  have hRestBD := o13_rest_badDebt pf hi curSlot _ _ _ (o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega)) hRest
  have hMClk := Market.read_eq_of_memStackOr pf.vm hClkM (fun _ _ h => h)
  have hHClk := PortfolioHeader.read_eq_of_memStackOr (pf.leg hi).vp hClkM (fun _ _ h => h)
  have hMFresh := Market.read_eq_of_memStackOr pf.vm hm3 (fun _ _ h => h)
  have hSCred : CreditDelta sF s2 (u.b.dataPtr 0) (u.b.dataPtr 2) :=
    AbstractPortfolioSumsT2.settleAndRefreshLeg_credit pf hi (o13_room hSp0 hClkS (by omega)) hSettle
  exact ⟨u, slotIdx, hi, active, side,
    (o13_stack_cert pf hClkM).trans (c2.trans ((o13_stack_cert pf hm3).trans
      (o13_rest_cert pf hi curSlot _ _ _ (o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega))
        (by rwa [Leg.read_eq_of_memStackOr (pf.leg hi).vl hm3 (fun _ _ h => h), hAct2]) hRest))),
    ⟨sf,
      by have hMId := hFR.elim (fun ⟨_, _, hPm, _⟩ => hPm.2) fun ⟨hM, _⟩ => absurd (hM ▸ hi) (by decide)
         change _ = (Market.read sF (AccountView.dataPtr (u.b.slotPtr 1))).marketId at hMId
         rw [same, hMClk] at hMId
         change (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) slotIdx)).marketId =
           (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).marketId at hMId
         rwa [hLeg0] at hMId,
      by rw [hMClk, hHClk, same] at hExact
         change SettlementExact (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1))
           (PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2))
           (Leg.read (u.b.sPreCpi hCpi) (legPtrAt (u.b.dataPtr 2) slotIdx)) sf at hExact
         rwa [hLeg0] at hExact,
      ⟨by change (Market.read post (AccountView.dataPtr (u.b.slotPtr 1))).buffer = _
          rw [hRestBD.1, hMFresh, hEff.1, hMClk]
          rfl,
       by change (Market.read post (AccountView.dataPtr (u.b.slotPtr 1))).cumBadDebtPaid = _
          rw [hRestBD.2, hMFresh, hEff.2, hMClk]
          rfl⟩⟩,
    (stack_credit pf hClkM).trans (hSCred.trans ((stack_credit pf hm3).trans
      (clear_rest_credit pf hi curSlot _ _ _
        (o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega)) hRest)))⟩

private theorem clearDeadLeg_status_poly {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ u : DMPCtx c metas signers ix progId,
      (mktOf u.oM).status = STATUS_ACTIVE ∨ (mktOf u.oM).status = STATUS_WINDDOWN := by
  unfold handleClearDeadLeg at hRun
  obtain ⟨⟨_, _, _, _, _⟩, _, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, _, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  obtain ⟨st, sSt, hGet, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hStVal, rfl⟩ := (Market.get_status_ok_iff ..).mp hGet
  obtain ⟨hOr, _⟩ := Verify.bind_require_ok h
  have hRd : Market.readBytes u.oM.data = Market.read u.b.sPre (AccountView.dataPtr (u.b.slotPtr 1)) := u.rdM
  have hM0 := (dmp_mkt_mem (serializeTxWithCpi_mem c metas signers ix progId hCpi)
    (AccountView.dataPtr (u.b.slotPtr 1))).trans hRd.symm
  have hEq : st = (mktOf u.oM).status := hStVal.trans (congrArg Market.status hM0)
  rcases (Bool.or_eq_true ..).mp hOr with hA | hW
  · exact ⟨u, Or.inl (hEq.symm.trans (beq_iff_eq.mp hA))⟩
  · exact ⟨u, Or.inr (hEq.symm.trans (beq_iff_eq.mp hW))⟩

private theorem dmp_accountFrame {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (u : DMPCtx c metas signers ix progId) (hB : AgaveTxBounds c metas signers ix)
    (hFrame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2])) :
    AgaveAuto.AccountFrame c (commitTx c metas signers post)
      (fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) := by
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers
      (fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) (u.b.inDirtyDataSlots [0, 1, 2]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨i, hlt⟩ _ => by
      match i, hlt with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr rfl)
  have hMemS : MemStackOr (serializeTx c metas signers ix progId) post
      (u.b.inDirtyDataSlots [0, 1, 2]) := hFrame
  svm_agave_close

private theorem dmp_oM_eq {progId : Pubkey} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray}
    (u₁ u₂ : DMPCtx c metas signers ix progId) : u₁.oM = u₂.oM := by
  have hk : u₁.b.key 1 = u₂.b.key 1 := rfl
  exact Option.some.inj (u₁.hM.symm.trans (hk ▸ u₂.hM))

private theorem dmp_commit_absRel {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (u : DMPCtx c metas signers ix progId)
    (hCert : TxCert (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)) :
    AbsRel progId (commitTx c metas signers post) { w with
      dex := mapUpdate w.dex (u.b.key 0) (Dex.read post (u.b.dataPtr 0))
      markets := mapUpdate w.markets (u.b.key 1) (Market.read post (u.b.dataPtr 1))
      portfolios := mapUpdate w.portfolios (u.b.key 2)
        ⟨PortfolioHeader.read post (u.b.dataPtr 2),
          fun j => Leg.read post (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j.val))⟩ } := by
  have hMem := serializeTxWithCpi_mem c metas signers ix progId hCpi
  have hFrame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    fun x hx => ((hCert.1.weaken (fun _ hf => dmp_foot_dirty u hf)) x hx).trans (congrFun hMem x)
  let postDb := commitTx c metas signers post
  let wire : TxCommitAuto.ChainWireEnv c progId (fun _ _ => .ok () post) metas signers ix 3 postDb :=
    ⟨u.b, post, rfl, rfl⟩
  have eff : TxCommitAuto.CommitEffect wire [0, 1, 2] := ⟨hFrame⟩
  have hDx := TxCommitAuto.commit_mem_to_acct wire eff (u.hnd 0) (Or.inl u.wD)
  have hMx := TxCommitAuto.commit_mem_to_acct wire eff (u.hnd 1) (Or.inl u.wM)
  have fD : Dex.size.toNat ≤ (u.b.acct 0).data.size :=
    Nat.le_of_eq (u.szD.symm.trans (congrArg (fun a => a.data.size) (dmp_acct_eq u.b u.hD).symm))
  have fM : Market.size.toNat ≤ (u.b.acct 1).data.size :=
    Nat.le_of_eq (u.szM.symm.trans (congrArg (fun a => a.data.size) (dmp_acct_eq u.b u.hM).symm))
  have fP : PflOff.size.toNat ≤ (u.b.acct 2).data.size :=
    Nat.le_of_eq (u.szP.symm.trans (congrArg (fun a => a.data.size) (dmp_acct_eq u.b u.hP).symm))
  have rP' := (TxCommitFrame.readback_of_header ⟨u.hnd 2, u.wP⟩
    (u.b.hdr_unchanged_of_inDirtyDataSlots eff.frame (u.hnd 2))).1
  obtain ⟨rP, rL⟩ := rP'.readArray portfolioLayout (by rwa [portfolioLayout_totalSize])
  have hAg := dmp_accountFrame u hB hFrame
  have hD0 : Dex.read (u.b.sPreCpi hCpi) (u.b.dataPtr 0) = dexOf u.oD := (dmp_dex_mem hMem _).trans u.rdD.symm
  have hM0 : Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) = mktOf u.oM := (dmp_mkt_mem hMem _).trans u.rdM.symm
  have hH0 : PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2) = pflOf u.oP :=
    (dmp_hdr_mem hMem _).trans u.rdP.symm
  have hDxRd : dexOf (postDb.acctOrEmpty (u.b.key 0)) = Dex.read post (u.b.dataPtr 0) := hDx.struct (svm_codec Dex) fD
  have hMxRd : mktOf (postDb.acctOrEmpty (u.b.key 1)) = Market.read post (u.b.dataPtr 1) :=
    hMx.struct (svm_codec Market) fM
  have hPxRd : pflOf (postDb.acctOrEmpty (u.b.key 2)) = PortfolioHeader.read post (u.b.dataPtr 2) := rP
  exact absRel_dmp_step (c' := postDb)
    (p' := ⟨PortfolioHeader.read post (u.b.dataPtr 2),
      fun j => Leg.read post (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j.val))⟩) hR rfl
    u.hD (dex_size_val ▸ u.szD) u.hM (mkt_size_val ▸ u.szM) u.hP (pfl_size_val ▸ u.szP)
    (TxCommitAuto.commit_lookup wire (u.hnd 0) u.wD)
    ⟨hDx.owner_eq.trans (dmp_acct_eq u.b u.hD ▸ u.ownD),
      hDx.data_size_eq.trans (dmp_acct_eq u.b u.hD ▸ u.szD),
      by rw [hDxRd, hCert.2.1.1, hD0]
         exact u.magD⟩ hDxRd
    (TxCommitAuto.commit_lookup wire (u.hnd 1) u.wM)
    ⟨hMx.owner_eq.trans (dmp_acct_eq u.b u.hM ▸ u.ownM),
      hMx.data_size_eq.trans (dmp_acct_eq u.b u.hM ▸ u.szM),
      by rw [hMxRd, hCert.2.1.2.1, hM0]
         exact u.magM⟩ hMxRd
    rP'.lookup
    ⟨rP'.owner_eq.trans (dmp_acct_eq u.b u.hP ▸ u.ownP),
      rP'.data_size_eq.trans (dmp_acct_eq u.b u.hP ▸ portfolioLayout_totalSize ▸ u.szP),
      by rw [hPxRd, hCert.2.1.2.2.2.1, hH0]
         exact u.magP⟩ hPxRd (fun j => rL j.val j.isLt)
    (fun k h0 h1 h2 =>
      ⟨fun a ha => by
        obtain ⟨a', ha', hO, hD, _⟩ := hAg.present k a (fun hOr => hOr.elim h0 (fun hOr' => hOr'.elim h1 h2)) ha
        exact ⟨a', ha', hO, hD⟩,
      fun hN a' ha' =>
        (hAg.absent k (fun hOr => hOr.elim h0 (fun hOr' => hOr'.elim h1 h2)) hN a' ha').2⟩)

/-- A portfolio has at least one active non-flat leg. -/
inductive HasActiveNonFlatLeg (p : PortfolioState) : Prop where
  | mk (j : Fin 8) (hAct : (p.legs j).active ≠ 0) (hSide : (p.legs j).side ≠ SIDE_FLAT)

/-- Commit-level readback for Op 13 (`handleClearDeadLeg`) under `AbsRel`. -/
theorem clearDeadLeg_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey mktKey pflKey : Pubkey)
      (d : Dex) (m : Market) (p : PortfolioState)
      (d' : Dex) (m' : Market) (p' : PortfolioState),
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey m'
        portfolios := mapUpdate w.portfolios pflKey p' } ∧
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios pflKey = some p ∧
      m.dex = dexKey ∧ p.hdr.dex = dexKey ∧ m'.dex = dexKey ∧ p'.hdr.dex = dexKey ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      HasActiveNonFlatLeg p ∧
      (MktGlobalInv m → DexBucketsConserved d → KeepsInv d m d' m') ∧
      (∃ (legIdx : Fin 8) (sf : UInt64),
        (p.legs legIdx).marketId = m.marketId ∧
        SettlementExact m p.hdr (p.legs legIdx) sf ∧ ChargeEffect m m' sf) ∧
      p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
        p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
      mktKey = metaKeyOrZero metas 1 ∧ pflKey = metaKeyOrZero metas 2 := by
  obtain ⟨u, idx, hi, hAct, hSide, hCert, hBD, hCred⟩ := clearDeadLeg_core_poly hB hRun
  obtain ⟨uS, hStS⟩ := clearDeadLeg_status_poly hB hRun
  have hSt : (mktOf u.oM).status = STATUS_ACTIVE ∨ (mktOf u.oM).status = STATUS_WINDDOWN :=
    dmp_oM_eq uS u ▸ hStS
  have hMem := serializeTxWithCpi_mem c metas signers ix progId hCpi
  have hD0 : Dex.read (u.b.sPreCpi hCpi) (u.b.dataPtr 0) = dexOf u.oD := (dmp_dex_mem hMem _).trans u.rdD.symm
  have hM0 : Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) = mktOf u.oM := (dmp_mkt_mem hMem _).trans u.rdM.symm
  have hH0 : PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2) = pflOf u.oP :=
    (dmp_hdr_mem hMem _).trans u.rdP.symm
  have hLegEq : legOf u.oP idx.toNat = Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx) := by
    have h1 := AbstractKernelInvPfl.chain_leg_eq_read u.pf.vp u.agP hi
    rwa [UInt64.ofNat_toNat] at h1
  refine ⟨u.b.key 0, u.b.key 1, u.b.key 2,
    dexOf u.oD, mktOf u.oM, ⟨pflOf u.oP, fun j => legOf u.oP j.val⟩,
    Dex.read post (u.b.dataPtr 0), Market.read post (u.b.dataPtr 1),
    ⟨PortfolioHeader.read post (u.b.dataPtr 2),
      fun j => Leg.read post (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j.val))⟩,
    dmp_commit_absRel hR hB u hCert,
    (hR.dexRel _ _).mpr ⟨u.oD, u.hD, ⟨u.ownD, u.szD, u.magD⟩, rfl⟩,
    (hR.mktRel _ _).mpr ⟨u.oM, u.hM, ⟨u.ownM, u.szM, u.magM⟩, rfl⟩,
    (hR.pflRel _ _).mpr ⟨u.oP, u.hP, ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩, rfl, fun _ => rfl⟩,
    (congrArg Market.dex u.rdM).trans u.mktDex,
    (congrArg PortfolioHeader.dex u.rdP).trans u.pflDex,
    hCert.2.1.2.2.1.trans ((congrArg Market.dex hM0).trans ((congrArg Market.dex u.rdM).trans u.mktDex)),
    hCert.2.1.2.2.2.2.trans
      ((congrArg PortfolioHeader.dex hH0).trans ((congrArg PortfolioHeader.dex u.rdP).trans u.pflDex)),
    hSt,
    .mk ⟨idx.toNat, hi⟩
      (by change (legOf u.oP idx.toNat).active ≠ 0
          rwa [hLegEq])
      (by change (legOf u.oP idx.toNat).side ≠ SIDE_FLAT
          rwa [hLegEq]),
    fun hMI hDC => by
      have hK := hCert.2.2.1 (hM0.symm ▸ hMI) (hD0.symm ▸ hDC)
      rwa [hD0, hM0] at hK,
    ⟨⟨idx.toNat, hi⟩, by
      obtain ⟨sf, hMid, hEx, hEff⟩ := hBD
      refine ⟨sf, ?_, ?_, by rwa [hM0] at hEff⟩
      · change (legOf u.oP idx.toNat).marketId = (mktOf u.oM).marketId
        rwa [hM0, ← hLegEq] at hMid
      · change SettlementExact _ _ (legOf u.oP idx.toNat) sf
        rwa [hM0, hH0, ← hLegEq] at hEx⟩, by
      unfold CreditDelta at hCred
      rwa [hD0, hH0] at hCred,
    (metaKeyOrZero_eq_bundle_key u.b 1).symm, (metaKeyOrZero_eq_bundle_key u.b 2).symm⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreOp13."

end Percolator.Verify.AbstractCoreOp13
