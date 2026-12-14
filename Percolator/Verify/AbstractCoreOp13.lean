/-
  Percolator.Verify.AbstractCoreOp13
  Commit-level readback for compiled `handleClearDeadLeg` (Op 13), connecting
  `DMPCtx` + `TxCert` + `AgaveAuto.AccountFrame` to `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.TypedTradeWire1
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreOp13

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers

local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

private theorem clearDeadLeg_core_poly {progId : Pubkey} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (u : DMPCtx c metas signers ix progId) (idx : UInt64), idx.toNat < 8 ∧
      (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 ∧
      (Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT ∧
      TxCert (u.b.sPreCpi hCpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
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
  obtain ⟨c2, hS2, hAct2⟩ := o13_settle_cert pf hi (o13_room hSp0 hClkS (by omega)) hAct hSettle
  obtain ⟨s3, hm3, hst3, hRest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := curSlot)
    (o13_room hSp0 (hClkS.trans hS2) (by omega)) h
  exact ⟨u, slotIdx, hi, active, side,
    (o13_stack_cert pf hClkM).trans (c2.trans ((o13_stack_cert pf hm3).trans
      (o13_rest_cert pf hi curSlot _ _ _ (o13_room hSp0 ((hClkS.trans hS2).trans hst3) (by omega))
        (by rwa [Leg.read_eq_of_memStackOr (pf.leg hi).vl hm3 (fun _ _ h => h), hAct2]) hRest)))⟩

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
      (MktGlobalInv m → DexBucketsConserved d → KeepsInv d m d' m') := by
  obtain ⟨u, idx, hi, hAct, hSide, hCert⟩ := clearDeadLeg_core_poly hB hRun
  obtain ⟨uS, hStS⟩ := clearDeadLeg_status_poly hB hRun
  have hSt : (mktOf u.oM).status = STATUS_ACTIVE ∨ (mktOf u.oM).status = STATUS_WINDDOWN :=
    dmp_oM_eq uS u ▸ hStS
  have hMem := serializeTxWithCpi_mem c metas signers ix progId hCpi
  have hD0 : Dex.read (u.b.sPreCpi hCpi) (u.b.dataPtr 0) = dexOf u.oD := (dmp_dex_mem hMem _).trans u.rdD.symm
  have hM0 : Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) = mktOf u.oM := (dmp_mkt_mem hMem _).trans u.rdM.symm
  have hH0 : PortfolioHeader.read (u.b.sPreCpi hCpi) (u.b.dataPtr 2) = pflOf u.oP :=
    (dmp_hdr_mem hMem _).trans u.rdP.symm
  have hLegEq : legOf u.oP idx.toNat = Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) idx) := by
    have h1 := TypedKernelInvPfl.chain_leg_eq_read u.pf.vp u.agP hi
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
      rwa [hD0, hM0] at hK⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreOp13."

end Percolator.Verify.AbstractCoreOp13
