/-
  Percolator.Verify.AbstractCoreOp17
  Commit-level readback for compiled `handleClaimResolved` (Op 17), connecting
  `DMPCtx` + `claim_tail_exact` + `AgaveAuto.AccountFrame` to `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreKernelBridge
import Percolator.Verify.AbstractTradeAndLiqSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreOp17

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathAuto Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1
open Percolator.Verify.AbstractTradeAndLiqSpecs Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreKernelBridge

private theorem u64_ofNat_lt_toNat {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat = j := by
  exact Nat.mod_eq_of_lt (by omega)

/-- Commit-level effect of `handleClaimResolved`: returns the exact pre/post typed records,
    the updated `AbsRel`, and all arithmetic/dust-sweep postconditions. -/
theorem claim_resolved_commit_effect {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ (dexKey mktKey pflKey : Pubkey) (slotIdx : Fin 8) (pay : UInt64)
      (d : Dex) (m : Market) (p : PortfolioState)
      (d' : Dex) (m' : Market) (p' : PortfolioState),
      AbsRel progId (commitTx c metas signers post) { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey m'
        portfolios := mapUpdate w.portfolios pflKey p' } ∧
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios pflKey = some p ∧
      m.dex = dexKey ∧ p.hdr.dex = dexKey ∧ m.status = STATUS_RESOLVED ∧
      (p.legs slotIdx).side = SIDE_FLAT ∧ (p.legs slotIdx).rawBasis = 0 ∧
      pay.toNat = resolvedPayout m (p.legs slotIdx) ∧
      pay.toNat ≤ m.realizedPool.toNat ∧ pay.toNat ≤ d.totalResidual.toNat ∧
      p.hdr.capital.toNat + pay.toNat < 2 ^ 64 ∧ d.totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
      (p.legs slotIdx).posPnl.toNat ≤ m.totalPosPnl.toNat ∧
      DustSwept
        { d with totalResidual := d.totalResidual - pay, totalCapital := d.totalCapital + pay } d'
        { m with realizedPool := m.realizedPool - pay, totalPosPnl := m.totalPosPnl - (p.legs slotIdx).posPnl } m' ∧
      p'.hdr = { p.hdr with capital := p.hdr.capital + pay } ∧
      (p'.legs slotIdx).posPnl = 0 ∧
      (∀ j : Fin 8, j ≠ slotIdx → p'.legs j = p.legs j) ∧
      (∀ k, k ≠ dexKey → k ≠ mktKey → k ≠ pflKey →
        AcctUntouched c (commitTx c metas signers post) k) := by
  unfold handleClaimResolved at hRun
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp hRun
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi hB hParse hChk hR1 hR2
  generalize hs0 : serializeTxWithCpi c metas signers ix progId hCpi = s0 at h
  svm_peel_all h
  obtain ⟨slotIdx, sF, hFind, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hs, -⟩ := AbstractKernelInvPfl.findLegLoop_pure _ _ _ _ _ _ _ rfl hFind
  subst sF
  svm_peel_step h
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  obtain ⟨_, sR, hReqMkt, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hSR⟩ := (Leg.require_market_ok_iff _ _ _ _ _).mp hReqMkt
  subst sR
  svm_peel_all h
  have hMem0 := serializeTxWithCpi_mem c metas signers ix progId hCpi
  have hPayBranch : ∃ (pay : UInt64) (sPay : SvmState),
      MemStackOr s0 sPay (fun _ => False) ∧
      pay.toNat = resolvedPayout (Market.read s0 (u.b.dataPtr 1))
        (Leg.read s0 (legPtrAt (u.b.dataPtr 2) slotIdx)) ∧
      (do
        if pay > 0 then
          let _ ← Market.sub_realizedPool (u.b.dataPtr 1) pay
          let _ ← Dex.sub_totalResidual (u.b.dataPtr 0) pay
          let _ ← PortfolioHeader.add_capital (u.b.dataPtr 2) pay
          let _ ← Dex.add_totalCapital (u.b.dataPtr 0) pay
        if (Leg.read s0 (legPtrAt (u.b.dataPtr 2) slotIdx)).posPnl > 0 then
          let _ ← Market.sub_totalPosPnl (u.b.dataPtr 1)
            (Leg.read s0 (legPtrAt (u.b.dataPtr 2) slotIdx)).posPnl
        Leg.set_posPnl (legPtrAt (u.b.dataPtr 2) slotIdx) 0
        freeLegIfEmpty (u.b.dataPtr 2) slotIdx
        sweepResolvedDust (u.b.dataPtr 0) (u.b.dataPtr 1) : SolanaM Unit) sPay = .ok () post := by
    rcases dmp_ifRun h with ⟨hZ, h⟩ | ⟨_, h⟩
    · obtain ⟨pay0, sP0, hPure, h⟩ := (bind_ok_iff ..).mp h
      obtain ⟨rfl, hSP0⟩ := (pure_ok_iff ..).mp hPure
      subst sP0
      refine ⟨0, s0, MemStackOr.refl _ _, ?_, h⟩
      rcases (Bool.or_eq_true ..).mp hZ with h0 | h0
      · have hD0 : (Market.read s0 (u.b.dataPtr 1)).resolvedDen = 0 := beq_iff_eq.mp h0
        simp [resolvedPayout, hD0]
      · have hP0 : (Leg.read s0 (legPtrAt (u.b.dataPtr 2) slotIdx)).posPnl = 0 := beq_iff_eq.mp h0
        simp [resolvedPayout, hP0]
    · obtain ⟨pay, sPay, hPay, h⟩ := (bind_ok_iff ..).mp h
      have hSp : MathSpecs.StackRoom s0 8 := by
        rw [← hs0]
        exact TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix progId hCpi
          (k := 8) (by omega)
      have hMd := mulDiv64_step hSp hPay
      exact ⟨pay, sPay, hMd.2.2.2.1, hMd.2.1, h⟩
  obtain ⟨pay, sPay, hPayFr, hPayEq, h⟩ := hPayBranch
  have hTail := claim_tail_exact u.pf hi pay _ h
  have hCert := txcert_stack u.pf hPayFr (claim_tail_cert u.pf hi _ _ h)
  have hFrame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    fun x hx => ((hCert.1.weaken (fun _ hf => dmp_foot_dirty u hf)) x hx).trans (congrFun (hs0 ▸ hMem0) x)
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
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers
      (fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) (u.b.inDirtyDataSlots [0, 1, 2]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact Or.inl rfl
      | 1, _ => exact Or.inr (Or.inl rfl)
      | 2, _ => exact Or.inr (Or.inr rfl)
  have hAg : AgaveAuto.AccountFrame c postDb
      (fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) := by
    have hMemS : MemStackOr (serializeTx c metas signers ix progId) post
        (u.b.inDirtyDataSlots [0, 1, 2]) := hFrame
    svm_agave_close
  have hEqD : Dex.read sPay (u.b.dataPtr 0) = dexOf u.oD :=
    ((Dex.read_eq_of_memStackOr u.pf.vd hPayFr (fun _ _ hF => hF)).trans
      (dmp_dex_mem (hs0 ▸ hMem0) _)).trans u.rdD.symm
  have hEqM : Market.read sPay (u.b.dataPtr 1) = mktOf u.oM :=
    ((Market.read_eq_of_memStackOr u.pf.vm hPayFr (fun _ _ hF => hF)).trans
      (dmp_mkt_mem (hs0 ▸ hMem0) _)).trans u.rdM.symm
  have hEqH : PortfolioHeader.read sPay (u.b.dataPtr 2) = pflOf u.oP :=
    ((PortfolioHeader.read_eq_of_memStackOr (u.pf.vp.mono (by decide)) hPayFr
      (fun _ _ hF => hF)).trans (dmp_hdr_mem (hs0 ▸ hMem0) _)).trans u.rdP.symm
  have hEqLeg (j : Nat) (hj : j < 8) :
      Leg.read sPay (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
    have hVj : SpanValid (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) Leg.size :=
      (u.pf.leg (i := UInt64.ofNat j) (by
        rw [u64_ofNat_lt_toNat hj]
        exact hj)).vl
    have h1 := Leg.read_eq_of_memStackOr hVj hPayFr (fun _ _ hF => hF)
    have h2 : Leg.read s0 (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) =
        Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) :=
      Leg.read_eq_of_mem_agree hVj (fun x _ => congrFun (hs0 ▸ hMem0) x)
    exact (h1.trans h2).trans (AbstractKernelInvPfl.chain_leg_eq_read u.pf.vp u.agP hj).symm
  have hDxRd : dexOf (postDb.acctOrEmpty (u.b.key 0)) = Dex.read post (u.b.dataPtr 0) :=
    hDx.struct (svm_codec Dex) fD
  have hMxRd : mktOf (postDb.acctOrEmpty (u.b.key 1)) = Market.read post (u.b.dataPtr 1) :=
    hMx.struct (svm_codec Market) fM
  have hPxRd : pflOf (postDb.acctOrEmpty (u.b.key 2)) = PortfolioHeader.read post (u.b.dataPtr 2) := rP
  let pPre : PortfolioState := ⟨pflOf u.oP, fun j => legOf u.oP j.val⟩
  let pPost : PortfolioState := ⟨PortfolioHeader.read post (u.b.dataPtr 2),
    fun j => Leg.read post (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j.val))⟩
  have hR' := absRel_dmp_step (c' := postDb) (p' := pPost) hR rfl
    u.hD (dex_size_val ▸ u.szD) u.hM (mkt_size_val ▸ u.szM) u.hP (pfl_size_val ▸ u.szP)
    (TxCommitAuto.commit_lookup wire (u.hnd 0) u.wD)
    ⟨hDx.owner_eq.trans (dmp_acct_eq u.b u.hD ▸ u.ownD),
      hDx.data_size_eq.trans (dmp_acct_eq u.b u.hD ▸ u.szD),
      by
        rw [hDxRd, hTail.2.2.2.2.2.1.1, hEqD]
        exact u.magD⟩ hDxRd
    (TxCommitAuto.commit_lookup wire (u.hnd 1) u.wM)
    ⟨hMx.owner_eq.trans (dmp_acct_eq u.b u.hM ▸ u.ownM),
      hMx.data_size_eq.trans (dmp_acct_eq u.b u.hM ▸ u.szM),
      by
        rw [hMxRd, hTail.2.2.2.2.2.1.2.2.2.2.2.2.1, hEqM]
        exact u.magM⟩ hMxRd
    rP'.lookup
    ⟨rP'.owner_eq.trans (dmp_acct_eq u.b u.hP ▸ u.ownP),
      rP'.data_size_eq.trans (dmp_acct_eq u.b u.hP ▸ portfolioLayout_totalSize ▸ u.szP),
      by
        rw [hPxRd, hTail.2.2.2.2.2.2.1, hEqH]
        exact u.magP⟩ hPxRd (fun j => rL j.val j.isLt)
    (fun k h0 h1 h2 =>
      ⟨fun a ha => by
        have hNot : ¬ (k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) :=
          fun hOr => hOr.elim h0 (fun hOr' => hOr'.elim h1 h2)
        obtain ⟨a', ha', hO, hD, _⟩ := hAg.present k a hNot ha
        exact ⟨a', ha', hO, hD⟩,
      fun hN a' ha' =>
        (hAg.absent k (fun hOr => hOr.elim h0 (fun hOr' => hOr'.elim h1 h2)) hN a' ha').2⟩)
  have hM0 : Market.read s0 (u.b.dataPtr 1) = mktOf u.oM :=
    (Market.read_eq_of_memStackOr u.pf.vm hPayFr (fun _ _ hF => hF)).symm.trans hEqM
  have hL0 : Leg.read s0 (legPtrAt (u.b.dataPtr 2) slotIdx) = legOf u.oP slotIdx.toNat := by
    have h1 := (Leg.read_eq_of_memStackOr (u.pf.leg hi).vl hPayFr (fun _ _ hF => hF)).symm
    have h2 := hEqLeg slotIdx.toNat hi
    rw [UInt64.ofNat_toNat] at h2
    exact h1.trans h2
  dsimp only at hTail
  rw [hEqD, hEqM, hEqH, hL0] at hTail
  refine ⟨u.b.key 0, u.b.key 1, u.b.key 2, ⟨slotIdx.toNat, hi⟩, pay,
    dexOf u.oD, mktOf u.oM, pPre,
    Dex.read post (u.b.dataPtr 0), Market.read post (u.b.dataPtr 1), pPost, hR',
    (hR.dexRel _ _).mpr ⟨u.oD, u.hD, ⟨u.ownD, u.szD, u.magD⟩, rfl⟩,
    (hR.mktRel _ _).mpr ⟨u.oM, u.hM, ⟨u.ownM, u.szM, u.magM⟩, rfl⟩,
    (hR.pflRel _ _).mpr ⟨u.oP, u.hP, ⟨u.ownP, portfolioLayout_totalSize ▸ u.szP, u.magP⟩, rfl, fun _ => rfl⟩,
    (congrArg Market.dex u.rdM).trans u.mktDex,
    (congrArg PortfolioHeader.dex u.rdP).trans u.pflDex,
    (by
      rw [← hM0]
      exact ‹(Market.read s0 (u.b.dataPtr 1)).status = STATUS_RESOLVED›),
    (by
      change (legOf u.oP slotIdx.toNat).side = SIDE_FLAT
      rw [← hL0]
      exact (‹(Leg.read s0 (legPtrAt (u.b.dataPtr 2) slotIdx)).side = SIDE_FLAT ∧ _›).1),
    (by
      change (legOf u.oP slotIdx.toNat).rawBasis = 0
      rw [← hL0]
      exact (‹_ ∧ (Leg.read s0 (legPtrAt (u.b.dataPtr 2) slotIdx)).rawBasis = 0›).2),
    (by
      change pay.toNat = resolvedPayout (mktOf u.oM) (legOf u.oP slotIdx.toNat)
      rw [hPayEq, hM0, hL0]),
    hTail.1, hTail.2.1, hTail.2.2.1, hTail.2.2.2.1, hTail.2.2.2.2.1, hTail.2.2.2.2.2.1,
    hTail.2.2.2.2.2.2.1,
    (by
      change (Leg.read post (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat slotIdx.toNat))).posPnl = 0
      rw [UInt64.ofNat_toNat]
      exact hTail.2.2.2.2.2.2.2.1),
    fun j hne => by
      have hNeU : UInt64.ofNat j.val ≠ slotIdx := fun eq => hne (Fin.ext (by
        have := congrArg UInt64.toNat eq
        rwa [u64_ofNat_lt_toNat j.isLt] at this))
      exact (hTail.2.2.2.2.2.2.2.2 (UInt64.ofNat j.val) (by
        rw [u64_ofNat_lt_toNat j.isLt]
        exact j.isLt) hNeU).trans (hEqLeg j.val j.isLt),
    fun k h0 h1 h2 => ⟨fun a ha => by
        have hNot : ¬ (k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) :=
          fun hOr => hOr.elim h0 (fun hOr' => hOr'.elim h1 h2)
        obtain ⟨a', ha', hO, hD, _⟩ := hAg.present k a hNot ha
        exact ⟨a', ha', hO, hD⟩,
      fun hN a' ha' =>
        (hAg.absent k (fun hOr => hOr.elim h0 (fun hOr' => hOr'.elim h1 h2)) hN a' ha').2⟩⟩

end Percolator.Verify.AbstractCoreOp17

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreOp17."
