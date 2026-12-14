import Percolator.Verify.TypedMarketStatusSimple
import Percolator.Verify.TypedOiLeRawT1
import Percolator.Verify.TypedOiLeRawT3
import Percolator.Verify.TypedMarketBookT1Claim
import LeanSVM.Verify.Hygiene

/-!
# `refreshLeg`, `clearDeadLeg`, `claimResolved`, and `trade` Preserve `AllMarketsValidStatus`

Uses `TypedCoreLiveOpsDischarge` (`refreshLeg_shapes`, `clearDeadLeg_effect`,
`claimResolved_prefix`/`claimResolved_body_records`, `FinancialTrade.trade_md`) together with
the `TxCert` / `handleTrade_core_spec` frames.
-/

namespace Percolator.Verify.TypedMarketStatusT13

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical AgaveAuto TxCommitFrame
open TypedTradeWire1 TypedTradeWire3 TypedCoreInsBufLink TypedCoreLiveOpsDischarge
open Core.Kernels Core.Kernels.Specs TypedMarketBookKernels1 TypedMarketStatusBase

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}

private theorem dmp_validStatus (u : DMPCtx c metas signers ix w.progId)
    (h : AllMarketsValidStatus w.progId w.dexKey c)
    (mem : MemStackOr u.b.sPre sPost
      (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (step : ∀ a : ChainAcct, mktOf a = Market.read sPost (u.b.dataPtr 1) →
      ValidMktStatus (Market.read u.b.sPre (u.b.dataPtr 1)) → ValidMktStatus (mktOf a)) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) :=
    (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have d := read 0 u.wD
  have m := read 1 u.wM
  have p := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have mp := m.readStruct (svm_codec Market) (by simpa only [oldM, u.szM] using Nat.le_refl _)
  change mktOf _ = Market.read sPost (u.b.dataPtr 1) at mp
  have fr := TypedMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg u.b.key (Fin.ext e))
        rcases List.mem_cons.mp e with e | e
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext e)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp e)))))
  intro k a ha
  by_cases eqM : k = u.b.key 1
  · subst k
    cases Option.some.inj (m.lookup.symm.trans ha.1)
    have linkPost : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).dex = u.b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans u.mktDex)
    have linkPre : (mktOf u.oM).dex = u.b.key 0 := (congrArg Market.dex u.rdM).trans u.mktDex
    have dexEq : (mktOf u.oM).dex = w.dexKey := linkPre.trans (linkPost.symm.trans ha.2.2)
    have pre : ValidMktStatus (Market.read u.b.sPre (u.b.dataPtr 1)) := by
      rw [← u.rdM]
      exact h (u.b.key 1) u.oM ⟨u.hM, ⟨u.ownM, u.szM, u.magM⟩, dexEq⟩
    exact step _ mp pre
  by_cases eqD : k = u.b.key 0
  · subst k
    exact statusKey_of_sized d.lookup (d.data_size_eq.trans (oldD ▸ u.szD)) (by decide) a ha
  by_cases eqP : k = u.b.key 2
  · subst k
    exact statusKey_of_sized p.lookup (p.data_size_eq.trans (oldP ▸ u.szP)) (by decide) a ha
  exact statusKey_of_framed h fr (not_or.mpr ⟨eqD, not_or.mpr ⟨eqM, eqP⟩⟩) a ha

theorem validStatus_of_settleEffect {M N : Market} (eff : SettleEffect M N)
    (h : ValidMktStatus M) : ValidMktStatus N := by
  obtain ⟨_, _, _, _, hSt, _⟩ := eff.1
  rcases hSt with same | ⟨_, wd⟩
  · rw [ValidMktStatus, same]
    exact h
  · exact Or.inr (Or.inl wd)

theorem validStatus_of_insSettleShape {m1 m2 : ChainAcct}
    (sh : TypedInsCoreLiveOpsLaw.InsSettleShape m1 m2)
    (h : ValidMktStatus (mktOf m1)) : ValidMktStatus (mktOf m2) := by
  obtain ⟨_, _, _, _, hSt, _⟩ := sh
  rcases hSt with same | ⟨_, wd⟩
  · change (mktOf m2).status = (mktOf m1).status at same
    rw [ValidMktStatus, same]
    exact h
  · change (mktOf m2).status = STATUS_WINDDOWN at wd
    exact Or.inr (Or.inl wd)

private theorem sweep_status {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : Core.Kernels.sweepResolvedDust d m s = .ok () t) :
    (Market.read t m).status = (Market.read s m).status := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (Core.Kernels.legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (Core.Kernels.legPtrAt p 0)) :=
    ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold Core.Kernels.sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (Core.Kernels.legPtrAt p 0) DX MX
          (PortfolioHeader.read s p) (Leg.read s (Core.Kernels.legPtrAt p 0)))
        (eqSt : MX.status = (Market.read s m).status) (h : tail st = .ok () t) :
        (Market.read t m).status = (Market.read s m).status := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        cases h
        rw [c.rm]
        exact eqSt
    repeat' (first | ctx_peel_step h | split at h)
    all_goals exact finish c rfl h
  · cases h
    rfl

private theorem claim_tail_status {d m p idx : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8)
    {s t : SvmState} {pay pnl : UInt64}
    (h : (do
      if pay > 0 then do
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pnl > 0 then do
        let _ ← Market.sub_totalPosPnl m pnl
      Leg.set_posPnl (Core.Kernels.legPtrAt p idx) 0
      Core.Kernels.freeLegIfEmpty p idx
      Core.Kernels.sweepResolvedDust d m) s = .ok () t) :
    (Market.read t m).status = (Market.read s m).status := by
  let f := pf.leg hi
  have c : Ctx s s d m p (Core.Kernels.legPtrAt p idx) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (Core.Kernels.legPtrAt p idx)) :=
    ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  split at h
  all_goals
    ctx_peel h
    split at h
    all_goals
      ctx_peel h
      obtain ⟨_, sF, hFr, hSw⟩ := (bind_ok_iff ..).mp h
      have hS1 := sweep_status pf hSw
      have hS2 : (Market.read sF m).status = (Market.read _ m).status :=
        congrArg Market.status (TypedMarketBookKernels3.freeLegIfEmpty_book pf hi hFr).2.1
      rw [hS1, hS2, c.rm]

private theorem claimResolvedBody_status {d m p idx : Ptr} (pf : PFrame d m p) (hi : idx.toNat < 8)
    {s t : SvmState} (room : MathSpecs.StackRoom s 8)
    (h : (do
      let pay ←
        if s.readU64 (m + Market.resolvedDenOff) == 0 ||
            s.readU64 (Core.Kernels.legPtrAt p idx + Leg.posPnlOff) == 0 then pure 0
        else
          Math.mulDiv64 (s.readU64 (Core.Kernels.legPtrAt p idx + Leg.posPnlOff))
            (s.readU64 (m + Market.resolvedNumOff)) (s.readU64 (m + Market.resolvedDenOff))
      if pay > 0 then do
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if s.readU64 (Core.Kernels.legPtrAt p idx + Leg.posPnlOff) > 0 then do
        let _ ← Market.sub_totalPosPnl m (s.readU64 (Core.Kernels.legPtrAt p idx + Leg.posPnlOff))
      Leg.set_posPnl (Core.Kernels.legPtrAt p idx) 0
      Core.Kernels.freeLegIfEmpty p idx
      Core.Kernels.sweepResolvedDust d m) s = .ok () t) :
    (Market.read t m).status = (Market.read s m).status := by
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  · obtain ⟨pay, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp h1
    exact claim_tail_status pf hi h
  · obtain ⟨pay, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    have hMem := (mulDiv64_step room h1).2.2.2.1
    have hEq := Market.read_eq_of_memStackOr pf.vm hMem (fun _ _ bad => bad)
    exact (claim_tail_status pf hi h).trans (congrArg Market.status hEq)

theorem trade1_preserves_validStatus {o : LiveOp} {hCpi : VerifyCpiHandler}
    (scope : o ∈ [.refreshLeg, .clearDeadLeg, .claimResolved])
    (h : AllMarketsValidStatus w.progId w.dexKey c) (bounds : AgaveTxBounds c metas signers ix)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) := by
  have certificate : ∃ u : DMPCtx c metas signers ix w.progId,
      TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) := by
    cases o
    all_goals simp at scope
    case refreshLeg => exact handleRefreshLeg_cert w bounds run
    case claimResolved => exact handleClaimResolved_cert w bounds run
    case clearDeadLeg =>
      obtain ⟨u, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
      exact ⟨u, cert⟩
  obtain ⟨u0, cert⟩ := certificate
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  apply dmp_validStatus u0 h (fun x hx => (cert.1 x hx).trans (congrFun hs x))
  · have initial : DMId u0.b.sPre (u0.b.sPreCpi hCpi)
        (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2) :=
      ⟨congrArg Dex.magic (dmp_dex_mem hs _), congrArg Market.magic (dmp_mkt_mem hs _),
        congrArg Market.dex (dmp_mkt_mem hs _), congrArg PortfolioHeader.magic (dmp_hdr_mem hs _),
        congrArg PortfolioHeader.dex (dmp_hdr_mem hs _)⟩
    exact initial.trans cert.2.1
  · intro a haRd pre
    cases o
    all_goals simp at scope
    case refreshLeg =>
      obtain ⟨u, _, shapes⟩ := refreshLeg_shapes bounds run
      have hB := TypedMarketBookT1Claim.dmp_bundle_eq u u0
      have hPreU : mktOf u.oM = Market.read u0.b.sPre (u0.b.dataPtr 1) := by
        rw [mktOf, u.rdM, hB]
      exact validStatus_of_insSettleShape (shapes u.rdM (hB ▸ haRd)).1 (hPreU.symm ▸ pre)
    case clearDeadLeg =>
      obtain ⟨u, _, eff⟩ := clearDeadLeg_effect bounds run
      have hPtr : u.b.dataPtr 1 = u0.b.dataPtr 1 := rfl
      rw [haRd, ← hPtr]
      exact validStatus_of_settleEffect eff (hPtr ▸ pre)
    case claimResolved =>
      obtain ⟨u, idx, -, hi, _, bodyRun⟩ := claimResolved_prefix bounds run
      have hPtr : u.b.dataPtr 1 = u0.b.dataPtr 1 := rfl
      have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
        (k := 8) (by decide)
      have hSt := claimResolvedBody_status u.pf hi room bodyRun
      rw [ValidMktStatus, haRd, ← hPtr, hSt, dmp_mkt_mem hs (u.b.dataPtr 1), hPtr]
      exact pre

theorem trade_preserves_validStatus (w : TypedWorld)
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {sPost : SvmState} {hCpi : VerifyCpiHandler}
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : LiveOp.trade.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost)
    (h : AllMarketsValidStatus w.progId w.dexKey c) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) := by
  obtain ⟨hLen, _, dex, mkt, left, right, body⟩ := handleTrade_core_spec w hB hRun
  let b := fullBundle hB w.progId
  have quad := FinancialTrade.owned_quad dex mkt left right
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨effect, -⟩ := FinancialTrade.trade_md w hB hRun quad
  obtain ⟨_, mp, _⟩ := body.effect
  have mem : MemStackOr b.sPre sPost (b.inDirtyDataSlots [0, 1, 2, 4]) :=
    (body.frame.to_memStackOr (Nat.le_refl _)).weaken (dataSlots_wall dex mkt left right)
  have hm := dmp_mkt_mem (b.sPreCpi_mem hCpi) (b.dataPtr 1)
  have fr := TypedMarketSumsTransport.avoid_frame b.hB mem (SlotsAvoid.of_dirtyDataSlots (b := b)
    (slots := [0, 1, 2, 4])
    (dirty := fun k => k = b.key ⟨0, by omega⟩ ∨ k = b.key ⟨1, by omega⟩ ∨
      k = b.key ⟨2, by omega⟩ ∨ k = b.key ⟨4, by omega⟩)
    fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with e | e | e | e
      · exact Or.inl (congrArg b.key (Fin.ext e))
      · exact Or.inr (Or.inl (congrArg b.key (Fin.ext e)))
      · exact Or.inr (Or.inr (Or.inl (congrArg b.key (Fin.ext e))))
      · exact Or.inr (Or.inr (Or.inr (congrArg b.key (Fin.ext e)))))
  have rd := (readback_of_header (b := b) ⟨dex.nd, dex.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem dex.nd)).1
  have rm := (readback_of_header (b := b) ⟨mkt.nd, mkt.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem mkt.nd)).1
  have rl := (readback_of_header (b := b) ⟨left.nd, left.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem left.nd)).1
  have rr := (readback_of_header (b := b) ⟨right.nd, right.wr⟩ (b.hdr_unchanged_of_inDirtyDataSlots mem right.nd)).1
  intro k
  by_cases eM : k = b.key ⟨1, by omega⟩
  · subst k
    intro a ha
    have postRd : mktOf a = Market.read sPost (b.dataPtr 1) := by
      have eqA : a = _ := Option.some.inj (ha.1.symm.trans rm.lookup)
      subst eqA
      exact rm.readStruct (svm_codec Market) mkt.fits
    have preRd : Market.read b.sPre (b.dataPtr 1) = mktOf (b.acct ⟨1, by omega⟩) :=
      TxBuilderAuto.readStruct b mkt.nd (svm_codec Market) mkt.fits
    have preDex : (mktOf (b.acct ⟨1, by omega⟩)).dex = w.dexKey := by
      have hd := ha.2.2
      rw [postRd, mp.2.1, preRd] at hd
      exact hd
    have preMkt : MarketAt w.progId w.dexKey c (b.key ⟨1, by omega⟩) (b.acct ⟨1, by omega⟩) :=
      ⟨mkt.old, mkt.is, preDex⟩
    rw [postRd]
    change SettleEffect _ _ at effect
    rw [hm] at effect
    exact validStatus_of_settleEffect effect (preRd ▸ h _ _ preMkt)
  by_cases eD : k = b.key ⟨0, by omega⟩
  · subst k
    exact statusKey_of_sized rd.lookup (rd.data_size_eq.trans dex.is.2.1) (by decide)
  by_cases eL : k = b.key ⟨2, by omega⟩
  · subst k
    exact statusKey_of_sized rl.lookup (rl.data_size_eq.trans left.is.2.1) (by decide)
  by_cases eR : k = b.key ⟨4, by omega⟩
  · subst k
    exact statusKey_of_sized rr.lookup (rr.data_size_eq.trans right.is.2.1) (by decide)
  exact statusKey_of_framed h fr (not_or.mpr ⟨eD, not_or.mpr ⟨eM, not_or.mpr ⟨eL, eR⟩⟩⟩)

#print axioms trade1_preserves_validStatus
#print axioms trade_preserves_validStatus

end Percolator.Verify.TypedMarketStatusT13

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketStatusT13."
