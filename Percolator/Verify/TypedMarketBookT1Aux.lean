import Percolator.Verify.TypedMarketBookKernels3
import Percolator.Verify.TypedPoolBucketT1

/-!
# Shared `DMPCtx` Book-Preservation Lifter (`DmpBookStep`) (Issue #146)

Lifts single-slot in-memory book contracts (`DmpBookStep`) on a `DMPCtx` bundle into full
`MarketBookInv` preservation via `MarketBookInv.of_single_mp_update`. Used by `refreshLeg`,
`clearDeadLeg`, `claimResolved`, and `liquidate` mode 0.
-/

namespace Percolator.Verify.TypedMarketBookT1Aux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame TypedMarketSumsTransport TypedMarketSumsT1
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookKernels1 TypedMarketBookKernels2 TypedMarketBookKernels3
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Classical
open TypedChainSums.Transport (key_ne_dex)

/-- Single-slot in-memory book contract on `d, m, p` for an existing leg at `idx < 8` of market `mk`. -/
structure DmpBookStep (d m p : Ptr) (mk : Pubkey) (idx : UInt64) (s t : SvmState) : Prop where
  res : ResidualDelta s t d m
  nextId : (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId
  mid : (Market.read t m).marketId = (Market.read s m).marketId
  resolved : ResolvedMktInv (Market.read s m) → ResolvedMktInv (Market.read t m)
  idxLt : idx.toNat < 8
  otherLeg : ∀ j : UInt64, j.toNat < 8 → j ≠ idx → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)
  legWf : LegWf (Leg.read s (legPtrAt p idx)) → LegWf (Leg.read t (legPtrAt p idx))
  legSlot : Leg.read t (legPtrAt p idx) = Leg.read s (legPtrAt p idx) ∨
    ((Leg.read s (legPtrAt p idx)).active ≠ 0 ∧ (Leg.read s (legPtrAt p idx)).market = mk ∧
      (Leg.read s (legPtrAt p idx)).marketId = (Market.read s m).marketId ∧
      ((Leg.read t (legPtrAt p idx)).active = 0 ∨
        ((Leg.read t (legPtrAt p idx)).market = mk ∧
          (Leg.read t (legPtrAt p idx)).marketId = (Market.read s m).marketId)))
  deltaL : LegWf (Leg.read s (legPtrAt p idx)) →
    (Market.read t m).rawBasisLong.toNat + slotLong mk (Leg.read s (legPtrAt p idx)) =
    (Market.read s m).rawBasisLong.toNat + slotLong mk (Leg.read t (legPtrAt p idx))
  deltaS : LegWf (Leg.read s (legPtrAt p idx)) →
    (Market.read t m).rawBasisShort.toNat + slotShort mk (Leg.read s (legPtrAt p idx)) =
    (Market.read s m).rawBasisShort.toNat + slotShort mk (Leg.read t (legPtrAt p idx))
  deltaA : LegWf (Leg.read s (legPtrAt p idx)) →
    (Market.read t m).activeLegs.toNat + slotActive mk (Leg.read s (legPtrAt p idx)) =
    (Market.read s m).activeLegs.toNat + slotActive mk (Leg.read t (legPtrAt p idx))
  deltaP : LegWf (Leg.read s (legPtrAt p idx)) →
    (Market.read t m).totalPosPnl.toNat + slotPosPnl mk (Leg.read s (legPtrAt p idx)) =
    (Market.read s m).totalPosPnl.toNat + slotPosPnl mk (Leg.read t (legPtrAt p idx))

/-- Convert a `DmpBookStep` on `sPre`→`sPost` into `PflUpdOk` + 4 market-book deltas on committed accounts. -/
theorem dmpBookStep_to_pflUpdOk {mk : Pubkey} {d m p idx : Ptr} {s t : SvmState} {pPre pPost : ChainAcct}
    (hStep : DmpBookStep d m p mk idx s t)
    (hPreLegs : ∀ j < 8, legOf pPre j = Leg.read s (legPtrAt p (UInt64.ofNat j)))
    (hPostLegs : ∀ j < 8, legOf pPost j = Leg.read t (legPtrAt p (UInt64.ofNat j)))
    (hPreWf : ∀ j < 8, LegWf (legOf pPre j)) (hPreDm : PflDistinctMids pPre) :
    PflUpdOk mk (Market.read s m).marketId pPre pPost ∧
    (Market.read t m).rawBasisLong.toNat + pflMktLong mk pPre =
      (Market.read s m).rawBasisLong.toNat + pflMktLong mk pPost ∧
    (Market.read t m).rawBasisShort.toNat + pflMktShort mk pPre =
      (Market.read s m).rawBasisShort.toNat + pflMktShort mk pPost ∧
    (Market.read t m).activeLegs.toNat + pflMktActive mk pPre =
      (Market.read s m).activeLegs.toNat + pflMktActive mk pPost ∧
    (Market.read t m).totalPosPnl.toNat + pflMktPosPnl mk pPre =
      (Market.read s m).totalPosPnl.toNat + pflMktPosPnl mk pPost := by
  have hOfNat : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
  have hOther : ∀ j < 8, j ≠ idx.toNat → legOf pPost j = legOf pPre j := fun j hj hne => by
    rw [hPostLegs j hj, hPreLegs j hj]
    have hNeU : UInt64.ofNat j ≠ idx := fun he => hne (by
      have := congrArg UInt64.toNat he
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at this
      exact this)
    have hJlt : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact hStep.otherLeg (UInt64.ofNat j) hJlt hNeU
  have hPreIdx : legOf pPre idx.toNat = Leg.read s (legPtrAt p idx) := by
    rw [hPreLegs idx.toNat hStep.idxLt, hOfNat]
  have hPostIdx : legOf pPost idx.toNat = Leg.read t (legPtrAt p idx) := by
    rw [hPostLegs idx.toNat hStep.idxLt, hOfNat]
  have hWfIdx : LegWf (Leg.read s (legPtrAt p idx)) := hPreIdx ▸ hPreWf _ hStep.idxLt
  have hWf : ∀ j < 8, LegWf (legOf pPost j) := fun j hj => by
    by_cases eq : j = idx.toNat
    · subst eq
      rw [hPostIdx]
      exact hStep.legWf hWfIdx
    · rw [hOther j hj eq]
      exact hPreWf j hj
  have hSlot : ∀ j < 8, legOf pPost j = legOf pPre j ∨ (legOf pPost j).active = 0 ∨
      ((legOf pPost j).market = mk ∧ (legOf pPost j).marketId = (Market.read s m).marketId) := fun j hj => by
    by_cases eq : j = idx.toNat
    · subst eq
      rw [hPostIdx, hPreIdx]
      rcases hStep.legSlot with hEq | ⟨_, _, _, h0 | hMk⟩
      · exact Or.inl hEq
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr hMk)
    · exact Or.inl (hOther j hj eq)
  have hDm : PflDistinctMids pPost := fun i j hi hj ha1 ha2 hmid => by
    have toOld {k} (hk : k < 8) (ha : (legOf pPost k).active ≠ 0) :
        (legOf pPre k).active ≠ 0 ∧ (legOf pPre k).marketId = (legOf pPost k).marketId := by
      by_cases eq : k = idx.toNat
      · subst eq
        rw [hPostIdx] at ha ⊢
        rw [hPreIdx]
        rcases hStep.legSlot with hEq | ⟨hsa, _, hsm, h0 | ⟨_, htm⟩⟩
        · exact ⟨hEq ▸ ha, (congrArg Leg.marketId hEq).symm⟩
        · exact absurd h0 ha
        · exact ⟨hsa, hsm.trans htm.symm⟩
      · rw [hOther k hk eq] at ha ⊢
        exact ⟨ha, rfl⟩
    obtain ⟨oa1, om1⟩ := toOld hi ha1
    obtain ⟨oa2, om2⟩ := toOld hj ha2
    exact hPreDm i j hi hj oa1 oa2 (om1.trans (hmid.trans om2.symm))
  have hOtherMkt : ∀ mk', mk' ≠ mk →
      pflMktLong mk' pPost = pflMktLong mk' pPre ∧ pflMktShort mk' pPost = pflMktShort mk' pPre ∧
      pflMktActive mk' pPost = pflMktActive mk' pPre ∧ pflMktPosPnl mk' pPost = pflMktPosPnl mk' pPre := by
    intro mk' hne
    have hSlotEq (f : Leg → Nat) (hf : ∀ L, L.active = 0 ∨ L.market ≠ mk' → f L = 0) :
        pflSlotSum f pPost = pflSlotSum f pPre := by
      have hs := pflSlotSum_single_slot (f := f) hStep.idxLt hOther
      have hSame : f (legOf pPost idx.toNat) = f (legOf pPre idx.toNat) := by
        rw [hPostIdx, hPreIdx]
        rcases hStep.legSlot with hEq | ⟨_, hsm, _, h0 | ⟨htm, _⟩⟩
        · rw [hEq]
        · rw [hf _ (.inl h0), hf _ (.inr (hsm.symm ▸ hne.symm))]
        · rw [hf _ (.inr (htm.symm ▸ hne.symm)), hf _ (.inr (hsm.symm ▸ hne.symm))]
      omega
    exact ⟨hSlotEq (slotLong mk') fun L h => h.elim (fun h0 => by simp [slotLong, h0])
        (fun hne' => by simp [slotLong, hne']),
      hSlotEq (slotShort mk') fun L h => h.elim (fun h0 => by simp [slotShort, h0])
        (fun hne' => by simp [slotShort, hne']),
      hSlotEq (slotActive mk') fun L h => h.elim (fun h0 => by simp [slotActive, h0])
        (fun hne' => by simp [slotActive, hne']),
      hSlotEq (slotPosPnl mk') fun L h => h.elim (fun h0 => by simp [slotPosPnl, h0])
        (fun hne' => by simp [slotPosPnl, hne'])⟩
  have sL := pflSlotSum_single_slot (f := slotLong mk) hStep.idxLt hOther
  have sS := pflSlotSum_single_slot (f := slotShort mk) hStep.idxLt hOther
  have sA := pflSlotSum_single_slot (f := slotActive mk) hStep.idxLt hOther
  have sP := pflSlotSum_single_slot (f := slotPosPnl mk) hStep.idxLt hOther
  rw [hPreIdx, hPostIdx] at sL sS sA sP
  have dL := hStep.deltaL hWfIdx
  have dS := hStep.deltaS hWfIdx
  have dA := hStep.deltaA hWfIdx
  have dP := hStep.deltaP hWfIdx
  refine ⟨⟨hWf, hDm, hSlot, hOtherMkt⟩, ?_, ?_, ?_, ?_⟩
  · unfold pflMktLong
    omega
  · unfold pflMktShort
    omega
  · unfold pflMktActive
    omega
  · unfold pflMktPosPnl
    omega

/-- Lift a `DMPCtx` step satisfying `DmpBookStep` (when `w.dexKey = u.b.key 0`) to `MarketBookInv`. -/
theorem dmp_marketBookInv {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (u : DMPCtx c metas signers ix w.progId) (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (mem : MemStackOr u.b.sPre sPost (TypedKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (step : w.dexKey = u.b.key 0 →
      ∃ idx, DmpBookStep (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) (u.b.key 1) idx u.b.sPre sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  have read (i : Fin 3) (wr : metaIsWritable metas (u.b.key i) = true) :=
    (readback_of_header (b := u.b) ⟨u.hnd i, wr⟩
      (u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd i))).1
  have rd := read 0 u.wD
  have rm := read 1 u.wM
  have rp := read 2 u.wP
  have oldD := dmp_acct_eq u.b u.hD
  have oldM := dmp_acct_eq u.b u.hM
  have oldP := dmp_acct_eq u.b u.hP
  have dp : dexOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 0)) = Dex.read sPost (u.b.dataPtr 0) :=
    rd.readStruct (svm_codec Dex) (by simpa only [oldD, u.szD] using Nat.le_refl _)
  have mp : mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1)) = Market.read sPost (u.b.dataPtr 1) :=
    rm.readStruct (svm_codec Market) (by simpa only [oldM, u.szM] using Nat.le_refl _)
  have hFitP : portfolioLayout.totalSize.toNat ≤ (u.b.acct 2).data.size := by
    rw [oldP, u.szP]
    exact Nat.le_refl _
  obtain ⟨_, hPreLegs0, _⟩ := portfolioLayout.readBytes_pre u.b (i := 2) (u.hnd 2) hFitP
  obtain ⟨hPostHdr, hPostLegs⟩ := rp.readArray portfolioLayout hFitP
  have hPreLegs : ∀ j < 8, legOf u.oP j = Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) :=
    fun j hj => (congrArg (fun x => legOf x j) oldP.symm).trans (hPreLegs0 j hj)
  have fr := TypedMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg u.b.key (Fin.ext e))
        rcases List.mem_cons.mp e with e | e
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext e)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp e)))))
  have linkM : (mktOf u.oM).dex = u.b.key 0 := (congrArg Market.dex u.rdM).trans u.mktDex
  have linkMPost : (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).dex = u.b.key 0 :=
    (congrArg Market.dex mp).trans (ident.2.2.1.trans u.mktDex)
  have linkP : (pflOf u.oP).dex = u.b.key 0 := (congrArg PortfolioHeader.dex u.rdP).trans u.pflDex
  have linkPPost : (pflOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 2))).dex = u.b.key 0 :=
    (congrArg PortfolioHeader.dex hPostHdr).trans (ident.2.2.2.2.trans u.pflDex)
  have hMktLivePost : IsMktAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1)) :=
    ⟨rm.owner_eq.trans (oldM ▸ u.ownM), rm.data_size_eq.trans (oldM ▸ u.szM), by
      change (mktOf _).magic = _
      rw [mp, ident.2.1, ← u.rdM]
      exact u.magM⟩
  have hPflLivePost : IsPflAcct w.progId ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 2)) :=
    ⟨rp.owner_eq.trans (oldP ▸ u.ownP), rp.data_size_eq.trans (oldP ▸ u.szP), by
      change (pflOf _).magic = _
      rw [show pflOf _ = PortfolioHeader.read sPost (u.b.dataPtr 2) from hPostHdr, ident.2.2.2.1, ← u.rdP]
      exact u.magP⟩
  by_cases eqW : w.dexKey = u.b.key 0
  · obtain ⟨idx, hStep⟩ := step eqW
    have hMPre : MarketAt w.progId w.dexKey c (u.b.key 1) u.oM := ⟨u.hM, ⟨u.ownM, u.szM, u.magM⟩, linkM.trans eqW.symm⟩
    have hMPost : MarketAt w.progId w.dexKey (commitTx c metas signers sPost) (u.b.key 1)
        ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1)) :=
      ⟨rm.lookup, hMktLivePost, linkMPost.trans eqW.symm⟩
    have hPPre : PortfolioAt w.progId w.dexKey c (u.b.key 2) u.oP :=
      ⟨u.hP, ⟨u.ownP, u.szP, u.magP⟩, linkP.trans eqW.symm⟩
    have hPPost : PortfolioAt w.progId w.dexKey (commitTx c metas signers sPost) (u.b.key 2)
        ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 2)) :=
      ⟨rp.lookup, hPflLivePost, linkPPost.trans eqW.symm⟩
    have hPrePfl := h.2.2.choose_spec.2.2.2.1 (u.b.key 2) u.oP hPPre
    obtain ⟨hUpd, dL, dS, dA, dP⟩ := dmpBookStep_to_pflUpdOk hStep hPreLegs hPostLegs hPrePfl.1 hPrePfl.2.1
    rw [← u.rdM] at hUpd dL dS dA dP
    rw [← mp] at dL dS dA dP
    have hNextEq : (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
        (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
      rw [eqW, dp, hStep.nextId, show c.acctOrEmpty (u.b.key 0) = u.oD from dmp_acctOrEmpty u.hD]
      exact congrArg Dex.nextMarketId u.rdD.symm
    have hResD : (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).totalResidual.toNat +
        (mktOf u.oM).realizedPool.toNat =
        (dexOf (c.acctOrEmpty w.dexKey)).totalResidual.toNat +
        (mktOf ((commitTx c metas signers sPost).acctOrEmpty (u.b.key 1))).realizedPool.toNat := by
      have sr := hStep.res
      unfold ResidualDelta at sr
      rw [eqW, dp, mp, show c.acctOrEmpty (u.b.key 0) = u.oD from dmp_acctOrEmpty u.hD]
      have hd0 : dexOf u.oD = Dex.read u.b.sPre (u.b.dataPtr 0) := u.rdD
      have hm0 : mktOf u.oM = Market.read u.b.sPre (u.b.dataPtr 1) := u.rdM
      rw [hd0, hm0]
      exact sr
    refine ⟨MarketBookInv.of_single_mp_update h hNextEq hMPre hMPost hPPre hPPost
      (fun k ne => by
        by_cases eqD : k = u.b.key 0
        · subst k
          exact mktBij_of_sized u.hD rd.lookup u.szD (rd.data_size_eq.trans (oldD ▸ u.szD)) (by decide)
        by_cases eqP : k = u.b.key 2
        · subst k
          exact mktBij_of_sized u.hP rp.lookup u.szP (rp.data_size_eq.trans (oldP ▸ u.szP)) (by decide)
        exact mktBij_of_framed fr (not_or.mpr ⟨eqD, not_or.mpr ⟨ne, eqP⟩⟩))
      (fun k ne => by
        by_cases eqD : k = u.b.key 0
        · subst k
          exact pflBij_of_sized u.hD rd.lookup u.szD (rd.data_size_eq.trans (oldD ▸ u.szD)) (by decide)
        by_cases eqM : k = u.b.key 1
        · subst k
          exact pflBij_of_sized u.hM rm.lookup u.szM (rm.data_size_eq.trans (oldM ▸ u.szM)) (by decide)
        exact pflBij_of_framed fr (not_or.mpr ⟨eqD, not_or.mpr ⟨eqM, ne⟩⟩))
      hResD (by
        rw [mp]
        exact hStep.resolved (u.rdM ▸ h.2.1 (u.b.key 1) u.oM hMPre))
      (by
        rw [mp, hStep.mid]
        exact (congrArg Market.marketId u.rdM).symm) hUpd dL dS dA dP, hNextEq⟩
  · have neM := key_ne_dex u.b 1 inv u.hM (u.szM ▸ by decide)
    have neP := key_ne_dex u.b 2 inv u.hP (u.szP ▸ by decide)
    obtain ⟨dx, _, hdx, _⟩ := inv
    obtain ⟨dx', hdx', _, bytes⟩ := fr.present _ _ (not_or.mpr ⟨eqW, not_or.mpr ⟨neM, neP⟩⟩) hdx
    have hDexEq : dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey) = dexOf (c.acctOrEmpty w.dexKey) := by
      simp only [Chain.acctOrEmpty, hdx', hdx, dexOf, bytes]
    refine ⟨MarketBookInv.of_preserved_fields h (congrArg Dex.totalResidual hDexEq) (hDexEq ▸ Nat.le_refl _)
      (fun k =>
        if eqD : k = u.b.key 0 then
          eqD ▸ mktBij_of_sized u.hD rd.lookup u.szD (rd.data_size_eq.trans (oldD ▸ u.szD)) (by decide)
        else if eqM : k = u.b.key 1 then eqM ▸
          ⟨fun a ha => absurd (ha.2.2.symm.trans (Option.some.inj (rm.lookup.symm.trans ha.1) ▸ linkMPost)) eqW,
           fun o ho => absurd (ho.2.2.symm.trans (Option.some.inj (u.hM.symm.trans ho.1) ▸ linkM)) eqW⟩
        else if eqP : k = u.b.key 2 then
          eqP ▸ mktBij_of_sized u.hP rp.lookup u.szP (rp.data_size_eq.trans (oldP ▸ u.szP)) (by decide)
        else mktBij_of_framed fr (not_or.mpr ⟨eqD, not_or.mpr ⟨eqM, eqP⟩⟩))
      (fun k =>
        if eqD : k = u.b.key 0 then
          eqD ▸ pflBij_of_sized u.hD rd.lookup u.szD (rd.data_size_eq.trans (oldD ▸ u.szD)) (by decide)
        else if eqM : k = u.b.key 1 then
          eqM ▸ pflBij_of_sized u.hM rm.lookup u.szM (rm.data_size_eq.trans (oldM ▸ u.szM)) (by decide)
        else if eqP : k = u.b.key 2 then eqP ▸
          ⟨fun a ha => absurd (ha.2.2.symm.trans (Option.some.inj (rp.lookup.symm.trans ha.1) ▸ linkPPost)) eqW,
           fun o ho => absurd (ho.2.2.symm.trans (Option.some.inj (u.hP.symm.trans ho.1) ▸ linkP)) eqW⟩
        else pflBij_of_framed fr (not_or.mpr ⟨eqD, not_or.mpr ⟨eqM, eqP⟩⟩)),
      congrArg Dex.nextMarketId hDexEq⟩

#print axioms dmpBookStep_to_pflUpdOk
#print axioms dmp_marketBookInv

end Percolator.Verify.TypedMarketBookT1Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT1Aux."
