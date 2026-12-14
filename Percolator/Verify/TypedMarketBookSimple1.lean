import Percolator.Verify.TypedMarketBookVault
import Percolator.Verify.TypedMarketBookKernels1
import Percolator.Verify.TypedPoolBucketSimple

/-!
# Simple Lifecycle Ops Part 1 Preserve `MarketBookInv` (Issue #146)

Handles `updateOracle`, `startWindDown`, `setPortfolioMatcher`, `resolveMarket`, and `initPortfolio`.
-/

namespace Percolator.Verify.TypedMarketBookSimple1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame
open TypedSimpleWire TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2
open TypedMarketBookKernels1
open TypedChainSums.Transport (key_ne_dex)

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {t : SvmState}

theorem dirty01_slots {n : Nat} (b : TxSlotBundle c metas signers ix w.progId n)
    {i j : Fin n} {a1 a2 : ChainAcct} {sz1 sz2 : UInt64}
    (ni : b.nonDup i = true) (nj : b.nonDup j = true)
    (h1 : c.accts (b.key i) = some a1) (h2 : c.accts (b.key j) = some a2)
    (s1 : a1.data.size = sz1.toNat) (s2 : a2.data.size = sz2.toNat) :
    ∀ x, (inSpan (b.dataPtr i.val) sz1 x ∨ inSpan (b.dataPtr j.val) sz2 x) →
      b.inDirtyDataSlots [i.val, j.val] x := by
  intro x hx
  rcases hx with h | h
  · obtain ⟨k, hm, hnd, hs⟩ := TypedMarketSumsTransport.span_dirty b i ni h1 s1 x h
    exact ⟨k, List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hm)), hnd, hs⟩
  · obtain ⟨k, hm, hnd, hs⟩ := TypedMarketSumsTransport.span_dirty b j nj h2 s2 x h
    exact ⟨k, List.mem_cons_of_mem _ (List.mem_singleton.mpr (List.mem_singleton.mp hm)), hnd, hs⟩

theorem dex_unchanged_of_framed (inv : w.Inv c) {post : AccountDb} {D : Pubkey → Prop}
    (fr : CreditFrame c post D) (clean : ¬ D w.dexKey) :
    dexOf (post.acctOrEmpty w.dexKey) = dexOf (c.acctOrEmpty w.dexKey) := by
  obtain ⟨d, _, hd, _, _⟩ := inv
  obtain ⟨d', hd', _, bytes⟩ := fr.present w.dexKey d clean hd
  simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes]

theorem updateOracle_preserves_marketBookInv (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨b, a, ha, _⟩ := (oracle_effect bounds run).1
  obtain ⟨hOwn, sz, hMag, wr, hv, mem⟩ := (oracle_effect bounds run).2 b a ha
  have old : b.tx.acct 0 = a := acctOrEmpty_eq_of_lookup ha
  have eqPost := (TypedSimpleWire.oracleRules b hv run).2.2.2.2.2.2.2.2.2.2
  have frame := mem.weaken (TypedMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) ha sz)
  have fr := TypedMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) (dirty := (· = b.mktKey)) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have neD : w.dexKey ≠ b.mktKey := key_ne_dex b.tx 0 inv ha (sz ▸ by decide)
  have hDex := dex_unchanged_of_framed inv fr neD
  obtain ⟨a', ha', hOwn', hSz', _, read⟩ := Market.readBytes_commitTx b.tx rfl frame
    (b.allNonDup 0) ha (sz ▸ Nat.le_refl _) wr
  have pre := Market.readBytes_eq_read_pre b.tx (b.allNonDup 0)
    (by simpa only [old, sz] using Nat.le_refl Market.size.toNat)
  have hR : mktOf a' = Market.read t b.mktData := read
  have hP : mktOf a = Market.read b.tx.sPre b.mktData := (congrArg mktOf old.symm).trans pre
  have hF := congrArg (fun m => (m.magic, m.dex, m.marketId, m.rawBasisLong, m.rawBasisShort,
    m.activeLegs, m.totalPosPnl, m.realizedPool, m.status, m.oiLong, m.oiShort,
    m.resolvedNum, m.resolvedDen)) eqPost
  simp only [Prod.mk.injEq] at hF
  obtain ⟨hMag', hDexM', hMid', hRL', hRS', hAL', hPP', hRP', hSt', hO1', hO2', hRN', hRD'⟩ := hF
  rw [← hR, ← hP] at hMag' hDexM' hMid' hRL' hRS' hAL' hPP' hRP' hSt' hO1' hO2' hRN' hRD'
  have hBook : MktBookEq (mktOf a) (mktOf a') :=
    ⟨hMid', hRL', hRS', hAL', hPP', hRP', fun hr hst => by
      obtain ⟨o1, o2, r1, r2, al, hm, hd, hz⟩ := hr (hSt'.symm.trans hst)
      exact ⟨hO1'.trans o1, hO2'.trans o2, hRL'.trans r1, hRS'.trans r2, hAL'.trans al,
        by
          rw [hPP', hRN', hRP', hRD']
          exact hm,
        by
          rw [hPP', hRD']
          exact hd,
        fun h0 => hPP'.trans (hz (hRD'.symm.trans h0))⟩⟩
  refine ⟨MarketBookInv.of_preserved_fields h (congrArg Dex.totalResidual hDex)
      (hDex ▸ Nat.le_refl _) (fun k => ?_) (fun k => ?_), congrArg Dex.nextMarketId hDex⟩
  · by_cases eq : k = b.mktKey
    · subst k
      exact ⟨fun x hx => by
          cases Option.some.inj (ha'.symm.trans hx.1)
          exact ⟨a, ⟨ha, ⟨hOwn, sz, hMag⟩, hDexM'.symm.trans hx.2.2⟩, hBook⟩,
        fun x hx => by
          cases Option.some.inj (ha.symm.trans hx.1)
          exact ⟨a', ⟨ha', ⟨hOwn'.trans hOwn, hSz'.trans sz, hMag'.trans hMag⟩, hDexM'.trans hx.2.2⟩, hBook⟩⟩
    · exact mktBij_of_framed fr eq
  · by_cases eq : k = b.mktKey
    · subst k
      exact pflBij_of_sized ha ha' sz (hSz'.trans sz) (by decide)
    · exact pflBij_of_framed fr eq

theorem startWindDown_preserves_marketBookInv (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨b, _, _, ⟨a', ha', hOwn', hSz', hdr⟩, _⟩ := (startWindDown_effect bounds run).1
  have mem := (startWindDown_effect bounds run).2 b
  have fr := TypedMarketSumsTransport.avoid_frame bounds
    (mem.weaken (TypedMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) b.mkt_some b.mkt_size))
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) (dirty := (· = b.mktKey)) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have hDex := dex_unchanged_of_framed inv fr (key_ne_dex b.tx 0 inv b.mkt_some (b.mkt_size ▸ by decide))
  change mktOf a' = { mktOf b.mktAcct with status := STATUS_WINDDOWN } at hdr
  have hBook : MktBookEq (mktOf b.mktAcct) (mktOf a') := by
    rw [hdr]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ hSt => by
      dsimp only at hSt
      exact absurd hSt (by decide)⟩
  have hMag' : (mktOf a').magic = (mktOf b.mktAcct).magic := by rw [hdr]
  have hDexM' : (mktOf a').dex = (mktOf b.mktAcct).dex := by rw [hdr]
  refine ⟨MarketBookInv.of_preserved_fields h (congrArg Dex.totalResidual hDex)
      (hDex ▸ Nat.le_refl _) (fun k => ?_) (fun k => ?_), congrArg Dex.nextMarketId hDex⟩
  · by_cases eq : k = b.mktKey
    · subst k
      exact ⟨fun x hx => by
          cases Option.some.inj (ha'.symm.trans hx.1)
          exact ⟨b.mktAcct, ⟨b.mkt_some, ⟨b.mkt_owner, b.mkt_size, hMag'.symm.trans hx.2.1.2.2⟩,
            hDexM'.symm.trans hx.2.2⟩, hBook⟩,
        fun x hx => by
          cases Option.some.inj (b.mkt_some.symm.trans hx.1)
          exact ⟨a', ⟨ha', ⟨hOwn', hSz', hMag'.trans hx.2.1.2.2⟩,
            hDexM'.trans hx.2.2⟩, hBook⟩⟩
    · exact mktBij_of_framed fr eq
  · by_cases eq : k = b.mktKey
    · subst k
      exact pflBij_of_sized b.mkt_some ha' b.mkt_size hSz' (by decide)
    · exact pflBij_of_framed fr eq

theorem setPortfolioMatcher_preserves_marketBookInv (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨b, old, ho, _, _, a', ha', hOwn', hSz', hdr, slots, _⟩ := (setPortfolioMatcher_effect bounds run).1
  obtain ⟨old', ho', hOwn, hSz, hMag, mem⟩ := (setPortfolioMatcher_effect bounds run).2 b
  cases Option.some.inj (ho.symm.trans ho')
  have fr := TypedMarketSumsTransport.avoid_frame bounds
    (mem.weaken (TypedMarketSumsTransport.span_dirty b.tx 0 (b.allNonDup 0) ho hSz))
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0]) (dirty := (· = b.pflKey)) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have hDex := dex_unchanged_of_framed inv fr (key_ne_dex b.tx 0 inv ho (hSz ▸ by decide))
  have hLegs : ∀ j < 8, legOf a' j = legOf old j := fun j hj => by
    change portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes old.data j
    have h1 := portfolioLayout.slotListBytes_getElem a'.data (i := j) hj
    have h2 := portfolioLayout.slotListBytes_getElem old.data (i := j) hj
    rw [← h1, ← h2]
    simp only [slots]
  have hMag' : (pflOf a').magic = (pflOf old).magic := by
    change (PortfolioHeader.readBytes a'.data).magic = (PortfolioHeader.readBytes old.data).magic
    rw [hdr]
  have hDexP' : (pflOf a').dex = (pflOf old).dex := by
    change (PortfolioHeader.readBytes a'.data).dex = (PortfolioHeader.readBytes old.data).dex
    rw [hdr]
  refine ⟨MarketBookInv.of_preserved_fields h (congrArg Dex.totalResidual hDex)
      (hDex ▸ Nat.le_refl _) (fun k => ?_) (fun k => ?_), congrArg Dex.nextMarketId hDex⟩
  · by_cases eq : k = b.pflKey
    · subst k
      exact mktBij_of_sized ho ha' hSz hSz' (by decide)
    · exact mktBij_of_framed fr eq
  · by_cases eq : k = b.pflKey
    · subst k
      exact ⟨fun x hx => by
          cases Option.some.inj (ha'.symm.trans hx.1)
          exact ⟨old, ⟨ho, ⟨hOwn, hSz, hMag⟩, hDexP'.symm.trans hx.2.2⟩, hLegs⟩,
        fun x hx => by
          cases Option.some.inj (ho.symm.trans hx.1)
          exact ⟨a', ⟨ha', ⟨hOwn', hSz', hMag'.trans hMag⟩, hDexP'.trans hx.2.2⟩, hLegs⟩⟩
    · exact pflBij_of_framed fr eq

theorem resolveMarket_preserves_marketBookInv (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨b1, d1, m1, hd1, hm1, _, _, hO1, hO2, hR1, hR2, hAL, _⟩ := (resolveMarket_effect bounds run).1
  obtain ⟨b, d, m, mid, hd, hm, dl, ml, link, pf, mem, rd, rm, tail⟩ := (resolveMarket_effect bounds run).2
  have hmEq : m1 = m := Option.some.inj (hm1.symm.trans hm)
  rw [hmEq] at hO1 hO2 hR1 hR2 hAL
  have frTail := (TypedTradeWire1.sweepResolvedDust_frame pf tail).weaken fun _ hx =>
    hx.imp (Core.Kernels.Specs.inFieldSpans_inSpan pf.vd (by decide))
      (Core.Kernels.Specs.inFieldSpans_inSpan pf.vm (by decide))
  have frame := ((mem.weaken fun _ => Or.inr).trans_same frTail).weaken
    (dirty01_slots b.tx (i := 0) (j := 1) (b.allNonDup 0) (b.allNonDup 1) hd hm dl.2.1 ml.2.1)
  have fr := TypedMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0, 1])
      (dirty := fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg b.tx.key (Fin.ext e))
        · exact Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp e))))
  have rd0 := (readback_of_header (b := b.tx) (i := 0) ⟨b.allNonDup 0, b.dex_writable⟩
    (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 0))).1
  have rm1 := (readback_of_header (b := b.tx) (i := 1) ⟨b.allNonDup 1, b.mkt_writable⟩
    (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 1))).1
  have oldD : b.tx.acct 0 = d := acctOrEmpty_eq_of_lookup hd
  have oldM : b.tx.acct 1 = m := acctOrEmpty_eq_of_lookup hm
  have hDPost : dexOf ((commitTx c metas signers t).acctOrEmpty b.dexKey) = Dex.read t b.dexData :=
    rd0.readStruct (svm_codec Dex) (by simpa only [oldD, dl.2.1] using Nat.le_refl Dex.size.toNat)
  have hMPost : mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey) = Market.read t b.mktData :=
    rm1.readStruct (svm_codec Market) (by simpa only [oldM, ml.2.1] using Nat.le_refl Market.size.toNat)
  have sw := sweep_book pf tail
  have ident := (TypedTradeWire1.sweepResolvedDust_id pf tail).1.2
  have hResMid : ResolvedMktInv (Market.read mid b.mktData) := by
    intro _
    rw [rm]
    refine ⟨hO1, hO2, hR1, hR2, hAL, ?_, Nat.le_refl _, fun h0 => h0⟩
    have hMin : (min (mktOf m).realizedPool (mktOf m).totalPosPnl).toNat ≤ (mktOf m).realizedPool.toNat := by
      rw [UInt64ArithAuto.toNat_min]
      exact Nat.min_le_left _ _
    exact (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_right (mktOf m).totalPosPnl.toNat hMin)
  have hResPost : ResolvedMktInv (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)) := by
    rw [hMPost]
    exact sw.2.2.2.2.2.2.2 hResMid
  have hMktEqs : (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).marketId = (mktOf m).marketId ∧
      (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).rawBasisLong = (mktOf m).rawBasisLong ∧
      (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).rawBasisShort = (mktOf m).rawBasisShort ∧
      (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).activeLegs = (mktOf m).activeLegs ∧
      (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).totalPosPnl = (mktOf m).totalPosPnl := by
    rw [hMPost]
    exact ⟨sw.2.2.1.trans (by rw [rm]), sw.2.2.2.1.trans (by rw [rm]),
      sw.2.2.2.2.1.trans (by rw [rm]), sw.2.2.2.2.2.1.trans (by rw [rm]),
      sw.2.2.2.2.2.2.1.trans (by rw [rm])⟩
  have hMktLivePost : IsMktAcct w.progId ((commitTx c metas signers t).acctOrEmpty b.mktKey) := by
    refine ⟨rm1.owner_eq.trans (oldM ▸ ml.1), rm1.data_size_eq.trans (oldM ▸ ml.2.1), ?_⟩
    change (mktOf _).magic = _
    rw [hMPost, ident.1, rm]
    exact ml.2.2
  have hMktDexPost : (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).dex = b.dexKey := by
    rw [hMPost, ident.2.1, rm]
    exact link
  have hPflBij : ∀ k, PflBijAt w.progId w.dexKey c (commitTx c metas signers t) k := fun k => by
    by_cases eqD : k = b.dexKey
    · subst k
      exact pflBij_of_sized hd rd0.lookup dl.2.1 (rd0.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)
    by_cases eqM : k = b.mktKey
    · subst k
      exact pflBij_of_sized hm rm1.lookup ml.2.1 (rm1.data_size_eq.trans (oldM ▸ ml.2.1)) (by decide)
    exact pflBij_of_framed fr (not_or.mpr ⟨eqD, eqM⟩)
  by_cases eqW : w.dexKey = b.dexKey
  · have hNextEq : (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
        (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
      rw [eqW, hDPost, sw.2.1, rd, acctOrEmpty_eq_of_lookup hd]
    have hResDelta : (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).totalResidual.toNat +
        (mktOf m).realizedPool.toNat =
        (dexOf (c.acctOrEmpty w.dexKey)).totalResidual.toNat +
        (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).realizedPool.toNat := by
      have sr := sw.1
      unfold ResidualDelta at sr
      rw [rd, rm] at sr
      rw [eqW, hDPost, hMPost, acctOrEmpty_eq_of_lookup hd]
      exact sr
    refine ⟨MarketBookInv.of_single_mkt_update h hNextEq ⟨hm, ml, link.trans eqW.symm⟩
      ⟨rm1.lookup, hMktLivePost, hMktDexPost.trans eqW.symm⟩
      (fun k ne => by
        by_cases eqD : k = b.dexKey
        · subst k
          exact mktBij_of_sized hd rd0.lookup dl.2.1 (rd0.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)
        · exact mktBij_of_framed fr (not_or.mpr ⟨eqD, ne⟩))
      hPflBij hResDelta hResPost hMktEqs, hNextEq⟩
  · have neM : w.dexKey ≠ b.mktKey := key_ne_dex b.tx 1 inv hm (ml.2.1 ▸ by decide)
    have hDex := dex_unchanged_of_framed inv fr (not_or.mpr ⟨eqW, neM⟩)
    refine ⟨MarketBookInv.of_preserved_fields h (congrArg Dex.totalResidual hDex)
      (hDex ▸ Nat.le_refl _) (fun k => ?_) hPflBij, congrArg Dex.nextMarketId hDex⟩
    by_cases eqD : k = b.dexKey
    · subst k
      exact mktBij_of_sized hd rd0.lookup dl.2.1 (rd0.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)
    by_cases eqM : k = b.mktKey
    · subst k
      exact ⟨fun a ha => absurd (ha.2.2.symm.trans (by
          cases Option.some.inj (rm1.lookup.symm.trans ha.1)
          exact hMktDexPost)) eqW,
        fun old ho => absurd (ho.2.2.symm.trans (by
          cases Option.some.inj (hm.symm.trans ho.1)
          exact link)) eqW⟩
    exact mktBij_of_framed fr (not_or.mpr ⟨eqD, eqM⟩)

#print axioms updateOracle_preserves_marketBookInv
#print axioms resolveMarket_preserves_marketBookInv

end Percolator.Verify.TypedMarketBookSimple1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookSimple1."
