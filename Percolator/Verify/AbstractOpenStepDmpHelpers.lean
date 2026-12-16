import Percolator.Verify.AbstractOpenStepReadback
import Percolator.Verify.AbstractOpenStepCapital

namespace Percolator.Verify.AbstractOpenStepDmpHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractOpenOwnerTxRulesB
open Percolator.Verify.TypedOpenSettleEquity Percolator.Verify.AbstractLiqMode1Helpers2
open Percolator.Verify.AbstractOpenStepFrames Percolator.Verify.AbstractOpenStepCapital
open Percolator.Verify.AbstractOpenStepReadback
open Percolator.Verify.AbstractOpenStepMatcherLoop

theorem dmp_non_target_stutter
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} (u : DMPCtx c metas signers ix w.progId)
    (cert : TxCert (u.b.sPreCpi cpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNe : pKey ≠ u.b.key 2) :
    (commitTx c metas signers post).accts pKey = some pre := by
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hit => dmp_foot_dirty u hit
  obtain ⟨old, oldLookup, live, _⟩ := hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have ne0 : pKey ≠ u.b.key 0 := fun eq => by
    have same := Option.some.inj ((eq ▸ lookup).symm.trans u.hD)
    exact (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (u.szD.symm.trans (same ▸ live.2.1))
  have ne1 : pKey ≠ u.b.key 1 := fun eq => by
    have same := Option.some.inj ((eq ▸ lookup).symm.trans u.hM)
    exact (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (u.szM.symm.trans (same ▸ live.2.1))
  exact (u.b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken (fun _ => u.b.inDirtyDataSlots_sub_inDirtySlots))
    (fun i _ same _ => by
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      · exact ne0 same.symm
      · exact ne1 same.symm
      · exact hNe same.symm) (fun missing => by simp [lookup] at missing)).trans lookup

theorem dmp_target_readback
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler} (u : DMPCtx c metas signers ix w.progId)
    (cert : TxCert (u.b.sPreCpi cpi) post (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (lookup : c.accts pKey = some pre) (hTgt : pKey = u.b.key 2) :
    ∃ after : ChainAcct,
      (commitTx c metas signers post).accts pKey = some after ∧
      u.b.acct 2 = pre ∧
      mktOf (u.b.acct 1) = Market.read u.b.sPre (u.b.dataPtr 1) ∧
      portfolioEquity pre = portfolioEquityState u.b.sPre (u.b.dataPtr 2) ∧
      (∀ j < 8, legOf pre j = Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))) ∧
      (∀ j < 8, legEquity pre j = legEquityState u.b.sPre (u.b.dataPtr 2) (UInt64.ofNat j)) ∧
      (PortfolioInactiveZeroPnl pre ↔ InactiveLegsZeroPnl u.b.sPre (u.b.dataPtr 2)) ∧
      portfolioEquity after = portfolioEquityState post (u.b.dataPtr 2) ∧
      (∀ j < 8, legEquity after j = legEquityState post (u.b.dataPtr 2) (UInt64.ofNat j)) ∧
      (PortfolioInactiveZeroPnl after ↔ InactiveLegsZeroPnl post (u.b.dataPtr 2)) := by
  have hPreEq : u.b.acct 2 = pre := AgaveAuto.acctOrEmpty_eq_of_lookup (hTgt ▸ lookup)
  have hFitP : PflOff.size.toNat ≤ (u.b.acct 2).data.size := Nat.le_of_eq (dmp_acct_eq u.b u.hP ▸ u.szP).symm
  have hFitM : Market.size.toNat ≤ (u.b.acct 1).data.size := Nat.le_of_eq (dmp_acct_eq u.b u.hM ▸ u.szM).symm
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    cert.1.weaken fun _ hit => dmp_foot_dirty u hit
  have hHdr := u.b.hdr_unchanged_of_inDirtyDataSlots frame (u.hnd 2)
  obtain ⟨after, hLk, _, _, _, _, hEqPost, hLegEqPost, hCleanPost⟩ :=
    commit_portfolio_read u.b (u.hnd 2) u.wP hFitP hHdr
  obtain ⟨_, hLegsPre, hEqPre, hLegEqPre, hCleanPre⟩ := pre_portfolio_read u.b (u.hnd 2) hFitP
  rw [hPreEq] at hLegsPre hEqPre hLegEqPre hCleanPre
  exact ⟨after, hTgt ▸ hLk, hPreEq, pre_market_read u.b (u.hnd 1) hFitM,
    hEqPre, hLegsPre, hLegEqPre, hCleanPre, hEqPost, hLegEqPost, hCleanPost⟩

private theorem legSpanValid {p i : Ptr} (vp : SpanValid p PflOff.size) (hi : i.toNat < 8) :
    SpanValid (legPtrAt p i) Leg.size :=
  legLayout_ptr p i ▸ Specs.legLayout.elemSpan_valid vp hi

theorem leg_single_slot_frame {p i : Ptr} {fs : List FieldSpan} {s t : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8)
    (hFit : ∀ f ∈ fs, f.off.toNat + f.size.toNat ≤ Leg.size.toNat)
    (hMem : MemStackOr s t (inFieldSpans (legPtrAt p i) fs)) :
    PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    (∀ (fo : UInt64) (sz : Nat), fo.toNat + sz ≤ Leg.size.toNat →
      (∀ f ∈ fs, f.off.toNat + f.size.toNat ≤ fo.toNat ∨ fo.toNat + sz ≤ f.off.toNat) →
      ∀ x, inSpanNat (legPtrAt p i + fo) sz x → t.mem x = s.mem x) := by
  have hElem := legLayout_ptr p i ▸ Specs.legLayout.elemPtr_toNat vp hi
  have hVLegI := legSpanValid vp hi
  refine ⟨?_, ?_, ?_⟩
  · apply PortfolioHeader.read_eq_of_memStackOr (vp.mono (by decide)) hMem
    rintro x ⟨_, _⟩ ⟨f, hf, _, _⟩
    have hAddI := (hVLegI.field_noWrap (hFit f hf)).1
    have : Specs.legLayout.hdrSize = PortfolioHeader.size.toNat := rfl
    omega
  · intro j hj hne
    have hElemJ := legLayout_ptr p j ▸ Specs.legLayout.elemPtr_toNat vp hj
    apply Leg.read_eq_of_memStackOr (legSpanValid vp hj) hMem
    rintro x ⟨_, _⟩ ⟨f, hf, _, _⟩
    have hF := hFit f hf
    have hAddI := (hVLegI.field_noWrap hF).1
    have hNe : j.toNat ≠ i.toNat := fun e => hne (UInt64.toNat_inj.mp e)
    have hL104 : Specs.legLayout.stride = 104 := rfl
    have hLSz : Leg.size.toNat = 104 := rfl
    rw [hL104] at hElem hElemJ
    omega
  · rintro fo sz hFo hDisj x ⟨_, _⟩
    have hAddF := (hVLegI.field_noWrap hFo).1
    apply hMem x
    rintro (hStk | ⟨f, hf, _, _⟩)
    · have := hVLegI.1
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega
    · have hAddI := (hVLegI.field_noWrap (hFit f hf)).1
      have hSep := hDisj f hf
      omega

private theorem leg_pres_of_fields {p i : Ptr} {s t : SvmState} (hi : i.toNat < 8)
    (hHdr : PortfolioHeader.read t p = PortfolioHeader.read s p)
    (hOther : ∀ j : UInt64, j.toNat < 8 → j ≠ i → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j))
    (hAct : (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active)
    (hLock : (Leg.read t (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm)
    (hPnl : (Leg.read t (legPtrAt p i)).posPnl = (Leg.read s (legPtrAt p i)).posPnl)
    (hSide : (Leg.read t (legPtrAt p i)).side = SIDE_FLAT ∨
      ((Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side ∧
        (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis)) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s p j) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hSum := TypedOpenSettleHelpers.sumPosPnl_of_other_eq hi hOther
  rw [hPnl] at hSum
  refine ⟨by
      unfold portfolioEquityState
      rw [hHdr]
      omega,
    fun j hj => by
      unfold legEquityState
      by_cases hji : j = i
      · rw [hji, hHdr, hLock, hPnl]
      · rw [hHdr, hOther j hj hji],
    fun hC => inactiveZero_of_single_slot hOther (fun ha => hPnl ▸ hC.1 i hi (hAct ▸ ha)) (fun ha hr => ?_) hC⟩
  rcases hSide with h | h
  · exact h
  · exact h.1 ▸ hC.2 i hi (hAct ▸ ha) (h.2 ▸ hr)

theorem leg_meta_write_pres {p i off sz : Ptr} {s t : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8) (hFit : off.toNat + sz.toNat ≤ Leg.size.toNat)
    (hMem : MemStackOr s t (inFieldSpans (legPtrAt p i) [⟨off, sz⟩]))
    (hAct : off.toNat + sz.toNat ≤ Leg.activeOff.toNat ∨ Leg.activeOff.toNat + 1 ≤ off.toNat)
    (hLock : off.toNat + sz.toNat ≤ Leg.lockedMmOff.toNat ∨ Leg.lockedMmOff.toNat + 8 ≤ off.toNat)
    (hPnl : off.toNat + sz.toNat ≤ Leg.posPnlOff.toNat ∨ Leg.posPnlOff.toNat + 8 ≤ off.toNat)
    (hSide : off.toNat + sz.toNat ≤ Leg.sideOff.toNat ∨ Leg.sideOff.toNat + 1 ≤ off.toNat)
    (hRaw : off.toNat + sz.toNat ≤ Leg.rawBasisOff.toNat ∨ Leg.rawBasisOff.toNat + 8 ≤ off.toNat) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s p j) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hVLegI := legSpanValid vp hi
  obtain ⟨hHdr, hOther, hField⟩ := leg_single_slot_frame vp hi (fun f hf => List.mem_singleton.mp hf ▸ hFit) hMem
  have hF (fo : UInt64) (fs : Nat) (hFo : fo.toNat + fs ≤ Leg.size.toNat)
      (hSep : off.toNat + sz.toNat ≤ fo.toNat ∨ fo.toNat + fs ≤ off.toNat) :=
    hField fo fs hFo (fun f hf => List.mem_singleton.mp hf ▸ hSep)
  exact leg_pres_of_fields hi hHdr hOther (hF Leg.activeOff 1 (by decide) hAct _ ⟨Nat.le_refl _, by omega⟩)
    (readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.lockedMmOff.toNat + 8 ≤ Leg.size.toNat)).2.1
      (hF Leg.lockedMmOff 8 (by decide) hLock))
    (readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.posPnlOff.toNat + 8 ≤ Leg.size.toNat)).2.1
      (hF Leg.posPnlOff 8 (by decide) hPnl))
    (Or.inr ⟨hF Leg.sideOff 1 (by decide) hSide _ ⟨Nat.le_refl _, by omega⟩,
      readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.rawBasisOff.toNat + 8 ≤ Leg.size.toNat)).2.1
        (hF Leg.rawBasisOff 8 (by decide) hRaw)⟩)

theorem leg_writeU8_memStackOr {p i off : Ptr} {v : UInt8} {s : SvmState}
    (_vp : SpanValid p PflOff.size) (_hi : i.toNat < 8) (_hOff : off.toNat + 1 ≤ Leg.size.toNat) :
    MemStackOr s (s.writeU8 (legPtrAt p i + off) v) (inFieldSpans (legPtrAt p i) [⟨off, 1⟩]) := by
  intro x hx
  have hNe : x ≠ legPtrAt p i + off := fun hEq => hx (Or.inr ⟨⟨off, 1⟩, List.mem_singleton_self _,
    hEq ▸ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩)
  simp [SvmState.writeU8, hNe]

theorem leg_writeU64_memStackOr {p i off : Ptr} {v : UInt64} {s : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8) (hOff : off.toNat + 8 ≤ Leg.size.toNat) :
    MemStackOr s (s.writeU64 (legPtrAt p i + off) v) (inFieldSpans (legPtrAt p i) [⟨off, 8⟩]) := by
  exact (storeU64_at_spec (legSpanValid vp hi) hOff ((storeU64_ok_iff ..).mpr rfl)).2

theorem leg_set_flat_zero_pres {p i : Ptr} {s u t : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8)
    (hS : Leg.set_side (legPtrAt p i) SIDE_FLAT s = .ok () u)
    (hR : Leg.set_rawBasis (legPtrAt p i) 0 u = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s p j) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hVLegI := legSpanValid vp hi
  obtain ⟨hH1, hO1, hF1⟩ := leg_single_slot_frame vp hi (fun f hf => List.mem_singleton.mp hf ▸ (by decide))
    ((storeU8_ok_iff ..).mp hS ▸ leg_writeU8_memStackOr vp hi (by decide))
  obtain ⟨hH2, hO2, hF2⟩ := leg_single_slot_frame vp hi (fun f hf => List.mem_singleton.mp hf ▸ (by decide))
    ((storeU64_ok_iff ..).mp hR ▸ leg_writeU64_memStackOr vp hi (by decide))
  have hF (fo : UInt64) (fs : Nat) (hFo : fo.toNat + fs ≤ Leg.size.toNat)
      (hS' : Leg.sideOff.toNat + 1 ≤ fo.toNat ∨ fo.toNat + fs ≤ Leg.sideOff.toNat)
      (hR' : Leg.rawBasisOff.toNat + 8 ≤ fo.toNat ∨ fo.toNat + fs ≤ Leg.rawBasisOff.toNat)
      (x : Ptr) (hx : inSpanNat (legPtrAt p i + fo) fs x) : t.mem x = s.mem x :=
    (hF2 fo fs hFo (fun f hf => List.mem_singleton.mp hf ▸ hR') x hx).trans
      (hF1 fo fs hFo (fun f hf => List.mem_singleton.mp hf ▸ hS') x hx)
  refine leg_pres_of_fields hi (hH2.trans hH1) (fun j hj hne => (hO2 j hj hne).trans (hO1 j hj hne))
    (hF Leg.activeOff 1 (by decide) (by decide) (by decide) _ ⟨Nat.le_refl _, by omega⟩)
    (readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.lockedMmOff.toNat + 8 ≤ Leg.size.toNat)).2.1
      (hF Leg.lockedMmOff 8 (by decide) (by decide) (by decide)))
    (readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.posPnlOff.toNat + 8 ≤ Leg.size.toNat)).2.1
      (hF Leg.posPnlOff 8 (by decide) (by decide) (by decide)))
    (Or.inl ?_)
  change t.mem (legPtrAt p i + Leg.sideOff) = SIDE_FLAT
  rw [hF2 Leg.sideOff 1 (by decide) (fun f hf => List.mem_singleton.mp hf ▸ (by decide)) _ ⟨Nat.le_refl _, by omega⟩,
    (storeU8_ok_iff ..).mp hS]
  simp [SvmState.writeU8]

theorem subU64_mem {base sz off d err r : UInt64} {s t : SvmState}
    (vb : SpanValid base sz) (hOff : off.toNat + 8 ≤ sz.toNat)
    (h : subU64At base off d err s = .ok r t) : MemStackOr s t (inFieldSpans base [⟨off, 8⟩]) := by
  obtain ⟨_, _, _, hSt⟩ := (subU64At_ok_iff ..).mp h
  exact (storeU64_at_spec vb hOff ((storeU64_ok_iff ..).mpr hSt)).2

theorem addU64_mem {base sz off d r : UInt64} {s t : SvmState}
    (vb : SpanValid base sz) (hOff : off.toNat + 8 ≤ sz.toNat)
    (h : addU64At base off d s = .ok r t) : MemStackOr s t (inFieldSpans base [⟨off, 8⟩]) := by
  obtain ⟨_, _, _, hSt⟩ := (addU64At_ok_iff ..).mp h
  exact (storeU64_at_spec vb hOff ((storeU64_ok_iff ..).mpr hSt)).2

theorem resolvedClaimCredit_equity {d m p pay pnl : Ptr} {s t : SvmState}
    (pf : PFrame d m p) (run : ResolvedClaimCreditStep d m p pay pnl s = .ok () t) :
    portfolioEquityState t p = portfolioEquityState s p + pay.toNat ∧
    (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s p j + pay.toNat) ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hFr {a b : SvmState} {W : Ptr → Prop} (fr : MemStackOr a b W) (cl : ∀ x, inSpan p PflOff.size x → ¬ W x) :
      portfolioEquityState b p = portfolioEquityState a p ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState b p j = legEquityState a p j) ∧
      (InactiveLegsZeroPnl a p → InactiveLegsZeroPnl b p) :=
    ⟨(equity_eq_of_memStackOr pf.vp (i := 0) (by decide) fr cl).2.2.1,
      fun _ hj => (equity_eq_of_memStackOr pf.vp hj fr cl).2.2.2,
      fun hc => hc.of_legs_eq (equity_eq_of_memStackOr pf.vp (i := 0) (by decide) fr cl).2.1⟩
  have hTail : ∀ {s1 : SvmState},
      ((if pnl > 0 then Market.sub_totalPosPnl m pnl >>= fun _ => pure () else pure ()) s1 = .ok () t) →
      portfolioEquityState t p = portfolioEquityState s1 p ∧
      (∀ j : UInt64, j.toNat < 8 → legEquityState t p j = legEquityState s1 p j) ∧
      (InactiveLegsZeroPnl s1 p → InactiveLegsZeroPnl t p) := by
    intro s1 h2
    split at h2
    · obtain ⟨_, u, hSub, hP⟩ := (bind_ok_iff ..).mp h2
      obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hP
      exact hFr (subU64_mem pf.vm (by decide : Market.totalPosPnlOff.toNat + 8 ≤ Market.size.toNat) hSub)
        (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hIn))
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h2
      exact ⟨rfl, fun _ _ => rfl, id⟩
  unfold ResolvedClaimCreditStep at run
  by_cases hPos : pay > 0
  · rw [ite_eq_left hPos] at run
    obtain ⟨_, u1, hSub1, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u2, hSub2, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, u3, hAddP, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨_, s1, hAddD, h2⟩ := (bind_ok_iff ..).mp run
    have hE1 := hFr (subU64_mem pf.vm (by decide : Market.realizedPoolOff.toNat + 8 ≤ Market.size.toNat) hSub1)
      (fun x hx hIn => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hIn))
    have hE2 := hFr (subU64_mem pf.vd (by decide : Dex.totalResidualOff.toNat + 8 ≤ Dex.size.toNat) hSub2)
      (fun x hx hIn => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hIn))
    have hE4 := hFr (addU64_mem pf.vd (by decide : Dex.totalCapitalOff.toNat + 8 ≤ Dex.size.toNat) hAddD)
      (fun x hx hIn => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hIn))
    have hAddEq := AbstractOpenStepCapital.add_capital_equity pf.vp hAddP
    obtain ⟨hT1, hT2, hT3⟩ := hTail h2
    exact ⟨by rw [hT1, hE4.1, hAddEq.1, hE2.1, hE1.1],
      fun j hj => by rw [hT2 j hj, hE4.2.1 j hj, hAddEq.2.1 j hj, hE2.2.1 j hj, hE1.2.1 j hj],
      fun hc => hT3 (hE4.2.2 (((hE2.2.2 (hE1.2.2 hc))).of_legs_eq (add_capital_legs_eq pf.vp hAddP)))⟩
  · rw [ite_eq_right hPos] at run
    cases u64_eq_zero_of_not_pos hPos
    exact hTail run

theorem freeLegIfEmpty_preserves_clean {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (run : freeLegIfEmpty p i s = .ok () t) :
    InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p := by
  obtain ⟨_, hClear, hKeep, hOther, _, _, _⟩ := freeLegIfEmpty_spec pf i hi s t run
  intro hc
  by_cases cond : (Leg.read s (legPtrAt p i)).active ≠ 0 ∧ (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∧
      (Leg.read s (legPtrAt p i)).rawBasis = 0 ∧ (Leg.read s (legPtrAt p i)).posPnl = 0 ∧
      (Leg.read s (legPtrAt p i)).lockedMm = 0
  · have hZ : (Leg.read t (legPtrAt p i)).active = 0 ∧ (Leg.read t (legPtrAt p i)).posPnl = 0 := by
      rw [hClear cond]
      exact ⟨rfl, rfl⟩
    exact inactiveZero_of_single_slot hOther (fun _ => hZ.2) (fun ha => absurd hZ.1 ha) hc
  · exact hKeep cond ▸ hc
end Percolator.Verify.AbstractOpenStepDmpHelpers
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepDmpHelpers."
