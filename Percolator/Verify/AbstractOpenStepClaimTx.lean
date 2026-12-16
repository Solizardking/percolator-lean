import Percolator.Verify.AbstractOpenStepClearTx
import Percolator.Verify.AbstractOpenStepCapital
import LeanSVM.Verify.Hygiene

/-!
  `Percolator.Verify.AbstractOpenStepClaimTx` — Step-indexed equity and open-portfolio
  delta for `handleClaimResolved`.
-/

namespace Percolator.Verify.AbstractOpenStepClaimTx
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractOpenOwnerTxRulesB Percolator.Verify.TypedOpenEquityKernels
open Percolator.Verify.TypedOpenSettleHelpers Percolator.Verify.AbstractLiqMode1Helpers2
open Percolator.Verify.AbstractOpenStepFrames Percolator.Verify.AbstractOpenStepCapital
open Percolator.Verify.AbstractOpenStepReadback Percolator.Verify.AbstractOpenStepMatcherLoop
open Percolator.Verify.AbstractOpenStepDmpHelpers Percolator.Verify.AbstractOpenStepClearTx

private theorem leg_set_posPnl_zero_equity {p i : Ptr} {s t : SvmState}
    (vp : SpanValid p PflOff.size) (hi : i.toNat < 8) (h : Leg.set_posPnl (legPtrAt p i) 0 s = .ok () t) :
    portfolioEquityState t p + (Leg.read s (legPtrAt p i)).posPnl.toNat = portfolioEquityState s p ∧
    legEquityState t p i + (Leg.read s (legPtrAt p i)).posPnl.toNat = legEquityState s p i ∧
    (InactiveLegsZeroPnl s p → InactiveLegsZeroPnl t p) := by
  have hSt : t = s.writeU64 (legPtrAt p i + Leg.posPnlOff) 0 := (storeU64_ok_iff ..).mp h
  have hVLegI : SpanValid (legPtrAt p i) Leg.size := (legLayout_ptr p i).symm ▸ Specs.legLayout.elemSpan_valid vp hi
  obtain ⟨hHdr, hOther, hField⟩ := leg_single_slot_frame vp hi (fun f hf => List.mem_singleton.mp hf ▸ (by decide))
    (hSt ▸ leg_writeU64_memStackOr vp hi (by decide))
  have hF {fo : UInt64} {fs : Nat} (hFo : fo.toNat + fs ≤ Leg.size.toNat)
      (hSep : Leg.posPnlOff.toNat + 8 ≤ fo.toNat ∨ fo.toNat + fs ≤ Leg.posPnlOff.toNat) :=
    hField fo fs hFo (fun f hf => List.mem_singleton.mp hf ▸ hSep)
  have hPnl0 : (Leg.read t (legPtrAt p i)).posPnl = 0 :=
    hSt ▸ SvmState.readU64_writeU64_same s (legPtrAt p i + Leg.posPnlOff) 0
  have hLockI : (Leg.read t (legPtrAt p i)).lockedMm = (Leg.read s (legPtrAt p i)).lockedMm :=
    readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.lockedMmOff.toNat + 8 ≤ Leg.size.toNat)).2.1
      (hF (fo := Leg.lockedMmOff) (fs := 8) (by decide) (by decide))
  have hSum := sumPosPnl_of_other_eq hi hOther
  rw [hPnl0] at hSum
  have hZ : (0 : UInt64).toNat = 0 := rfl
  refine ⟨by
      unfold portfolioEquityState
      rw [hHdr]
      omega,
    by
      unfold legEquityState
      rw [hHdr, hLockI, hPnl0]
      omega,
    fun hc => ⟨fun j hj ha =>
      if hji : j = i then hji ▸ hPnl0 else (hOther j hj hji).symm ▸ hc.1 j hj ((hOther j hj hji) ▸ ha),
      fun j hj ha hr => by
      by_cases hji : j = i
      · subst hji
        dsimp only [Leg.read, SvmState.readU8] at ha hr ⊢
        rw [hF (fo := Leg.activeOff) (fs := 1) (by decide) (by decide) _ ⟨Nat.le_refl _, by omega⟩] at ha
        rw [readU64_eq_of_mem_agree (hVLegI.field_noWrap (by decide : Leg.rawBasisOff.toNat + 8 ≤ Leg.size.toNat)).2.1
          (hF (fo := Leg.rawBasisOff) (fs := 8) (by decide) (by decide))] at hr
        rw [hF (fo := Leg.sideOff) (fs := 1) (by decide) (by decide) _ ⟨Nat.le_refl _, by omega⟩]
        exact hc.2 j hj ha hr
      · exact (hOther j hj hji).symm ▸ hc.2 j hj ((hOther j hj hji) ▸ ha) ((hOther j hj hji) ▸ hr)⟩⟩

private theorem creditStep_leg_eq {d m p j : Ptr} {pay pnl : UInt64} {s t : SvmState}
    (pf : PFrame d m p) (hj : j.toNat < 8) (h : ResolvedClaimCreditStep d m p pay pnl s = .ok () t) :
    Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  have dexEq {a b : SvmState} {off : UInt64} (hOff : off.toNat + 8 ≤ Dex.size.toNat)
      (hD : MemStackOr a b (inFieldSpans d [⟨off, 8⟩])) : Leg.read b (legPtrAt p j) = Leg.read a (legPtrAt p j) :=
    (equity_eq_of_memStackOr pf.vp hj hD fun _ hx hIn => not_inSpan_of_spansDisjoint pf.dp hx
      (inFieldSpans_inSpan pf.vd (fun _ hf => List.mem_singleton.mp hf ▸ hOff) hIn)).2.1 j hj
  have hSubL {s1 : SvmState} (h2 : (if pnl > 0 then Market.sub_totalPosPnl m pnl >>= fun _ => pure ()
      else pure ()) s1 = .ok () t) : Leg.read t (legPtrAt p j) = Leg.read s1 (legPtrAt p j) := by
    by_cases hp : pnl > 0
    · simp only [hp, ↓reduceIte] at h2
      obtain ⟨_, _, hSub, hP⟩ := (bind_ok_iff ..).mp h2
      exact (pure_ok_iff ..).mp hP |>.2 ▸ (mkt_eq_equity pf hj (by decide) (subU64_mem pf.vm (by decide) hSub)).2.1 j hj
    · simp only [hp, ↓reduceIte] at h2
      exact (pure_ok_iff ..).mp h2 |>.2 ▸ rfl
  unfold ResolvedClaimCreditStep at h
  by_cases hp : pay > 0
  · simp only [hp, ↓reduceIte] at h
    obtain ⟨_, _, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, h3, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, h4, hTail⟩ := (bind_ok_iff ..).mp h
    exact (hSubL hTail).trans ((dexEq (by decide) (addU64_mem pf.vd (by decide) h4)).trans
      ((add_capital_legs_eq pf.vp h3 j hj).trans
        ((dexEq (by decide) (subU64_mem pf.vd (by decide) h2)).trans
          ((mkt_eq_equity pf hj (by decide) (subU64_mem pf.vm (by decide) h1)).2.1 j hj))))
  · simp only [hp, ↓reduceIte] at h
    exact hSubL h

theorem handleClaimResolved_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState} {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey) (lookup : c.accts pKey = some pre)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleClaimResolved ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      (after = pre ∨
        ∃ (hM3 : 3 ≤ metas.length) (i : Nat) (_ : i < 8),
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          let pay := AbstractTradeAndLiqSpecs.resolvedPayout mkt (legOf pre i)
          mkt.status = STATUS_RESOLVED ∧
          portfolioEquity after + (legOf pre i).posPnl.toNat = portfolioEquity pre + pay ∧
          legEquity after i + (legOf pre i).posPnl.toNat = legEquity pre i + pay ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  obtain ⟨u, cert⟩ := handleClaimResolved_cert w bounds run
  by_cases hTgt : pKey = u.b.key 2
  · obtain ⟨after, hLk, _, hMktPre, hEqPre, hLegsPre, hLegEqPre, hCleanPre,
      hEqPost, hLegEqPost, hCleanPost⟩ := dmp_target_readback u cert lookup hTgt
    have hRun := run
    unfold handleClaimResolved at hRun
    obtain ⟨⟨dex, mkt, pfl, _, prog⟩, parsed, parse, h⟩ := (bind_ok_iff ..).mp hRun
    dsimp only at h
    obtain ⟨_, s1, check, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, md, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, pd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨u', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix cpi bounds parse check md pd
    have pf := u'.pf
    have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
      (k := 2048) (by decide)
    obtain ⟨_, _, hStLd, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨rfl, rfl⟩ := (loadU8_ok_iff ..).mp hStLd
    obtain ⟨hStEqB, h⟩ := SvmPeel.bind_require_ok h
    obtain ⟨_, _, h⟩ := SvmPeel.bind_pureM_ok h
    obtain ⟨slotIdx, sFind, hFind, h⟩ := (bind_ok_iff ..).mp h
    have hSFind : sFind = u.b.sPreCpi cpi := (findLegLoop_spec (h := hFind)).1
    subst sFind
    obtain ⟨hIdxB, h⟩ := SvmPeel.bind_require_ok h
    have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp (of_decide_eq_true hIdxB)
    svm_symexec h
    obtain ⟨pay, beforePay, payout, h⟩ := KernelSpecs.do_if_val_jp_ok h
    have factored : (ResolvedClaimCreditStep (AccountView.dataPtr (u'.b.slotPtr 0))
        (AccountView.dataPtr (u'.b.slotPtr 1)) (AccountView.dataPtr (u'.b.slotPtr 2)) pay
        ((u.b.sPreCpi cpi).readU64 (legPtrAt (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx + Leg.posPnlOff)) >>=
        fun _ => do
        Leg.set_posPnl (legPtrAt (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx) 0
        freeLegIfEmpty (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx
        sweepResolvedDust (AccountView.dataPtr (u'.b.slotPtr 0))
          (AccountView.dataPtr (u'.b.slotPtr 1))) beforePay = .ok () post := by
      by_cases paid : pay > 0
      all_goals by_cases pos : ((u.b.sPreCpi cpi).readU64
        (legPtrAt (AccountView.dataPtr (u'.b.slotPtr 2)) slotIdx + Leg.posPnlOff) > 0)
      all_goals simpa only [ResolvedClaimCreditStep, paid, pos, ↓reduceIte, bind_assoc, pure_bind] using h
    obtain ⟨_, beforeZero, credit, h⟩ := (bind_ok_iff ..).mp factored
    obtain ⟨_, _, zero, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, _, free, sweep⟩ := (bind_ok_iff ..).mp h
    have hPreMem : MemStackOr u.b.sPre (u.b.sPreCpi cpi) (fun _ => False) :=
      fun x _ => congrFun (serializeTxWithCpi_mem c metas signers ix w.progId cpi) x
    have hPayInfo : MemStackOr (u.b.sPreCpi cpi) beforePay (fun _ => False) ∧
        pay.toNat = AbstractTradeAndLiqSpecs.resolvedPayout
          (Market.read (u.b.sPreCpi cpi) (u'.b.dataPtr 1))
          (Leg.read (u.b.sPreCpi cpi) (legPtrAt (u'.b.dataPtr 2) slotIdx)) := by
      split at payout
      · rename_i hZ
        obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp payout
        refine ⟨MemStackOr.refl _ _, ?_⟩
        rcases (Bool.or_eq_true ..).mp hZ with hDen | hPnl
        · simp [AbstractTradeAndLiqSpecs.resolvedPayout, show (Market.read (u.b.sPreCpi cpi)
            (u'.b.dataPtr 1)).resolvedDen = 0 from beq_iff_eq.mp hDen]
        · simp [AbstractTradeAndLiqSpecs.resolvedPayout, show (Leg.read (u.b.sPreCpi cpi)
            (legPtrAt (u'.b.dataPtr 2) slotIdx)).posPnl = 0 from beq_iff_eq.mp hPnl]
      · have hM := mulDiv64_step (room.mono (by omega)) payout
        exact ⟨hM.2.2.2.1, hM.2.1⟩
    have hEBef := equity_eq_of_memStackOr pf.vp hi (hPreMem.trans_same hPayInfo.1) (fun _ _ b => b)
    have hECr := resolvedClaimCredit_equity pf credit
    have hEZ := leg_set_posPnl_zero_equity pf.vp hi zero
    have hEFr := freeLegIfEmpty_equity pf hi free
    have hESw := equity_eq_of_memStackOr pf.vp hi (sweepResolvedDust_frame pf sweep) (fun x hx hIn => hIn.elim
      (fun hD => not_inSpan_of_spansDisjoint pf.dp hx (inFieldSpans_inSpan pf.vd (by decide) hD))
      (fun hM => not_inSpan_of_spansDisjoint pf.mp hx (inFieldSpans_inSpan pf.vm (by decide) hM)))
    have hMPreCpi := Market.read_eq_of_memStackOr pf.vm hPreMem (fun _ _ b => b)
    have hPPreCpi := equity_eq_of_memStackOr pf.vp hi hPreMem (fun _ _ b => b)
    have hU1 : u'.b.dataPtr 1 = u.b.dataPtr 1 := rfl
    have hU2 : u'.b.dataPtr 2 = u.b.dataPtr 2 := rfl
    have hIdxOf : UInt64.ofNat slotIdx.toNat = slotIdx := UInt64.ofNat_toNat
    have hPayEq : pay.toNat = AbstractTradeAndLiqSpecs.resolvedPayout (mktOf (u.b.acct 1)) (legOf pre slotIdx.toNat) := by
      rw [hPayInfo.2, hMPreCpi, hU1, ← hMktPre, hLegsPre slotIdx.toNat hi, hIdxOf, ← hU2, hPPreCpi.2.1 slotIdx hi]
    have hPnlBef : (Leg.read beforeZero (legPtrAt (u'.b.dataPtr 2) slotIdx)).posPnl =
        (legOf pre slotIdx.toNat).posPnl := by
      rw [creditStep_leg_eq pf hi credit, hEBef.2.1 slotIdx hi, hU2, ← hIdxOf, ← hLegsPre slotIdx.toNat hi, hIdxOf]
    have hStatus : (mktOf (u.b.acct 1)).status = STATUS_RESOLVED :=
      (hMktPre.trans (congrArg (Market.read u.b.sPre) hU1.symm) |>.trans hMPreCpi.symm) ▸ beq_iff_eq.mp hStEqB
    have hMkt1Eq : c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) u.b.hLen⟩).key = u.b.acct 1 := rfl
    refine ⟨after, hLk, Or.inr ⟨u.b.hLen, slotIdx.toNat, hi, hTgt, hStatus, ?_, ?_, fun hc => ?_⟩⟩
    · rw [hEqPost, ← hU2, hESw.2.2.1, hEFr.1, hMkt1Eq, ← hPayEq, hEqPre, ← hU2, ← hEBef.2.2.1, ← hECr.1, ← hPnlBef]
      exact hEZ.1
    · rw [hLegEqPost slotIdx.toNat hi, hIdxOf, ← hU2, hESw.2.2.2, hEFr.2.1, hMkt1Eq, ← hPayEq,
        hLegEqPre slotIdx.toNat hi, hIdxOf, ← hU2, ← hEBef.2.2.2, ← hECr.2.1 slotIdx hi, ← hPnlBef]
      exact hEZ.2.1
    · exact hCleanPost.mpr (hU2 ▸ ((freeLegIfEmpty_preserves_clean pf hi free
        (hEZ.2.2 (hECr.2.2 ((hCleanPre.mp hc).of_legs_eq (hU2 ▸ hEBef.2.1))))).of_legs_eq hESw.2.1))
  · exact ⟨pre, dmp_non_target_stutter u cert hOpen lookup hTgt, Or.inl rfl⟩

end Percolator.Verify.AbstractOpenStepClaimTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepClaimTx."
