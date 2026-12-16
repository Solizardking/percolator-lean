import Percolator.Verify.AbstractReduceOnlyQuoteSteps

/-! Compiled `oracleAmmQuoteBody` reducing-quote existence and Core divergence guard proof. -/

namespace Percolator.Verify.AbstractReduceOnlyGuard

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs LeanSVM.Verify.ExecAuto
open Percolator Percolator.OracleAmmMatcher Percolator.OracleAdapter Percolator.Verify.AbstractCompanionSuite
open Percolator.Verify.AbstractReduceOnlySeq Percolator.Verify.AbstractReduceOnlyEwma
open Percolator.Verify.AbstractReduceOnlyWriteback Percolator.Verify.AbstractReduceOnlyQuoteSteps

structure QuoteHyps (d sPtr fData : Ptr) (feedAcc : AccountView) (reqSeq mid maxQty markP maxMove mSlot : UInt64)
    (nAllowed : UInt64) (mode takerIsLong isRamping : UInt8) (s st : SvmState) (k feedP feedC : UInt64) : Prop where
  hk : k < MAX_LEGS
  hd : SpanValid d AmmOff.size
  hlv : SpanValid (fData + PflOff.headerSize + k * PflOff.legStride) PflOff.legStride
  hs : sPtr = d + AmmOff.slotsBase + mSlot * AmmOff.slotStride
  hm : mSlot < MAX_LEGS
  acc : FeedWith s sPtr feedAcc feedP feedC st
  slot : findPflLegSlotLoop fData mid 0 s = .ok k s
  hRed : AmmReducing s fData k mode takerIsLong
  hls : s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.lastRefreshSlot) = s.slot
  hbk : (s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.bankruptMark) == 0) = true
  hpo : (isRamping &&& 4 == 0 ||
    s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.postOracle) == 1) = true
  cap : (s.readU64 (fData + PflOff.capital)).toNat + (s.readU64 (fData + PflOff.totalLockedMm)).toNat < 2 ^ 64
  mhb : markP.toNat + floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat < 2 ^ 64
  mmb : floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat < 2 ^ 64
  cpb : confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) < 2 ^ 64
  hvol : VolBound s d sPtr fData k feedP
  hinv : 0 < (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
  hq : 0 < maxQty.toNat
  hmf : 0 < (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat
  hmode : (mode == 1 || mode == 4) = true
  hramp : (mode == 1 || isRamping &&& 2 == 0) = true
  hrew : (ammAuthFlowMag (s.readU8 (sPtr + AmmSlotOff.lastAmmSide))
    (s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side))
    (s.readU64 (sPtr + AmmSlotOff.lastAmmInv)) (s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
    LegOff.rawBasis))).toNat * feedP.toNat / POS_SCALE.toNat < 2 ^ 64
  hadd : ∀ pad : UInt64, pad.toNat = confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) →
    isBuyingB mode takerIsLong = true → (if markP > feedP then markP else feedP).toNat + pad.toNat < 2 ^ 64
  hpx : ∀ pad md rs : UInt64, pad.toNat = confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)) →
    md.toNat = floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat → rs.toNat = floorMulDiv
      (if s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis) <
        s.readU64 (sPtr + AmmSlotOff.maxInvQty) then s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride +
        LegOff.rawBasis) else s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat
      (s.readU64 (d + AmmOff.maxSkewBps)).toNat (s.readU64 (sPtr + AmmSlotOff.maxInvQty)).toNat →
    PriceOk (isBuyingB mode takerIsLong) mode (redRef (isBuyingB mode takerIsLong) markP feedP pad)
      (redSkew isRamping rs (s.readU64 (d + AmmOff.maxSkewBps))) (s.readU64 (d + AmmOff.reduceSpreadBps))
      (if markP > md then markP - md else 1) (markP + md)
  room : 400 ≤ s.stackSp.toNat
  hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat
  align : s.stackSp.toNat % 8 = 0
def quotedReducingExecPrice (d sPtr fData : Ptr) (markP maxMove : UInt64)
    (mode takerIsLong isRamping : UInt8) (s : SvmState) (k feedP feedC : UInt64) : UInt64 :=
  let buying := isBuyingB mode takerIsLong
  let ammInv := s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
  let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
  let maxSkew := s.readU64 (d + AmmOff.maxSkewBps)
  let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
  let md := UInt64.ofNat (floorMulDiv markP.toNat maxMove.toNat BPS_DEN.toNat)
  let rs := UInt64.ofNat (floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat maxSkew.toNat maxInv.toNat)
  reducingBandValue mode buying (reducingRawValue buying (redRef buying markP feedP pad)
    (redSkew isRamping rs maxSkew) (s.readU64 (d + AmmOff.reduceSpreadBps)))
    (if markP > md then markP - md else 1) (markP + md)
theorem rs_lt_u64 (ammInv maxInv maxSkew : UInt64) :
    floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat maxSkew.toNat maxInv.toNat < 2 ^ 64 := by
  refine Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ ?_) maxSkew.toNat_lt
  split
  · exact Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp ‹_›)
  · exact Nat.le_refl _
private theorem u64_eq_ofNat {a : UInt64} {n : Nat} (ha : a.toNat = n) (hb : n < 2 ^ 64) : a = UInt64.ofNat n :=
  UInt64.toNat_inj.mp (ha.trans (Nat.mod_eq_of_lt hb).symm)
theorem oracleAmmQuoteBody_reducing_price_exists {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP maxMove mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64} (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP
      maxMove mSlot nAllowed mode takerIsLong isRamping s st k feedP feedC) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP maxMove mSlot nAllowed mode takerIsLong
      isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧ t.readU64 (d + AmmOff.quotesBase) =
        quotedReducingExecPrice d sPtr fData markP maxMove mode takerIsLong isRamping s k feedP feedC ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k) ∧
      t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ t.readU32 (d + AmmOff.status) = 0 ∧
      t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨hk, hd, hlv, hs, hm, ⟨b, cs, ct, mc, hclock, hparse, hmul, hconf⟩, slot, hRed, hls, hbk, hpo,
    cap, mhb, mmb, cpb, hvol, hinv, hq, hmf, hmode, hramp, hrew, hadd, hpx, room, hi, align⟩ := H
  obtain ⟨hcs, hb1, hb2, clockC⟩ := clock_cert (by omega) hi align hclock
  obtain ⟨hmq, hq1, hq2, mulC⟩ := mul_cert (by omega) (by omega) hmul
  unfold oracleAmmQuoteBody
  iterate 23 svm_fwd_step using [fwd_of_eq slot, clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  refine good_have _ _ _ _ fun jp hjp => ?_
  subst hjp
  have cst : MemStackOr s st (fun _ => False) := by svm_wire_commit
  have rst : StackRoom st 352 :=
    StackStep.room_after (StackStep.room_after (k := 40) ⟨room, hi⟩ ⟨hb1, hb2⟩) ⟨hq1, hq2⟩
  refine confPad_cont_ok feedC _ _ _ _ ?_ (rst.mono (by decide)) fun pad t1 fr1 hpad => ?_
  · rw [rd64 cst hd (by decide)]
    exact cpb
  rw [rd64 cst hd (by decide)] at hpad
  have hc : (decide (k < MAX_LEGS) &&
      s.readU8 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.side) != SIDE_FLAT) = true := by
    have h := hRed
    simp only [AmmReducing, hk, ↓reduceIte] at h
    simp only [hk, decide_true, Bool.true_and, bne_iff_ne, ne_eq]
    exact fun e => by simp [e, SIDE_FLAT, SIDE_LONG, SIDE_SHORT] at h
  refine seq_mul (by decide) mmb ((fr1.1.room_after rst).mono (by decide)) fun md w fr hmd => ?_
  have rw0 : StackRoom w 336 := fr.1.room_after (fr1.1.room_after rst)
  have cum : MemStackOr s w (fun _ => False) := (cst.trans_same fr1.2).trans_same fr.2
  refine seq_add (by omega) (seq_ld rfl (seq_ld rfl (good_have _ _ _ _ fun jp hjp => ?_)))
  subst hjp
  rw [ite_eq_left hc]
  refine seq_ld rfl (seq_ld rfl (seq_req ?_ (seq_ld rfl (seq_req ?_ ?_))))
  · rw [rd8 cum hlv (by decide), rd64 cum hlv (by decide), Bool.and_eq_true]
    exact ⟨hbk, by simp only [hls, hcs, beq_self_eq_true]⟩
  · rw [rd8 cum hlv (by decide)]
    exact hpo
  show ∃ u, _ = _ ∧ _
  iterate 5 svm_fwd_step using [fwd_of_eq slot, clockC, fwd_of_eq hparse, mulC, fwd_mul, fwd_mulCeil]
  obtain ⟨hS, hSin⟩ := ammSlot_in_context d mSlot hd hm
  rw [← hs] at hS hSin
  refine ewma_vol_cont_ok _ _ _ _ _ _ _ _ _ _ (rw0.mono (by decide)) ?_ ?_ fun vol w2 fr2 _ => ?_
  · rw [rd32 cum hS (by decide)]
    exact UInt32.toNat_lt _
  · simp (disch := decide) only [rd64 cum hS, rd8 cum hS, rd16 cum hd, hcs]
    exact hvol
  show ∃ u, _ = _ ∧ _
  refine ewma_flow_cont_ok _ _ _ _ _ _ _ _ _ ((fr2.1.room_after rw0).mono (by decide)) ?_ ?_ fun flow w3 fr3 => ?_
  · split
    · decide
    · exact (UInt32.toNat_toUInt64 _).symm ▸ UInt32.toNat_lt _
  · intro _ _
    rw [rd64 cst hS (by decide)]
    exact hinv
  show ∃ u, _ = _ ∧ _
  have rw3 : StackRoom w3 304 := fr3.1.room_after (fr2.1.room_after rw0)
  have hfacts := amm_reducing_facts s fData k mode takerIsLong hk hRed
  refine seq_if hfacts.1 (reducing_price_and_fill_cont_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd (rw3.mono (by decide))
    hmode hramp ?_ ?_ (hadd pad hpad) ?_ ?_)
  · rw [rd64 cst hS (by decide)]
    exact (fill_of_reducing _ hfacts.1 maxQty _ _ hq hmf hfacts.2).1
  · rw [rd64 cst hS (by decide)]
    exact hinv
  · intro rs hrs
    simp (disch := decide) only [rd64 cst hS, rd64 cst hd, rd64 ((cum.trans_same fr2.2).trans_same fr3.2) hd] at hrs ⊢
    exact hpx pad md rs hpad hmd hrs
  · intro rs px t fr4 hrs hpx'
    have hCum := (cum.trans_same fr2.2).trans_same fr3.2
    simp (disch := decide) only [rd64 cst hS, rd64 cst hd, rd64 hCum hd] at hrs hpx'
    have hP := hpx pad md rs hpad hmd hrs
    refine seq_u (updateAmmRewardCounters_exists d _ feedP _ cs t hd ((fr4.1.room_after rw3).mono (by decide))
      (by
        simp (disch := decide) only [rd64 cum hS, rd8 cum hS]
        exact hrew)) fun t1 ⟨m1, _⟩ => ?_
    refine seq_req (by
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
      exact hpx' ▸ ⟨hP.2.2.2.1, hP.2.2.2.2⟩) (seq_u (persistAmmInvLegacy_exists d sPtr _ _ _ _ t1 hd hS hSin)
      fun t2 ⟨m2, _⟩ => persist_writeback_cont_ok sPtr _ _ _ _ _ _ _ _ _ _ t2 (inSpan d AmmOff.size) (fun _ => _) _
      hS hSin fun t3 m3 => ?_)
    obtain ⟨u, run, m, rp, rq, rmg, rst2, rsq⟩ :=
      response_writes_rb_full d px _ reqSeq t3 (inSpan d AmmOff.size) hd fun _ h => h
    refine ⟨u, run, (((((cum.trans_same fr2.2).trans_same fr3.2).trans_same fr4.2).weaken
      fun _ h => h.elim).trans_same m1).trans_same (m2.trans_same (m3.trans_same m)), ?_, ?_, rmg, rst2, rsq⟩
    · unfold quotedReducingExecPrice
      dsimp only
      rw [rp, hpx', ← u64_eq_ofNat hpad cpb, ← u64_eq_ofNat hmd mmb, ← u64_eq_ofNat hrs (rs_lt_u64 _ _ _)]
      rfl
    · rw [rq, rd64 cst hS (by decide)]
      simp only [ammInvOf, hk, ↓reduceIte]
      rw [← isBuyingB]
      exact (fill_of_reducing _ hfacts.1 maxQty _ _ hq hmf hfacts.2).2
def absDiffNat (a b : Nat) : Nat := if a > b then a - b else b - a
private theorem absDiffNat_le {a b d : Nat} (h1 : a ≤ b + d) (h2 : b ≤ a + d) : absDiffNat a b ≤ d := by
  unfold absDiffNat
  split
  all_goals omega
def coreMaxSlipNat (markP imBps mmBps : Nat) : Nat := floorMulDiv markP (imBps - mmBps) BPS_DEN.toNat
theorem reducingBandValue_mode4_within_divergence (buying : Bool) (refP skewBps redSp markP md : UInt64)
    (hLt : md.toNat < markP.toNat) (hAdd : markP.toNat + md.toNat < 2 ^ 64)
    (hOk : PriceOk buying 4 refP skewBps redSp (if markP > md then markP - md else 1) (markP + md)) :
    let px := reducingBandValue 4 buying (reducingRawValue buying refP skewBps redSp)
      (if markP > md then markP - md else 1) (markP + md)
    0 < px.toNat ∧ absDiffNat px.toNat markP.toNat ≤ md.toNat := by
  have hLoNat : (markP - md).toNat = markP.toNat - md.toNat := MathAuto.toNat_sub_eq (Nat.le_of_lt hLt)
  have hHiNat : (markP + md).toNat = markP.toNat + md.toNat := MathAuto.toNat_add_eq hAdd
  have hGuard := hOk.2.2.1 (by decide)
  have hPos := hOk.2.2.2.1
  dsimp only
  simp only [UInt64.lt_iff_toNat_lt.mpr hLt, ↓reduceIte, reducingBandValue, show ((4 : UInt8) == 1) = false by decide,
    Bool.false_eq_true] at hGuard hPos ⊢
  cases buying
  · simp only [Bool.false_eq_true, ↓reduceIte] at hGuard hPos ⊢
    have hGe := hLoNat ▸ UInt64.le_iff_toNat_le.mp hGuard
    by_cases hCap : reducingRawValue false refP skewBps redSp > markP + md
    · exact ⟨by simpa only [hCap, ↓reduceIte] using hPos,
        by simpa only [hCap, ↓reduceIte, hHiNat] using absDiffNat_le (by omega) (by omega)⟩
    · have hLe := hHiNat ▸ UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hCap)
      simpa only [hCap, ↓reduceIte] using And.intro hPos (absDiffNat_le (by omega) (by omega))
  · simp only [↓reduceIte] at hGuard hPos ⊢
    have hLe := hHiNat ▸ UInt64.le_iff_toNat_le.mp hGuard
    by_cases hCap : reducingRawValue true refP skewBps redSp < markP - md
    · exact ⟨by simpa only [hCap, ↓reduceIte] using hPos,
        by simpa only [hCap, ↓reduceIte, hLoNat] using absDiffNat_le (by omega) (by omega)⟩
    · have hGe := hLoNat ▸ UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hCap)
      simpa only [hCap, ↓reduceIte] using And.intro hPos (absDiffNat_le (by omega) (by omega))
theorem oracleAmmQuoteBody_reducing_within_core_guard {d sPtr fData : Ptr} {feedAcc : AccountView}
    {reqSeq mid maxQty markP imBps mmBps mSlot nAllowed : UInt64} {mode takerIsLong isRamping : UInt8}
    {s st : SvmState} {k feedP feedC : UInt64} (hImMm : mmBps ≤ imBps)
    (H : QuoteHyps d sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed mode takerIsLong
      isRamping s st k feedP feedC) (hMdLt : coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat < markP.toNat)
    (hMode1 : mode = 1 →
      let buying := isBuyingB mode takerIsLong
      let pad := UInt64.ofNat (confPadNat feedC (s.readU64 (d + AmmOff.confMultBps)))
      let ammInv := s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis)
      let maxInv := s.readU64 (sPtr + AmmSlotOff.maxInvQty)
      let maxSkew := s.readU64 (d + AmmOff.maxSkewBps)
      let rs := UInt64.ofNat (floorMulDiv (if ammInv < maxInv then ammInv else maxInv).toNat maxSkew.toNat maxInv.toNat)
      absDiffNat (reducingRawValue buying (redRef buying markP feedP pad) (redSkew isRamping rs maxSkew)
        (s.readU64 (d + AmmOff.reduceSpreadBps))).toNat markP.toNat ≤
          coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat) :
    ∃ t, oracleAmmQuoteBody d sPtr fData feedAcc reqSeq mid maxQty markP (imBps - mmBps) mSlot nAllowed
      mode takerIsLong isRamping s = .ok () t ∧ MemStackOr s t (inSpan d AmmOff.size) ∧
      (t.readU64 (d + (AmmOff.quotesBase + 8))).toNat =
        execQty maxQty.toNat (s.readU64 (sPtr + AmmSlotOff.maxFillQty)).toNat (ammInvOf s fData k) ∧
      0 < (t.readU64 (d + AmmOff.quotesBase)).toNat ∧ (t.readU64 (d + AmmOff.quotesBase)).toNat ≤ MAX_PRICE.toNat ∧
      absDiffNat (t.readU64 (d + AmmOff.quotesBase)).toNat markP.toNat ≤
        coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat ∧
      t.readU32 (d + AmmOff.magic) = MAGIC_MRET ∧ t.readU32 (d + AmmOff.status) = 0 ∧
      t.readU64 (d + AmmOff.seq) = reqSeq := by
  obtain ⟨t, run, mem, pxEq, fillEq, hMag, hSt, hSeq⟩ := oracleAmmQuoteBody_reducing_price_exists H
  have hSlipEq : floorMulDiv markP.toNat (imBps - mmBps).toNat BPS_DEN.toNat =
      coreMaxSlipNat markP.toNat imBps.toNat mmBps.toNat := by rw [coreMaxSlipNat, UInt64.toNat_sub_of_le _ _ hImMm]
  have hMdNat := UInt64.toNat_ofNat_of_lt H.mmb
  have hPok := H.hpx _ _ _ (UInt64.toNat_ofNat_of_lt H.cpb) hMdNat (UInt64.toNat_ofNat_of_lt (rs_lt_u64
    (s.readU64 (fData + PflOff.headerSize + k * PflOff.legStride + LegOff.rawBasis))
    (s.readU64 (sPtr + AmmSlotOff.maxInvQty)) (s.readU64 (d + AmmOff.maxSkewBps))))
  refine ⟨t, run, mem, fillEq, pxEq ▸ hPok.2.2.2.1, pxEq ▸ hPok.2.2.2.2, ?_, hMag, hSt, hSeq⟩
  rw [pxEq, quotedReducingExecPrice]
  rcases Bool.or_eq_true _ _ |>.mp H.hmode with hm1 | hm4
  · obtain rfl : mode = 1 := beq_iff_eq.mp hm1
    simpa only [reducingBandValue, beq_self_eq_true, ↓reduceIte] using hMode1 rfl
  · obtain rfl : mode = 4 := beq_iff_eq.mp hm4
    have hBound := (reducingBandValue_mode4_within_divergence (isBuyingB 4 takerIsLong) _ _ _ markP _
      (hMdNat.symm ▸ hSlipEq.symm ▸ hMdLt) (hMdNat.symm ▸ H.mhb) hPok).2
    rwa [hMdNat.trans hSlipEq] at hBound

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyGuard."

end Percolator.Verify.AbstractReduceOnlyGuard
