import Percolator.Verify.TypedMarketBookT2Prefix
import Percolator.Verify.TypedMarketBookT1Helpers

/-!
# Op 12 (`liquidate`) Preserves `MarketBookInv` (Issue #146)

Combines `liq_prefix_state_book`, `settleAndRefreshLeg_book`, `book_fee_credit`,
`mode0Phase_book` + `book_commit_mode0`, and `mode1Rest_book` + `book_commit_mode1` into
`liquidate_preserves_marketBookInv`.
-/

namespace Percolator.Verify.TypedMarketBookT2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases TypedKernelInvPfl
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1 TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport TypedMarketSumsT1 TypedMarketSumsT2
open TypedChainSums.Transport TypedPoolBucketT2Fee TypedPoolBucketT2
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookKernels1 TypedMarketBookKernels2
open TypedMarketBookKernels3 TypedMarketBookT1Aux TypedMarketBookT2Fee TypedMarketBookTwoPfl
open TypedMarketBookT2Aux TypedMarketBookT2Mode1 TypedMarketBookT2Commit0 TypedMarketBookT2Commit1
open TypedMarketBookT2Prefix TypedMarketBookT1Helpers

private theorem sPreCpi_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (b8 : TxSlotBundle c metas signers ix pid 8) :
    b.sPreCpi hCpi = b8.sPreCpi hCpi := by
  simp only [TxSlotBundle.sPreCpi]

private theorem slotPtr_7_ge_6 {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} (b : TxSlotBundle c metas signers ix pid 7)
    (b8 : TxSlotBundle c metas signers ix pid 8) :
    (b.slotPtr 6).toNat ≤ (b8.slotPtr 7).toNat := by
  have h6 : b.slotPtr 6 = b8.slotPtr 6 := by simp only [TxSlotBundle.slotPtr, TxSlotBundle.specs]
  rw [h6]
  have hLen := b8.hLen
  exact TypedLiqEnv4.slotPtr_mono b8 (by decide : 6 ≤ 7) (by omega)

private theorem readPubkey_mem_eq {s1 s2 : SvmState} (hm : s1.mem = s2.mem) (p : Ptr) :
    readPubkey s1 p = readPubkey s2 p := by
  simp [readPubkey, SvmState.readU64, SvmState.readU32, hm]

private theorem key_sPreCpi {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler} {k : Nat}
    (b : TxSlotBundle c metas signers ix pid k) {i : Fin k} (hndi : b.nonDup i = true) :
    readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr i.val)) = b.key i :=
  (readPubkey_mem_eq (b.sPreCpi_mem hCpi) _).trans (b.lift_read_keyPtr (i := i) hndi)

private theorem key7_sPreCpi {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas signers ix pid 7) (b8 : TxSlotBundle c metas signers ix pid 8)
    (hnd7 : b8.nonDup 7 = true) :
    readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b8.slotPtr 7)) = b8.key 7 := by
  rw [sPreCpi_eq b b8]
  exact key_sPreCpi b8 (i := 7) hnd7

/-- Op 12 (`liquidate`) preserves `MarketBookInv` and `nextMarketId` in both modes 0 and 1. -/
theorem liquidate_preserves_marketBookInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (hB : MarketBookInv w.progId w.dexKey c) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed, hNotRes0, hMidIn, hMktIn, hSideIn, hRawIn⟩ :=
    liq_prefix_state_book room0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, hSideNe, hRawPos, _, input, loc, settle, refresh, steps, _,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  have hLegMidIn : (Leg.read sIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).marketId = mid :=
    (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.2) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have sb := settleAndRefreshLeg_book pf hi roomIn settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have legFrame := legs i hi
  have act : (Leg.read feeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0 := by
    rw [legFrame]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨fbFee, ds, FA⟩ := book_fee_credit P pf hnd inv policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  change FeeBookStep (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
    (AccountView.dataPtr (b.slotPtr 2)) i feeIn feeOut at fbFee
  have hKey1S0 : readPubkey (b.sPreCpi hCpi) (AccountView.keyPtr (b.slotPtr 1)) = b.key 1 :=
    key_sPreCpi b (i := 1) (hnd 1)
  have hSubK1 := FrameAuto.slot_subspan (b := b) (i := 1) (hnd 1) (off := ABI.accKeyOffset) (w := 32)
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])
  have hVK1 := FrameAuto.slot_spanValid hSubK1 (hnd 1)
  have hKey1In : readPubkey sIn (AccountView.keyPtr (b.slotPtr 1)) = b.key 1 :=
    (readPubkey_eq_of_memEqRange (Nat.le_of_lt hVK1.2) fun x hx =>
      input.1 x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hVK1.1 hx.1), id⟩)).trans hKey1S0
  have hMktIn' : (Leg.read sIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).market = b.key 1 :=
    hMktIn.trans hKey1In
  have hD0In := Dex.read_eq_of_memStackOr pf.vd input.1 (fun _ _ => id)
  have hM0In := Market.read_eq_of_memStackOr pf.vm input.1 (fun _ _ => id)
  have hL0In (k : UInt64) (hk : k.toNat < 8) := Leg.read_eq_of_memStackOr (pf.leg hk).vl input.1 (fun _ _ => id)
  have hCloseB := liqRawClose_bounds (shortfall := shortfall)
    (cap := (PortfolioHeader.read sSettle (AccountView.dataPtr (b.slotPtr 2))).capital)
    (lock := (Leg.read sSettle (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).lockedMm)
    (reqQty := reqQty) hRawPos
  have hSideOpen (hDexEq : b.key 0 = w.dexKey) : side = SIDE_LONG ∨ side = SIDE_SHORT := by
    have hLinkP : (pflOf P.oP).dex = w.dexKey := ((congrArg PortfolioHeader.dex P.rdP).trans P.pflDex).trans hDexEq
    have hPPre : PortfolioAt w.progId w.dexKey c (b.key 2) P.oP := ⟨P.hP, ⟨P.ownP, P.szP, P.magP⟩, hLinkP⟩
    have hWf0 := (hB.2.2.choose_spec.2.2.2.1 (b.key 2) P.oP hPPre).1 i.toNat hi
    have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup P.hP
    have hFitP : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
      rw [oldP, P.szP]
      exact Nat.le_refl _
    obtain ⟨_, hPreLegs0, _⟩ := portfolioLayout.readBytes_pre b (i := 2) (hnd 2) hFitP
    have hPreLegs : ∀ j < 8, legOf P.oP j =
        Leg.read (b.sPreCpi hCpi) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) (UInt64.ofNat j)) := by
      have h0 := readPre_legs (a := b.acct 2) pf hPreLegs0 (b.sPreCpi_mem hCpi)
      rw [oldP] at h0
      exact h0
    have hLeg0 : legOf P.oP i.toNat = Leg.read sIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i) := by
      have h1 := hPreLegs i.toNat hi
      rw [UInt64.ofNat_toNat] at h1
      exact h1.trans (hL0In i hi).symm
    rw [hLeg0] at hWf0
    rcases hWf0 active with ⟨hO, _⟩ | ⟨hFl, _⟩
    · exact hSideIn ▸ hO
    · exact absurd (hSideIn.symm.trans hFl) hSideNe
  have hFeeD := Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ => id)
  have hFeeM := Market.read_eq_of_memStackOr pf.vm mem (fun _ _ => id)
  have hNotResFee : (Market.read feeOut (AccountView.dataPtr (b.slotPtr 1))).status ≠ STATUS_RESOLVED := by
    rw [fbFee.mkt, hFeeM]
    exact sb.notRes (hM0In.symm ▸ hNotRes0)
  have hActFee : (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0 := by
    rw [fbFee.legAct, legs i hi, sb.legAct]
    exact active
  have hMktFee : (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).market = b.key 1 := by
    rw [fbFee.legMkt, legs i hi, sb.legMkt, hMktIn']
  have hMidFee : (Market.read feeOut (AccountView.dataPtr (b.slotPtr 1))).marketId = mid := by
    rw [fbFee.mkt, hFeeM, sb.mid, hMidIn]
  have hLegMidFee : (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).marketId = mid := by
    rw [fbFee.legMid, legs i hi, sb.legMid, hLegMidIn]
  have hSideFee : (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).side = side := by
    rw [fbFee.legSide, legs i hi, sb.legSide, hSideIn]
  have hRawFee : (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).rawBasis = rawB := by
    rw [fbFee.legRaw, legs i hi, sb.legRaw, hRawIn]
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr (j : Fin 7) (hj : j.val < 3) : AccMemUnchanged b.sPre feeOut (b.slotPtr j.val) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j))
        (fun hit => by
          rcases FS.hdsS j.val hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) (feeHdr 0 (by decide))).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, hRdQFee, hLegsQFee⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victimF {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victimF fun h =>
        h.elim (victimF ∘ .inl) fun h => h.elim (victimF ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    have hSlot7Ge : (b.slotPtr 6).toNat ≤ (b8.slotPtr 7).toNat := slotPtr_7_ge_6 b b8
    have hAgree7 (x : Ptr) (hx : (b8.slotPtr 7).toNat ≤ x.toNat) :
        feeOut.mem x = (b.sPreCpi hCpi).mem x := FS.agree6 hnd x (Nat.le_trans hSlot7Ge hx)
    have oldQ' : b8.acct 7 = oQ := acctOrEmpty_eq_of_lookup oldQ
    have hQPre (k : UInt64) (hk : k.toNat < 8) :
        Leg.read feeOut (legPtrAt (b8.dataPtr 7) k) = Leg.read (b.sPreCpi hCpi) (legPtrAt (b8.dataPtr 7) k) := by
      have fQ := ts.frame.pf.leg hk
      exact Leg.read_eq_of_mem_agree fQ.vl fun x hx =>
        (hAgree7 x (Nat.le_trans (FrameAuto.slot_data_span (b := b8) (i := 7) (w := PflOff.size) ts.canonical (by
          rw [oldQ', zQ]
          exact Nat.le_add_right _ _)).1
          (Specs.legLayout.elemSpan_sub_totalSpan ts.frame.pf.vp hk
            ((legLayout_ptr (b8.dataPtr 7) k).symm ▸ hx)).1)).symm
    have hQIn (k : UInt64) (hk : k.toNat < 8) :
        Leg.read sIn (legPtrAt (b8.dataPtr 7) k) = Leg.read (b.sPreCpi hCpi) (legPtrAt (b8.dataPtr 7) k) :=
      Leg.read_eq_of_memStackOr (ts.frame.pf.leg hk).vl input.1 (fun _ _ => id)
    have hQHdrEq : PortfolioHeader.read feeOut (b8.dataPtr 7) =
        PortfolioHeader.read (b.sPreCpi hCpi) (b8.dataPtr 7) :=
      PortfolioHeader.read_eq_of_mem_agree (ts.frame.pf.leg (by decide : (0 : UInt64).toNat < 8)).vp fun x hx =>
        (hAgree7 x (Nat.le_trans (FrameAuto.slot_data_span (b := b8) (i := 7) (w := PflOff.size) ts.canonical (by
          rw [oldQ', zQ]
          exact Nat.le_add_right _ _)).1 hx.1)).symm
    have hKey1Fee : readPubkey feeOut (AccountView.keyPtr (b.slotPtr 1)) = b.key 1 :=
      (b.slot_hdr_info_of_unchanged (hnd 1) (feeHdr 1 (by decide))).1
    have hKey2Fee : readPubkey feeOut (AccountView.keyPtr (b.slotPtr 2)) = b.key 2 :=
      (b.slot_hdr_info_of_unchanged (hnd 2) (feeHdr 2 (by decide))).1
    have hKey7Fee : readPubkey feeOut (AccountView.keyPtr (b8.slotPtr 7)) = b8.key 7 := by
      have hS := FrameAuto.slot_subspan (b := b8) (i := 7) ts.canonical (off := ABI.accKeyOffset) (w := 32)
        (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])
      have hV := FrameAuto.slot_spanValid hS ts.canonical
      exact (readPubkey_eq_of_memEqRange (Nat.le_of_lt hV.2) fun x hx =>
        hAgree7 x (Nat.le_trans hS.1 hx.1)).trans (key7_sPreCpi b b8 ts.canonical)
    have hNeP : b.key 2 ≠ b8.key 7 := by
      have hNe := ((requireKeyNe_ok_iff ..).mp guards.2.2.2.2.1).1
      rwa [hKey2Fee, hKey7Fee] at hNe
    have hId0 := FS.id.trans out.1
    have hIdentQ : DMId (b.sPreCpi hCpi) sPost (b.dataPtr 0) (b.dataPtr 1) (b8.dataPtr 7) :=
      ⟨hId0.1, hId0.2.1, hId0.2.2.1,
        out.2.1.2.2.2.1.trans (congrArg PortfolioHeader.magic hQHdrEq),
        out.2.1.2.2.2.2.trans (congrArg PortfolioHeader.dex hQHdrEq)⟩
    exact book_commit_mode1 P pf hnd ts.canonical ts.writable hNeP oldQ typedQ.1 zQ typedQ.2.2
      (ts.dex ▸ congrArg PortfolioHeader.dex hRdQFee) (hRdQFee.trans hQHdrEq)
      (fun j hj => (hLegsQFee j hj).trans (hQPre (UInt64.ofNat j) (by
        simp only [UInt64.toNat_ofNat']
        omega)))
      inv hB FA tailMem hId0 hIdentQ hNotRes0 fun hDexEq =>
        (TwoPflBookRel.of_reads hD0In hM0In hL0In hQIn).trans
          ((settle_fee_twoPfl hi sb mem pf fbFee active (hSideIn.symm ▸ hSideNe) hMktIn'
            (hLegMidIn.trans hMidIn.symm)
            (fun k hk => (hQPre k hk).trans (hQIn k hk).symm)).trans
            (mode1Rest_book pf hi ts.frame FS.room hKey1Fee hMidFee hActFee hMktFee hLegMidFee
              hSideFee (hSideOpen hDexEq) hCloseB.1 (hRawFee.symm ▸ hCloseB.2) rest))
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side _ cur (FS.room.mono (by omega)) tail
    exact book_commit_mode0 P pf hnd inv hB FA
      (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
      (FS.id.trans ident) fun hDexEq => by
        have m0 := mode0Phase_book pf hi side _ cur (FS.room.mono (by omega)) hNotResFee hActFee
          hMktFee (hLegMidFee.trans hMidFee.symm) hSideFee (hSideOpen hDexEq) (hRawFee.symm ▸ hCloseB.2) tail
        have hMidSt : DmpBookStep (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
            (AccountView.dataPtr (b.slotPtr 2)) (b.key 1) i sIn sPost := by
          refine ⟨(sb.res.trans (by
                unfold ResidualDelta
                rw [fbFee.res, fbFee.mkt, hFeeD, hFeeM])).trans m0.res,
            m0.nextId.trans (fbFee.nextId.trans ((congrArg Dex.nextMarketId hFeeD).trans sb.nextId)),
            m0.mid.trans ((congrArg Market.marketId fbFee.mkt).trans ((congrArg Market.marketId hFeeM).trans sb.mid)),
            fun _ hSt => m0.resolved (fun hR => absurd hR hNotResFee) hSt, hi,
            fun j hj hne => (m0.otherLeg j hj hne).trans
              ((fbFee.otherLeg j hj hne).trans ((legs j hj).trans (sb.otherLeg j hj hne))),
            fun hwf => m0.legWf (fun hact' => by
              rcases hwf active with ⟨hO, hR⟩ | ⟨hFl, _⟩
              · exact Or.inl ⟨hSideFee ▸ hSideIn ▸ hO, hRawFee ▸ hRawIn ▸ hR⟩
              · exact absurd (hSideIn.symm.trans hFl) hSideNe),
            Or.inr ⟨active, hMktIn', hLegMidIn.trans hMidIn.symm, ?_⟩,
            fun hwf => ?_, fun hwf => ?_, fun hwf => ?_, fun hwf => ?_⟩
          · rcases m0.legSlot with hEq | ⟨_, _, _, h0 | ⟨hm, hi'⟩⟩
            · rw [hEq]
              exact Or.inr ⟨hMktFee, hLegMidFee.trans hMidIn.symm⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hm, hi'.trans (hMidFee.trans hMidIn.symm)⟩
          · have hwfF : LegWf (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)) := fun _ =>
              Or.inl ⟨hSideFee ▸ hSideOpen hDexEq, hRawFee ▸ hRawPos⟩
            have d1 := m0.deltaL hwfF
            rw [fbFee.mkt, hFeeM, sb.rawL] at d1
            simpa only [slotLong, hActFee, hMktFee, hSideFee, hRawFee, active, hMktIn', hSideIn, hRawIn,
              ne_eq, not_false_eq_true, true_and] using d1
          · have hwfF : LegWf (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)) := fun _ =>
              Or.inl ⟨hSideFee ▸ hSideOpen hDexEq, hRawFee ▸ hRawPos⟩
            have d2 := m0.deltaS hwfF
            rw [fbFee.mkt, hFeeM, sb.rawS] at d2
            simpa only [slotShort, hActFee, hMktFee, hSideFee, hRawFee, active, hMktIn', hSideIn, hRawIn,
              ne_eq, not_false_eq_true, true_and] using d2
          · have hwfF : LegWf (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)) := fun _ =>
              Or.inl ⟨hSideFee ▸ hSideOpen hDexEq, hRawFee ▸ hRawPos⟩
            have d3 := m0.deltaA hwfF
            rw [fbFee.mkt, hFeeM, sb.actL] at d3
            simpa only [slotActive, hActFee, hMktFee, hSideFee, active, hMktIn', hSideIn,
              ne_eq, not_false_eq_true, true_and] using d3
          · have hwfF : LegWf (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)) := fun _ =>
              Or.inl ⟨hSideFee ▸ hSideOpen hDexEq, hRawFee ▸ hRawPos⟩
            have d4 := m0.deltaP hwfF
            rw [fbFee.mkt, hFeeM] at d4
            have hP := sb.pnl
            have hLP : (Leg.read feeOut (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).posPnl =
                (Leg.read sSettle (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).posPnl :=
              fbFee.legPnl.trans (congrArg Leg.posPnl (legs i hi))
            simp only [slotPosPnl, hActFee, hMktFee, hLP, active, hMktIn',
              ne_eq, not_false_eq_true, and_self, ↓reduceIte] at d4 ⊢
            omega
        exact ⟨i, stack_bookStep pf input.1 hMidSt⟩

#print axioms liquidate_preserves_marketBookInv

end Percolator.Verify.TypedMarketBookT2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT2."
