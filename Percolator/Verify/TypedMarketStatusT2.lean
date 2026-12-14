import Percolator.Verify.TypedMarketStatusT13
import Percolator.Verify.TypedOiLeRawT2
import Percolator.Verify.TypedMarketBookT2Prefix
import LeanSVM.Verify.Hygiene

/-!
# Op 12 (`liquidate`) Preserves `AllMarketsValidStatus`

Combines `liq_prefix_state`, `book_fee_credit`, `TypedCoreLiveOpsDischarge`
(`settle_effect`, `fee_token_slot_keep`, `mode0_effect`, `mode1_effect`), and `bfee_commit_frames`.
-/

namespace Percolator.Verify.TypedMarketStatusT2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open TypedChainComposition TypedChainSums TypedTradeWire1 TypedTradeWire2 TypedLiqPhases
open TypedKernelInvPfl Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedLiqMode1
open TypedLiqId TypedLiqEnv4 LeanSVM.Verify.AgaveAuto TypedMarketSumsTransport
open TypedMarketSumsT1 TypedMarketSumsT2 TypedOiLeRawT2Fee TypedMarketBookT2FeeAux
open TypedMarketBookT2Fee TypedCoreInsBufLink TypedInsCoreLiveOpsLaw TypedInsuranceSpecs
open TypedCoreLiveOpsDischarge TypedMarketStatusBase TypedMarketStatusT13

private theorem bfee_commit_frames {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (bfee : BookFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) :
    (∀ j (hj : j < metas.length), NdSlot c metas signers j hj → j < 3 ∨ j = 7 →
      AccMemUnchanged b.sPre t (b.slotPtr j) 88) ∧
    TypedMarketSumsTransport.CreditFrame c (commitTx c metas signers t)
      (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k) := by
  constructor
  · intro j hj ndj small
    have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr j) 88 := fun _ hx =>
      (mem_clean bfee.foot hj ndj (fun hit => by
        rcases bfee.slots j hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    exact feeHdr.trans fun _ hx =>
      (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) hj ndj nofun
        (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  · have avoid : SlotsAvoid c metas signers
        (fun k => ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k)
        (fun x => (DirtyData b ([0, 1, 2] ++ ex) x ∨ b.inDirtySlots ds x) ∨ x.toNat < ACC_MEM_LO.toNat) := by
      intro j hj ndj clean x hx
      exact slot_avoid b hj ndj (fun hit => clean ⟨j, hj, List.mem_append_right _ hit, rfl⟩)
        (inSlotHeaderOrData_sub_inSlotFull
          (serializeTx_slot_info c metas signers ix w.progId b.hB hj ndj).2.1 hx)
        (Or.inl fun hit => clean ⟨j, hj, List.mem_append_left _ hit, rfl⟩)
    have frame := accountFrame_of_avoid (pid := w.progId) (s := b.sPreCpi hCpi) b.hB rfl
      ((bfee.foot.trans tail).weaken fun _ hit => hit.elim
        (Or.imp_left (Or.imp_left fun ⟨j, hj, mem, ndj, span⟩ =>
          ⟨j, hj, List.mem_append_left _ mem, ndj, span⟩)) (Or.inl ∘ Or.inl)) avoid
    exact ⟨fun k a clean ha => by
      obtain ⟨a', ha', owner, bytes, _⟩ := frame.present k a clean ha
      exact ⟨a', ha', owner, bytes⟩, frame.absent⟩

private theorem status_commit_all {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (hAll : AllMarketsValidStatus w.progId w.dexKey c)
    (bfee : BookFeeAccounting b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex)))
    (ex7 : ∀ j ∈ ex, j = 7)
    (exOk : ∀ j (hj : j < metas.length), j ∈ ex →
      StatusKeyOk w.progId w.dexKey (commitTx c metas signers t) (metas[j]'hj).key)
    (tokKeep : ∀ j : Fin 7, j = 3 ∨ j = 5 → ∀ a : ChainAcct, c.accts (b.key j) = some a →
      isLiveMktAcct w.progId a →
      ∃ a', (commitTx c metas signers t).accts (b.key j) = some a' ∧ a'.data = a.data)
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (step : ValidMktStatus (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
      ValidMktStatus (Market.read t (b.dataPtr 1))) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers t) := by
  obtain ⟨hdr, fr⟩ := bfee_commit_frames bfee tail
  have read (i : Fin 3) (wr : metaIsWritable metas (b.key ⟨i.val, by omega⟩) = true) :=
    (TxCommitFrame.readback_of_header (b := b) (i := ⟨i.val, by omega⟩) ⟨hnd ⟨i.val, by omega⟩, wr⟩
      (hdr i.val (Nat.lt_of_lt_of_le (by omega) b.hLen) (b.hNonDup ⟨i.val, by omega⟩ (hnd ⟨i.val, by omega⟩))
        (Or.inl i.isLt))).1
  have d := read 0 P.wD
  have m := read 1 P.wM
  have p := read 2 P.wP
  have oldD : b.acct 0 = P.oD := AgaveAuto.acctOrEmpty_eq_of_lookup P.hD
  have oldM : b.acct 1 = P.oM := AgaveAuto.acctOrEmpty_eq_of_lookup P.hM
  have oldP : b.acct 2 = P.oP := AgaveAuto.acctOrEmpty_eq_of_lookup P.hP
  have mp := m.readStruct (svm_codec Market) (by
    have h1 : (b.acct ⟨1, by omega⟩).data.size = Market.size.toNat :=
      (congrArg (fun x => x.data.size) oldM).trans P.szM
    exact h1 ▸ Nat.le_refl _)
  change mktOf _ = Market.read t (b.dataPtr 1) at mp
  intro k a ha
  by_cases hD : ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
  · obtain ⟨j, hj, hMem, rfl⟩ := hD
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with (hSmall | hEx) | hDs
    · rcases hSmall with rfl | rfl | rfl
      · exact statusKey_of_sized d.lookup (d.data_size_eq.trans (oldD ▸ P.szD)) (by decide) a ha
      · cases Option.some.inj (m.lookup.symm.trans ha.1)
        have hs := b.sPreCpi_mem hCpi
        have hPreCpi := dmp_mkt_mem hs (b.dataPtr 1)
        have linkPost : (mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1))).dex = b.key 0 :=
          (congrArg Market.dex mp).trans (ident.2.2.1.trans ((congrArg Market.dex hPreCpi).trans P.mktDex))
        have linkPre : (mktOf P.oM).dex = b.key 0 :=
          (congrArg Market.dex P.rdM).trans P.mktDex
        have dexEq : (mktOf P.oM).dex = w.dexKey := linkPre.trans (linkPost.symm.trans ha.2.2)
        have hRdM : Market.read b.sPre (b.dataPtr 1) = mktOf P.oM := P.rdM.symm
        have pre : ValidMktStatus (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) := by
          rw [hPreCpi, hRdM]
          exact hAll (b.key 1) P.oM ⟨P.hM, ⟨P.ownM, P.szM, P.magM⟩, dexEq⟩
        rw [mp]
        exact step pre
      · exact statusKey_of_sized p.lookup (p.data_size_eq.trans (oldP ▸ P.szP)) (by decide) a ha
    · exact exOk j hj hEx a ha
    · have hExSub : ∀ x ∈ [0, 1, 2] ++ ex, x < 3 ∨ x = 7 := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl
          all_goals left
          all_goals decide
        · exact Or.inr (ex7 x h2)
      have hBk := bfee.tokens tail hExSub j hj hDs
      obtain ⟨a0, ha0, _⟩ := hBk.1.1 a ha
      have hJ35 := bfee.slots j hDs
      have hFin : ∃ f : Fin 7, (f = 3 ∨ f = 5) ∧ b.key f = (metas[j]'hj).key := by
        rcases hJ35 with rfl | rfl
        · exact ⟨3, Or.inl rfl, rfl⟩
        · exact ⟨5, Or.inr rfl, rfl⟩
      obtain ⟨f, hf35, hKeyEq⟩ := hFin
      obtain ⟨a2, ha2, hDataEq⟩ := tokKeep f hf35 a0 (hKeyEq.symm ▸ ha0.1)
        ⟨ha0.2.1.1, ha0.2.1.2.1, ha0.2.1.2.2⟩
      cases Option.some.inj ((hKeyEq ▸ ha2).symm.trans ha.1)
      have hOld := hAll _ a0 ha0
      rw [ValidMktStatus, mktOf, hDataEq]
      exact hOld
  · exact statusKey_of_framed hAll fr hD a ha

theorem liquidate_preserves_validStatus {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (hAll : AllMarketsValidStatus w.progId w.dexKey c) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMarketsValidStatus w.progId w.dexKey (commitTx c metas signers sPost) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1)
    fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    change (Leg.read feeIn (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) i)).active ≠ 0
    rw [legs i hi]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨feeMktEq, _, _⟩ := oi_fee_stage P pf hnd policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨_, dsB, BFA⟩ := book_fee_credit P pf hnd inv policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have hPreEq : Market.read sIn (b.dataPtr 1) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm input.1 (fun _ _ bad => bad)
  have hSettleEff := settle_effect pf hi cur (mode == 0) rfl rfl rfl rfl roomIn settle
  have hFeeInEq : Market.read feeIn (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm mem (fun _ _ bad => bad)
  have preToFee : ValidMktStatus (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
      ValidMktStatus (Market.read feeOut (b.dataPtr 1)) := fun pre0 => by
    rw [feeMktEq, hFeeInEq]
    exact validStatus_of_settleEffect hSettleEff (hPreEq.symm ▸ pre0)
  have tokKeepOf {ex : List Nat} (hTail : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ ex)))
      (hEx7 : ∀ x ∈ ex, x = 7) :
      ∀ j : Fin 7, j = 3 ∨ j = 5 → ∀ a : ChainAcct, c.accts (b.key j) = some a →
        isLiveMktAcct w.progId a →
        ∃ a', (commitTx c metas signers sPost).accts (b.key j) = some a' ∧ a'.data = a.data := by
    intro j hj a ha hLive
    refine FinancialLiquidation.fee_token_slot_keep P pf hnd policy hi roomFee cert
      (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
      j hj a ha hLive fun x hx => ?_
    exact mem_clean (ds1 := []) (hTail.weaken fun _ => Or.inl ∘ Or.inl)
      (Nat.lt_of_lt_of_le j.isLt b.hLen) (b.hNonDup j (hnd j)) nofun
      (Or.inl fun hit => by
        rcases List.mem_append.mp hit with h1 | h2
        · rcases hj with rfl | rfl
          all_goals
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            omega
        · have h7 := hEx7 j.val h2
          rcases hj with rfl | rfl
          all_goals omega) (Nat.le_refl _) hx
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun hit => by
          rcases FS.hdsS 0 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
        (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    have hEff1 := FinancialLiquidation.mode1_effect pf hi ts.frame FS.room rest
    apply status_commit_all P hnd hAll BFA tailMem (fun _ => List.mem_singleton.mp) ?_
      (tokKeepOf tailMem (fun _ => List.mem_singleton.mp))
      (FS.id.trans out.1) (fun pre0 => validStatus_of_settleEffect hEff1 (preToFee pre0))
    intro j hj hit
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨hdr, _⟩ := bfee_commit_frames BFA tailMem
    have read := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
      (hdr 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 ts.canonical) (.inr rfl))).1
    exact statusKey_of_sized read.lookup
      (read.data_size_eq.trans (show (b8.acct 7).data.size = _ from
        (congrArg (fun a : ChainAcct => a.data.size) (acctOrEmpty_eq_of_lookup oldQ)).trans zQ)) (by decide)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    have hLive0 : (Market.read feeOut (b.dataPtr 1)).status = STATUS_ACTIVE ∨
        (Market.read feeOut (b.dataPtr 1)).status = STATUS_WINDDOWN := by
      have hAct0 := FinancialLiquidation.liquidate_active unpack run
      have hSt1 : (Market.read sSettle (b.dataPtr 1)).status = (Market.read sIn (b.dataPtr 1)).status ∨
          ((Market.read sIn (b.dataPtr 1)).status = STATUS_ACTIVE ∧
            (Market.read sSettle (b.dataPtr 1)).status = STATUS_WINDDOWN) := hSettleEff.1.choose_spec.choose_spec.2.2.1
      rw [feeMktEq, hFeeInEq]
      rcases hSt1 with hEq | ⟨_, hWd⟩
      · exact Or.inl (hEq.trans (by
          rw [hPreEq]
          exact hAct0))
      · exact Or.inr hWd
    have hEff0 := FinancialLiquidation.mode0_effect pf hi side _ cur (FS.room.mono (by omega)) hLive0 tail
    have hTail0 : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ [])) :=
      frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit)
    exact status_commit_all P hnd hAll BFA hTail0 nofun nofun (tokKeepOf hTail0 nofun)
      (FS.id.trans ident) (fun pre0 => validStatus_of_settleEffect hEff0 (preToFee pre0))

#print axioms liquidate_preserves_validStatus

end Percolator.Verify.TypedMarketStatusT2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketStatusT2."
