import Percolator.Verify.AbstractPortfolioSumsLiqCommit
import LeanSVM.Verify.Hygiene
/-!
# `PortfolioSums` liquidation: mode 1 and the handler (percolator-lean#78)
The takeover (mode 1) commit over victim and takeover portfolios, and `handleLiquidate` end to end.
-/
namespace Percolator.Verify.AbstractPortfolioSumsT2
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum LeanSVM.Verify.MathSpecs Percolator
open LeanSVM.Math
open TypedChainComposition TypedChainSums AbstractTradeWire1 TypedLiqPhases
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractKernelInvPfl
open AbstractTradeWire2 AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open TypedChainSums.Transport
/-- Commit mode-1 liquidation across the victim and takeover portfolios. -/
theorem liquidate_mode1_preserves_portfolioSums {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds feeDS : List Nat} {fee : Nat} {i : UInt64}
    (P : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (hi : i.toNat < 8)
    (inv : w.Inv c) (sums : PortfolioSums w.progId c w.dexKey)
    (FS : FeeStage w b hCpi u i feeDS fee) (FA : FeeAccounting b hCpi u ds)
    (creditPre : CreditDelta (b.dataPtr 0) (b.dataPtr 2) (b.sPreCpi hCpi) u)
    {side : UInt8} {raw cur n sf mid fresh : UInt64}
    (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (run : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr
      n sf 1 side raw cur mid fresh i u = .ok () t) :
    PortfolioSums w.progId (commitTx c metas signers t) w.dexKey := by
  obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ run
  have feeHdr : AccMemUnchanged b.sPre u (b.slotPtr 0) 88 := fun _ hx =>
    (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
      (fun hit => by
        rcases FS.hdsS 0 hit with h | h
        all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
    (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le P.hD P.szD)
      (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
  obtain ⟨oQ, oldQ, typedQ, hdrQ, _⟩ := ts.account
  have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
  obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame FS.room rest
  have credit := liq_mode1_phase_credit pf hi ts.frame FS.room rest
  have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
      DirtyData b [0, 1, 2, 7] x := by
    obtain ⟨j, hj, mem, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd P hit)
    exact ⟨j, hj, List.mem_append_left [7] mem, ndj, span⟩
  have tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ [7])) :=
    out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
      h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
        (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
  have ex7 : ∀ j ∈ ([7] : List Nat), j = 7 := fun _ => List.mem_singleton.mp
  have exQ : ∀ j (hj : j < metas.length), j ∈ ([7] : List Nat) → (metas[j]'hj).key = b8.key 7 := by
    intro j hj hit
    obtain rfl := List.mem_singleton.mp hit
    rfl
  obtain ⟨hdr, _⟩ := commit_frames hnd FA tail ex7
  have readP := (TxCommitFrame.readback_of_header (b := b) (i := 2) ⟨hnd 2, P.wP⟩
    (hdr 2 (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) (.inl (by decide)))).1
  have readQ := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
    (hdr 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 ts.canonical) (.inr rfl))).1
  have oldHdr : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    chain_hdr_eq_read pf.vp P.agP
  have idP := FS.id.trans out.1
  obtain ⟨coverP, preP, postP⟩ := portfolio_commit (b := b) (i := 2) P.hP
    ⟨P.ownP, portfolioLayout_totalSize ▸ P.szP, P.magP⟩ readP oldHdr rfl idP.2.2.2.1 idP.2.2.2.2
  obtain ⟨coverQ, preQ, postQ⟩ := portfolio_commit oldQ typedQ readQ hdrQ rfl
    out.2.1.2.2.2.1 out.2.1.2.2.2.2
  have other := commit_other P hnd FA tail ex7 exQ
  have cap := commit_capital P hnd inv FA tail ex7 exQ
    (Ne.symm (key_ne_dex b8 7 inv oldQ (zQ ▸ by decide)))
  have ne : b.key 2 ≠ b8.key 7 := txAccSpecs_nonDup_key_ne c metas signers
    (Nat.lt_of_lt_of_le (by decide) b.hLen) (Nat.lt_of_lt_of_le (by decide) b8.hLen)
    (by decide : (2 : Nat) ≠ 7) (b.hNonDup 2 (hnd 2)) (b8.hNonDup 7 ts.canonical)
  apply PortfolioSums.of_two_update (k1 := b.key 2) (k2 := b8.key 7) sums
  · intro k a live
    by_cases victim : k = b.key 2
    · exact Or.inl victim
    by_cases takeover : k = b8.key 7
    · exact Or.inr (Or.inl takeover)
    · exact Or.inr (Or.inr ((other k victim takeover).2 a live))
  · exact fun k hp hq => (other k hp hq).1
  · rw [preP, postP, preQ, postQ, cap]
    have linkP : (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).dex = b.key 0 :=
      (congrArg PortfolioHeader.dex (dmp_hdr_mem (b.sPreCpi_mem hCpi) (b.dataPtr 2))).trans P.pflDex
    have linkQ : (PortfolioHeader.read u (b8.dataPtr 7)).dex = b.key 0 := ts.dex
    simp only [linkP, linkQ]
    simp only [ne, ite_false]
    by_cases same : b.key 0 = w.dexKey
    · simp only [same, ite_true]
      have preDex : dexOf (c.acctOrEmpty w.dexKey) = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) := by
        have old : c.accts (b.key 0) = some P.oD := P.hD
        rw [← same, acctOrEmpty_eq_of_lookup old]
        exact P.rdD.trans (dmp_dex_mem (b.sPreCpi_mem hCpi) (b.dataPtr 0)).symm
      rw [preDex]
      unfold CreditDelta at creditPre
      change (Dex.read t (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2)).totalLockedMm.toNat) +
          ((PortfolioHeader.read u (b8.dataPtr 7)).capital.toNat +
            (PortfolioHeader.read u (b8.dataPtr 7)).totalLockedMm.toNat) =
        (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).totalCapital.toNat +
          ((PortfolioHeader.read t (b.dataPtr 2)).capital.toNat +
            (PortfolioHeader.read t (b.dataPtr 2)).totalLockedMm.toNat) +
          ((PortfolioHeader.read t (b8.dataPtr 7)).capital.toNat +
            (PortfolioHeader.read t (b8.dataPtr 7)).totalLockedMm.toNat)
      change (PortfolioHeader.read t (b.dataPtr 2)).capital.toNat +
          (PortfolioHeader.read t (b.dataPtr 2)).totalLockedMm.toNat +
          (PortfolioHeader.read t (b8.dataPtr 7)).capital.toNat +
          (PortfolioHeader.read t (b8.dataPtr 7)).totalLockedMm.toNat +
          (Dex.read u (b.dataPtr 0)).totalCapital.toNat =
        (PortfolioHeader.read u (b.dataPtr 2)).capital.toNat +
          (PortfolioHeader.read u (b.dataPtr 2)).totalLockedMm.toNat +
          (PortfolioHeader.read u (b8.dataPtr 7)).capital.toNat +
          (PortfolioHeader.read u (b8.dataPtr 7)).totalLockedMm.toNat +
          (Dex.read t (b.dataPtr 0)).totalCapital.toNat at credit
      omega
    · simp only [same, ite_false, Nat.add_zero]
/-- Successful liquidation preserves the finite sum of credits committed to the account database. -/
theorem liquidate_preserves_portfolioSums {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (sums : PortfolioSums w.progId c w.dexKey) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () t) :
    PortfolioSums w.progId (commitTx c metas signers t) w.dexKey := by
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
  have legFrame : Leg.read feeIn (legPtrAt (b.dataPtr 2) i) =
      Leg.read sSettle (legPtrAt (b.dataPtr 2) i) := legs i hi
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    rw [legFrame]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 :=
    (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage P pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨creditFee, ds, FA⟩ := fee_credit P pf hnd inv policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have creditSettle : CreditDelta (b.dataPtr 0) (b.dataPtr 2) sIn sSettle :=
    settleAndRefreshLeg_credit pf hi roomIn settle
  have header' : PortfolioHeader.read feeIn (b.dataPtr 2) =
      PortfolioHeader.read sSettle (b.dataPtr 2) := header
  have beforeHdr : PortfolioHeader.read sIn (b.dataPtr 2) =
      PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) :=
    (pfl_read_frame pf input.1 (fun _ _ bad => bad)).1
  have beforeDex : Dex.read sIn (b.dataPtr 0) = Dex.read (b.sPreCpi hCpi) (b.dataPtr 0) :=
    Dex.read_eq_of_memStackOr pf.vd input.1 (fun _ _ bad => bad)
  have afterDex : Dex.read feeIn (b.dataPtr 0) = Dex.read sSettle (b.dataPtr 0) :=
    Dex.read_eq_of_memStackOr pf.vd mem (fun _ _ bad => bad)
  have creditPre : CreditDelta (b.dataPtr 0) (b.dataPtr 2) (b.sPreCpi hCpi) feeOut := by
    unfold CreditDelta at creditFee creditSettle ⊢
    rw [beforeHdr, beforeDex] at creditSettle
    rw [header', afterDex] at creditFee
    omega
  by_cases mode1 : mode = 1
  · subst mode
    exact liquidate_mode1_preserves_portfolioSums P hnd pf hi inv sums FS FA creditPre num tail
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    exact liquidate_mode0_preserves_portfolioSums P hnd pf hi inv sums FS FA creditPre tail
end Percolator.Verify.AbstractPortfolioSumsT2
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPortfolioSumsT2."
