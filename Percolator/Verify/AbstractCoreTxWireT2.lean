import Percolator.Verify.AbstractCoreTxWireT2Fee
import LeanSVM.Verify.Hygiene

/-!
# Op 12 (`liquidate`) preserves `AllMkts P`

The 7-slot commit transport (`fee_commit_all`) plus the mode 0 / mode 1 skeletons, consulting
`MktLaw` at `settle`, `mode0`, `credit` and `debit`.
-/

namespace Percolator.Verify.AbstractCoreTxWireT2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open TypedChainComposition TypedChainSums AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases
open AbstractKernelInvPfl Percolator.Core.Kernels Percolator.Core.Kernels.Specs AbstractLiqMode1Base
open TypedLiqId TypedLiqEnv4 LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.AgaveAuto
open AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AbstractCoreTxWireBase AbstractCoreTxWireLaw AbstractCoreTxWireT1 AbstractCoreTxWireT2Fee

variable {P : Market → Prop}

private theorem fee_commit_all {w : TypedWorld} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {u t : SvmState} {ds ex : List Nat}
    (A : DMPCtx c metas signers ix w.progId) (hnd : ∀ i, b.nonDup i = true)
    (hAll : AllMkts P w.progId w.dexKey c) (fee : FeeAccounting P b hCpi u ds)
    (tail : MemStackOr u t (DirtyData b ([0, 1, 2] ++ ex))) (ex7 : ∀ j ∈ ex, j = 7)
    (extra : ∀ j (hj : j < metas.length), j ∈ ex →
      KeyOk P w.progId w.dexKey (commitTx c metas signers t) (metas[j]'hj).key)
    (ident : DMId (b.sPreCpi hCpi) t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (step : P (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
      P (Market.read t (b.dataPtr 1))) :
    AllMkts P w.progId w.dexKey (commitTx c metas signers t) := by
  obtain ⟨header, frame⟩ := fee_commit_frames hnd fee tail ex7
  have read (i : Fin 7) (small : i.val < 3) (wr : metaIsWritable metas (b.key i) = true) :=
    (TxCommitFrame.readback_of_header (b := b) ⟨hnd i, wr⟩
      (header i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (hnd i)) (.inl small))).1
  have rd := read 0 (by decide) A.wD
  have rm := read 1 (by decide) A.wM
  have rp := read 2 (by decide) A.wP
  have oldD : b.acct 0 = A.oD := acctOrEmpty_eq_of_lookup A.hD
  have oldM : b.acct 1 = A.oM := acctOrEmpty_eq_of_lookup A.hM
  have oldP : b.acct 2 = A.oP := acctOrEmpty_eq_of_lookup A.hP
  have mp : mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1)) = Market.read t (b.dataPtr 1) :=
    rm.readStruct (svm_codec Market) (size_le A.hM A.szM)
  have slots : ∀ j ∈ [0, 1, 2] ++ ex, j < 3 ∨ j = 7 := by
    intro j hit
    rcases List.mem_append.mp hit with h | h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      omega
    · exact .inr (ex7 j h)
  intro k a ha
  by_cases eqM : k = b.key 1
  · subst k
    cases Option.some.inj (rm.lookup.symm.trans ha.1)
    have preM : mktOf A.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
      A.rdM.trans (dmp_mkt_mem (b.sPreCpi_mem hCpi) _).symm
    have linkPre : (mktOf A.oM).dex = b.key 0 := (congrArg Market.dex A.rdM).trans A.mktDex
    have linkPost : (mktOf ((commitTx c metas signers t).acctOrEmpty (b.key 1))).dex = b.key 0 :=
      (congrArg Market.dex mp).trans (ident.2.2.1.trans
        ((dmp_mkt_mem (b.sPreCpi_mem hCpi) _ |> congrArg Market.dex).trans A.mktDex))
    have dexEq : (mktOf A.oM).dex = w.dexKey := linkPre.trans (linkPost.symm.trans ha.2.2)
    have preOi : P (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) := by
      rw [← preM]
      exact hAll (b.key 1) A.oM ⟨A.hM, ⟨A.ownM, A.szM, A.magM⟩, dexEq⟩
    rw [mp]
    exact step preOi
  by_cases eqD : k = b.key 0
  · subst k
    exact keyOk_of_sized rd.lookup (rd.data_size_eq.trans (oldD ▸ A.szD)) (by decide) a ha
  by_cases eqP : k = b.key 2
  · subst k
    exact keyOk_of_sized rp.lookup (rp.data_size_eq.trans (oldP ▸ A.szP)) (by decide) a ha
  by_cases dirty : ∃ j, ∃ hj : j < metas.length, j ∈ [0, 1, 2] ++ ex ++ ds ∧ (metas[j]'hj).key = k
  · obtain ⟨j, hj, hit, key⟩ := dirty
    rcases List.mem_append.mp hit with body | token
    · rcases List.mem_append.mp body with small | ext
      · obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by simpa using small
        · exact (eqD key.symm).elim
        · exact (eqM key.symm).elim
        · exact (eqP key.symm).elim
      · exact (key ▸ extra j hj ext) a ha
    · exact (key ▸ fee.tokens tail slots hAll j hj token) a ha
  · exact keyOk_of_framed hAll frame dirty a ha

private theorem mode1_pres (law : MktLaw P) {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t)
    (pre : P (Market.read s mkt.dataPtr)) : P (Market.read t mkt.dataPtr) := by
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok h).2
  obtain ⟨hj, _, _, mk4, _⟩ := findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, active, _, _, _, _, sp4, _⟩ := AbstractTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  have pre4 : P (Market.read s4 mkt.dataPtr) := mk4.symm ▸ pre
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (bind_loadU8_ok h)).2
  have pre6 := law.settle tf.pf hj (room4.mono (by omega)) settle pre4
  obtain ⟨_, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) active settle
  have room6 := step6.room_after (need := 400) room4
  obtain ⟨_, s7, raw7, h⟩ := (bind_ok_iff ..).mp h
  have pre7 := law.credit tf.pf hj (room6.mono (by omega)) raw7 pre6
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := AbstractTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ active)
    (room6.mono (by omega)) raw7
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have pre8 := P_of_stackOnly pf.vm mem8 pre7
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  have preV := law.debit pf hi (step8.room_after (room7.mono (by omega))) debit pre8
  exact free_pres pf hi free preV

/-- Op 12 (`liquidate`) preserves `AllMkts P`. -/
theorem liquidate_preserves (law : MktLaw P) {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (hAll : AllMkts P w.progId w.dexKey c) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    AllMkts P w.progId w.dexKey (commitTx c metas signers sPost) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
    (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    liqFee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, A, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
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
  have roomFee : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨feeDS, fee, FS⟩ := fee_stage A pf hnd inv policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨feeMktEq, ds, FA⟩ := fee_stage_keyOk A pf hnd policy h22 hi roomFee cert
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  have preToFee : P (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
      P (Market.read feeOut (b.dataPtr 1)) := fun pre0 => by
    have p1 := P_of_stackOnly pf.vm input.1 pre0
    have p2 := law.settle pf hi roomIn settle p1
    have p3 := P_of_stackOnly pf.vm mem p2
    rwa [feeMktEq]
  by_cases mode1 : mode = 1
  · subst mode
    obtain ⟨nine, lq, lo, cursor, _, guards, oi, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have feeHdr : AccMemUnchanged b.sPre feeOut (b.slotPtr 0) 88 := fun _ hx =>
      (mem_clean FS.foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 0 (hnd 0))
        (fun hit => by
          rcases FS.hdsS 0 hit with h | h
          all_goals omega) (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b hnd (FS.agree6 hnd)
      (b.slot_hdr_info_of_unchanged (hnd 0) feeHdr).1 num nine pf (size_le A.hD A.szD)
        (size_le A.hM A.szM) (size_le A.hP A.szP) cursor guards
    obtain ⟨oQ, oldQ, typedQ, _, _⟩ := ts.account
    have zQ : oQ.data.size = PflOff.size.toNat := portfolioLayout_totalSize ▸ typedQ.2.1
    obtain ⟨out, _⟩ := mode1_rest pf hi ts.frame FS.room rest
    have victim {x : Ptr} (hit : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) :
        DirtyData b [0, 1, 2, 7] x := by
      obtain ⟨j, hj, hit, ndj, span⟩ := dirty_lift (pflFoot_inDirty b hnd A hit)
      exact ⟨j, hj, List.mem_append_left [7] hit, ndj, span⟩
    have tailMem : MemStackOr feeOut sPost (DirtyData b ([0, 1, 2] ++ [7])) :=
      out.2.2.2.weaken fun x hx => hx.elim victim fun h =>
        h.elim (victim ∘ .inl) fun h => h.elim (victim ∘ .inr ∘ .inl)
          (span7_dirty b8 ts.canonical (acctOrEmpty_eq_of_lookup oldQ ▸ zQ))
    apply fee_commit_all A hnd hAll FA tailMem (fun _ => List.mem_singleton.mp) ?_
      (FS.id.trans out.1) (fun pre0 => mode1_pres law pf hi ts.frame FS.room rest (preToFee pre0))
    intro j hj hit
    obtain rfl := List.mem_singleton.mp hit
    obtain ⟨hdr, _⟩ := fee_commit_frames hnd FA tailMem (fun _ => List.mem_singleton.mp)
    have read := (TxCommitFrame.readback_of_header (b := b8) (i := 7) ⟨ts.canonical, ts.writable⟩
      (hdr 7 (Nat.lt_of_lt_of_le (by decide) b8.hLen) (b8.hNonDup 7 ts.canonical) (.inr rfl))).1
    exact keyOk_of_sized read.lookup
      (read.data_size_eq.trans (show (b8.acct 7).data.size = _ from
        (congrArg (fun a : ChainAcct => a.data.size) (acctOrEmpty_eq_of_lookup oldQ)).trans zQ)) (by decide)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ i mode1] at tail
    obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side _ cur
      (FS.room.mono (by omega)) tail
    exact fee_commit_all A hnd hAll FA
      (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd A hit)) nofun nofun
      (FS.id.trans ident) (fun pre0 => law.mode0 pf hi (FS.room.mono (by omega)) tail (preToFee pre0))


end Percolator.Verify.AbstractCoreTxWireT2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTxWireT2."
