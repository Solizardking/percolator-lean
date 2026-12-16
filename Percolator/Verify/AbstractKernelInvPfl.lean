/-
  Percolator.Verify.AbstractKernelInvPfl
  `bilateralReduceCore` and two-portfolio compositions over `MktGlobalInv`, `mktFrozenFields` and
  `DexBucketsConserved`, plus `legSumRead_eq_chainLegSum` bridging `SvmState` leg sums to
  `TypedChainComposition.PflMmExact`.
-/
import Percolator.Verify.AbstractKernelInvPflA
namespace Percolator.Verify.AbstractKernelInvPfl
open LeanSVM LeanSVM.Verify LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields DexBucketsConserved)
/-! ## 6. `bilateralReduceCore` -/
theorem legCloseCap_step {rawB oi raw r : UInt64} {s s' : SvmState} (hSp : StackRoom s 8)
    (h : legCloseCap rawB oi raw s = .ok r s') : StepOK s s' 8 := (legCloseCap_spec hSp h).2
theorem portfolioReads {p : Ptr} {s t : SvmState} (valid : SpanValid p PflOff.size)
    (agree : AccMemUnchanged s t p PflOff.size) : PortfolioHeader.read t p = PortfolioHeader.read s p ∧
    ∀ j : UInt64, j.toNat < 8 → Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j) := by
  refine ⟨PortfolioHeader.read_eq_of_mem_agree (legLayout.hdrSpan_valid valid)
    (fun x hx => agree x (legLayout.hdrSpan_sub_totalSpan hx)), fun j hj => ?_⟩
  rw [← legLayout_ptr]
  exact Leg.read_eq_of_mem_agree (legLayout.elemSpan_valid valid hj)
    (fun x hx => agree x (legLayout.elemSpan_sub_totalSpan valid hj hx))
theorem pflMm_frame {d m p : Ptr} (pf : PFrame d m p) {s s' : SvmState} {W : Ptr → Prop}
    (hW : MemStackOr s s' W) (hD : ∀ x, inSpan p PflOff.size x → ¬ W x) :
    PflMmExactRead s p → PflMmExactRead s' p := fun hx => by
  obtain ⟨hHdr, hLeg⟩ := portfolioReads pf.vp (hW.accMemUnchanged pf.vp hD)
  unfold PflMmExactRead legSumRead sumLockedMm at hx ⊢
  rwa [hHdr, legSum_congr _ fun j hj => congrArg Leg.lockedMm (hLeg j hj)]
theorem pflFoot_disj {d m p q : Ptr} (pfp : PFrame d m p) (hpq : spansDisjoint p PflOff.size q PflOff.size) :
    ∀ x, inSpan p PflOff.size x → ¬ PflFoot d m q x := fun x hx hF => by
  rcases hF with h | h | h
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.dp) (inFieldSpans_inSpan pfp.vd (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint (spansDisjoint_symm pfp.mp) (inFieldSpans_inSpan pfp.vm (by decide) h) hx
  · exact not_inSpan_of_spansDisjoint hpq h hx
def BilatInv (d m pL pS : Ptr) (s s' : SvmState) : Prop :=
  (PflMmExactRead s pL → PflMmExactRead s' pL) ∧ (PflMmExactRead s pS → PflMmExactRead s' pS) ∧
  Dex.read s' d = Dex.read s d ∧ (MktGlobalInv (Market.read s m) → MktGlobalInv (Market.read s' m)) ∧
  mktFrozenFields (Market.read s' m) = mktFrozenFields (Market.read s m)
private theorem store_stack_eq {s t : SvmState} {p o v initialSp : UInt64}
    (run : storeU64 p o v s = .ok () t) (prev : s.stackSp = initialSp) : t.stackSp = initialSp :=
  (storeU64_sp run).trans prev
theorem reduceTail_of_ctx {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) {oiL' oiS' rL' rS' adlL' adlS' redL redS cur : UInt64} (s sT s' : SvmState)
    (c : Ctx s sT d m pL (legPtrAt pL slotL) (Dex.read s d) (Market.read s m) (PortfolioHeader.read s pL)
      (Leg.read s (legPtrAt pL slotL)))
    (hSp : StackRoom sT 80) (hA : adlL' ≤ ADL_ONE ∧ adlS' ≤ ADL_ONE)
    (h : (do Market.set_oiLong m oiL'
             Market.set_oiShort m oiS'
             Market.set_rawBasisLong m rL'
             Market.set_rawBasisShort m rS'
             Market.set_adlLong m adlL'
             Market.set_adlShort m adlS'
             debitLegRaw m pL slotL redL cur
             debitLegRaw m pS slotS redS cur) sT = .ok () s') :
    BilatInv d m pL pS s s' := by
  have f := pfL.leg hiL
  ctx_peel h
  have hR6 := StackRoom.of_sp_eq hSp ((storeU64_sp hk).trans (by
    solve_by_elim (maxDepth := 12) only [store_stack_eq, *, rfl]))
  bdn _ s7 hk7
  have d1 := debitLegRaw_preserves_inv pfL hiL _ s7 (hR6.mono (by omega)) hk7
  have d2 := debitLegRaw_preserves_inv pfS hiS s7 s'
    (MathSpecs.StackStep.room_after (need := 40) (k := 40) hR6
      (debitLegRaw_stack pfL hiL _ s7 (hR6.mono (by omega)) hk7)) h
  have hDS := pflFoot_disj pfS (spansDisjoint_symm hLS)
  have hS6 := pflMm_frame pfS (MemStackOr.weaken (fun _ hx => wall_pflFoot pfL hiL hx) c.w) hDS
  refine ⟨fun hx => pflMm_frame pfL d2.2.2.2 (pflFoot_disj pfL hLS) (d1.1 (pflMm_of_ctx pfL hiL c rfl rfl hx)),
    fun hx => d2.1 (pflMm_frame pfS d1.2.2.2 hDS (hS6 hx)), by rw [d2.2.1, d1.2.1, c.rd],
    fun hI => d2.mkt.1 (d1.mkt.1 ?_), ?_⟩
  · rw [c.rm]
    exact ⟨hA.1, hA.2, hI.2.2.1, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
  · rw [d2.mkt.2, d1.mkt.2, c.rm]
    rfl
theorem closeCap_frame {rawB oi raw r : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : legCloseCap rawB oi raw s = .ok r t) : SymExec.SymFrame (fun _ => False) s t ∧ StackStep s t 8 := by
  have room : StackRoom s 8 := ⟨lo, hi⟩
  svm_symexec +split h using [legCloseCap]
  all_goals apply AccountFrameAuto.StepFrame.iff_symFrame.mp
  all_goals first | exact .of_eq hpost _ _ | svm_step_compose
def reductionTail (m p q i j x y slot oiL oiS rL rS adlL adlS : UInt64) : SolanaM Unit := do
  Market.set_oiLong m oiL
  Market.set_oiShort m oiS
  Market.set_rawBasisLong m rL
  Market.set_rawBasisShort m rS
  Market.set_adlLong m adlL
  Market.set_adlShort m adlS
  debitLegRaw m p i x slot
  debitLegRaw m q j y slot
theorem reduction_prefix {m p q i j qty x y slot : UInt64} {req : Bool} {s t : SvmState} (room : StackRoom s 32)
    (run : bilateralReduceCore m p q i j qty x y slot req s = .ok () t) :
    ∃ u oiL oiS rL rS adlL adlS, AccountFrameAuto.StepFrame (fun _ => False) 32 s u ∧
      adlL ≤ ADL_ONE ∧ adlS ≤ ADL_ONE ∧ reductionTail m p q i j x y slot oiL oiS rL rS adlL adlS u = .ok () t := by
  unfold bilateralReduceCore at run
  simp only [← reductionTail.eq_def] at run
  svm_symexec +split run using [deriveAdl_frame, closeCap_frame]
  all_goals exact ⟨_, _, _, _, _, _, _, by svm_step_compose, by assumption, by assumption, run⟩
theorem bilateralReduceCore_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) {qty redL redS cur : UInt64} {req : Bool} (s s' : SvmState) (hSp : StackRoom s 112)
    (h : bilateralReduceCore m pL pS slotL slotS qty redL redS cur req s = .ok () s') : BilatInv d m pL pS s s' := by
  obtain ⟨u, _, _, _, _, _, _, fr, long, short, tail⟩ := reduction_prefix (hSp.mono (by decide)) h
  exact reduceTail_of_ctx pfL pfS hLS hiL hiS s u s' (Ctx.init.stackOnly (pfL.leg hiL) (fr.to_memStackOr hSp.2))
    (fr.stack.room_after hSp) ⟨long, short⟩ tail
/-! ## 7. Two-portfolio compositions -/
theorem BilatInv.of_pair {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {s s1 s' : SvmState}
    (h1 : PflKernelInv d m pL s s1) (h2 : PflKernelInv d m pS s1 s') : BilatInv d m pL pS s s' :=
  ⟨fun hx => pflMm_frame pfL h2.2.2.2 (pflFoot_disj pfL hLS) (h1.1 hx),
   fun hx => h2.1 (pflMm_frame pfS h1.2.2.2 (pflFoot_disj pfS (spansDisjoint_symm hLS)) hx),
   h2.2.1.trans h1.2.1, fun hx => h2.mkt.1 (h1.mkt.1 hx), h2.mkt.2.trans h1.mkt.2⟩
/-- Either a debit or a credit on the left, followed by a credit on the right, preserves both portfolios. -/
theorem rawCreditPair_preserves_inv {d m pL pS : Ptr} (pfL : PFrame d m pL) (pfS : PFrame d m pS)
    (hLS : spansDisjoint pL PflOff.size pS PflOff.size) {slotL slotS : UInt64} (hiL : slotL.toNat < 8)
    (hiS : slotS.toNat < 8) (debit : Bool) {tL tS : UInt8} {aL aS cur : UInt64} (s s' : SvmState)
    (hSp : StackRoom s 80)
    (h : ((if debit then debitLegRaw m pL slotL aL cur else creditLegRaw m pL slotL tL aL cur) >>=
      fun _ => creditLegRaw m pS slotS tS aS cur) s = .ok () s') : BilatInv d m pL pS s s' := by
  obtain ⟨_, mid, leftRun, rightRun⟩ := (bind_ok_iff ..).mp h
  let side := if debit then none else some tL
  have left : rawLegOp m pL slotL aL cur side s = .ok () mid := by
    cases debit
    all_goals exact leftRun
  have room := hSp.mono (show 40 ≤ 80 by decide)
  exact BilatInv.of_pair pfL pfS hLS (rawLeg_inv pfL hiL room left)
    (creditLegRaw_preserves_inv pfS hiS mid s' ((rawLeg_frame pfL hiL room left).stack.room_after hSp) rightRun)
/-! ## 8. Bridge to `TypedChainComposition.PflMmExact` -/
def DataAgrees (s : SvmState) (p : Ptr) (a : ChainAcct) : Prop :=
  ∀ off : Nat, off < PflOff.size.toNat → byteArrayRead a.data off = s.mem (p + UInt64.ofNat off)
theorem portfolio_frame {p : Ptr} (hv : SpanValid p PflOff.size) : portfolioLayout.frame p :=
  portfolioLayout.frame_of_spanValid ((portfolioLayout_totalSize).symm ▸ hv)
theorem chain_leg_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) {j : Nat} (hj : j < 8) :
    TypedChainComposition.legOf a j = Leg.read s (legPtrAt p (UInt64.ofNat j)) :=
  (TypedArrayAuto.StructArrayLens.readElem_eq_readBytes_codec (L := legLayout)
    portfolioLayout.elem hv hj (by decide) hMem).symm
theorem chain_hdr_eq_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) : TypedChainComposition.pflOf a = PortfolioHeader.read s p :=
  portfolioLayout.hdr.readBytes_eq (portfolio_frame hv).hdr_spanValid fun k hk =>
    hMem k (Nat.lt_of_lt_of_le hk (by decide))
theorem legSumRead_eq_chainLegSum {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.legSum Leg.lockedMm a = legSumRead s p :=
  congrArg List.sum (List.map_congr_left fun j hj => by
    have hjLt := List.mem_range.mp hj
    rw [chain_leg_eq_read hv hMem hjLt]
    exact ite_eq_right_iff.mpr fun ha => (congrArg UInt64.toNat (hClean _ (Specs.ofNat_lt8 hjLt) ha)).symm)
theorem pflMmExact_iff_read {s : SvmState} {p : Ptr} (hv : SpanValid p PflOff.size) {a : ChainAcct}
    (hMem : DataAgrees s p a) (hClean : InactiveLegsClean s p) :
    TypedChainComposition.PflMmExact a ↔ PflMmExactRead s p := by
  unfold TypedChainComposition.PflMmExact PflMmExactRead
  rw [legSumRead_eq_chainLegSum hv hMem hClean, chain_hdr_eq_read hv hMem]
theorem dataAgrees_readChainAcctFromSlot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat) :
    DataAgrees sPost (AccountView.dataPtr q) (readChainAcctFromSlot sPost key q exec) := fun off hoff =>
  byteArrayRead_readByteArray sPost _ _ off (by omega)
theorem legSumRead_eq_chainLegSum_slot (sPost : SvmState) (key : Pubkey) (q : Ptr) (exec : Bool)
    (hv : SpanValid (AccountView.dataPtr q) PflOff.size)
    (hlen : PflOff.size.toNat ≤ (sPost.readU64 (q + ABI.accDataLenOffset)).toNat)
    (hClean : InactiveLegsClean sPost (AccountView.dataPtr q)) :
    TypedChainComposition.legSum Leg.lockedMm (readChainAcctFromSlot sPost key q exec) =
      legSumRead sPost (AccountView.dataPtr q) ∧
    (TypedChainComposition.PflMmExact (readChainAcctFromSlot sPost key q exec) ↔
      PflMmExactRead sPost (AccountView.dataPtr q)) :=
  ⟨legSumRead_eq_chainLegSum hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean,
   pflMmExact_iff_read hv (dataAgrees_readChainAcctFromSlot sPost key q exec hlen) hClean⟩
end Percolator.Verify.AbstractKernelInvPfl
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractKernelInvPfl."
