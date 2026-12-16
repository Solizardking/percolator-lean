import Percolator.Verify.AbstractLiqMultiFinalB
namespace Percolator.Verify.AbstractLiqMultiFinalC
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
  LeanSVM.Verify.SymExec Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs TypedGeneralLiveness
  AbstractLiqMultiExistsA AbstractLiqMultiExistsD AbstractLiqMultiExistsF AbstractLiqMultiExistsH
  AbstractLiqMultiExistsI AbstractLiqMultiCoverA AbstractLiqForwardHelpers AbstractWindDownTrace
  AbstractWindDownAndLiveness AbstractKernelInvPfl LeanSVM.Verify.DoStep AbstractLiqMultiFinalA AbstractLiqMultiFinalB
private theorem feeDex_sub {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D D' : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (off : UInt64)
    (hfit : off.toNat + 8 ≤ Dex.size.toNat) (hmem : (⟨off, 8⟩ : FieldSpan) ∈ Dex.fieldSpans)
    (fee : UInt64) (hle : fee.toNat ≤ (s.readU64 (d + off)).toNat)
    (hAfter : ∀ r t, subU64At d off fee Err.arithmeticOverflow s = .ok r t →
      Dex.read t d = D' ∧ StructMemWrites d [⟨off, 8⟩] s t) :
    ∃ r t, subU64At d off fee Err.arithmeticOverflow s = .ok r t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp D' M H L := by
  obtain ⟨r, t, sub⟩ := op17_sub_ok (ptr := d) (off := off) (delta := fee) (err := Err.arithmeticOverflow) (s := s) hle
  obtain ⟨rd, w⟩ := hAfter r t sub
  exact ⟨r, t, sub, subU64At_sp sub, c.wD f hfit hmem rd w⟩
/-- The fee accounting prefix executes constructively for either source collateral tier. -/
theorem feeAccounting_exists {d m p lp : Ptr} (f : Frame d m p lp) {s0 s : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (fee : UInt64)
    (avail : fee.toNat ≤ H.capital.toNat + L.lockedMm.toNat) (locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
    (capital : fee.toNat ≤ D.totalCapital.toNat) (vault : fee.toNat ≤ D.vaultBalance.toNat) :
    ∃ t, feeAccounting d p lp H.capital L.lockedMm fee s = .ok () t ∧ t.stackSp = s.stackSp ∧
      Ctx s0 t d m p lp (TypedLiqPhases.feeDex D fee) M (feeHeader H fee) (feeLeg H L fee) := by
  let ff := TypedLiqPhases.feeFreeOf fee H.capital
  let fl := fee - ff
  have ffNat : ff.toNat = min fee.toNat H.capital.toNat := minU_toNat fee H.capital
  have flLe : fl.toNat ≤ H.totalLockedMm.toNat := by
    dsimp only [fl]
    rw [toNat_sub_eq (ffNat ▸ Nat.min_le_left _ _), ffNat]
    omega
  obtain ⟨u, free, sameSp, cu⟩ : ∃ t, (if ff > 0 then PortfolioHeader.set_capital p (H.capital - ff) else pure ()) s =
      .ok () t ∧ t.stackSp = s.stackSp ∧ Ctx s0 t d m p lp D M { H with capital := H.capital - ff } L := by
    by_cases hp : ff > 0
    · rw [ite_eq_left hp]
      exact ctx_set_PortfolioHeader_capital f c _
    · rw [ite_eq_right hp]
      exact ⟨s, rfl, rfl, by simpa only [u64_eq_zero_of_not_pos hp, UInt64.sub_zero] using c⟩
  obtain ⟨v, lock, sameSp', cv⟩ : ∃ t, (if fl > 0 then do
        Leg.set_lockedMm lp (L.lockedMm - fl)
        let _ ← PortfolioHeader.sub_totalLockedMm p fl
        pure ()
      else pure ()) u = .ok () t ∧ t.stackSp = u.stackSp ∧
      Ctx s0 t d m p lp D M (feeHeader H fee) (feeLeg H L fee) := by
    by_cases hp : fl > 0
    · rw [ite_eq_left hp]
      obtain ⟨w, set, sp1, cw⟩ := ctx_set_Leg_lockedMm f cu (L.lockedMm - fl)
      obtain ⟨_, t, sub, sp2, ct⟩ := ctx_sub_PortfolioHeader_totalLockedMm f cw fl flLe
      exact ⟨t, bind_step set (bind_step sub rfl), sp2.trans sp1, ct⟩
    · rw [ite_eq_right hp]
      exact ⟨u, rfl, rfl, by simpa only [feeHeader, feeLeg, UInt64.sub_zero,
        show fee - TypedLiqPhases.feeFreeOf fee H.capital = 0 from u64_eq_zero_of_not_pos hp] using cu⟩
  obtain ⟨_, w, sub1, sp1, cw⟩ := feeDex_sub f cv Dex.totalCapitalOff (by decide) (by decide) fee
    (show _ ≤ (Dex.read v d).totalCapital.toNat from cv.rd.symm ▸ capital) fun r t h =>
      let ⟨rd, _, _, _, wr⟩ := Dex.read_after_sub_totalCapital _ _ _ _ _ _ f.vd h
      ⟨cv.rd ▸ rd, wr⟩
  obtain ⟨_, t, sub2, sp2, ct⟩ := feeDex_sub f cw Dex.vaultBalanceOff (by decide) (by decide) fee
    (show _ ≤ (Dex.read w d).vaultBalance.toNat from cw.rd.symm ▸ vault) fun r t h =>
      let ⟨rd, _, _, _, wr⟩ := Dex.read_after_sub_vaultBalance _ _ _ _ _ _ f.vd h
      ⟨by simpa only [TypedLiqPhases.feeDex, cw.rd] using rd, wr⟩
  exact ⟨t, bind_step free (bind_step lock (bind_step sub1 (bind_step sub2 rfl))),
    (sp2.trans sp1).trans (sameSp'.trans sameSp), ct⟩
/-- Exact accounting frame, independent of whether either conditional collateral debit is zero. -/
theorem feeAccounting_frame {d m p lp cap lock fee : Ptr} {s t : SvmState}
    (f : Frame d m p lp) (run : feeAccounting d p lp cap lock fee s = .ok () t) :
    t.stackSp = s.stackSp ∧ memEqOutside t.mem s.mem (FeeAccountingFootprint d p lp) := by
  have nT := AbstractGovernanceSpecs.field_fits (off := PflOff.totalLockedMm) (n := 8) f.vp (by decide)
  have nD := AbstractGovernanceSpecs.field_fits (off := DexOff.totalCapital) (n := 8) f.vd (by decide)
  have nV := AbstractGovernanceSpecs.field_fits (off := DexOff.vaultBalance) (n := 8) f.vd (by decide)
  have w : WritesWithin (FeeAccountingFootprint d p lp) (feeAccounting d p lp cap lock fee) :=
    WritesWithin.bind (WritesWithin.ite _
      (fun _ => WritesWithin.weaken (fun _ h => Or.inl h) (PortfolioHeader.set_capital_writesWithin_field p _ f.vp))
      (fun _ => WritesWithin.pure _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.ite _
      (fun _ => WritesWithin.bind
        (WritesWithin.weaken (fun _ h => Or.inr (Or.inl h)) (Leg.set_lockedMm_writesWithin_field lp _ f.vl))
        fun _ => WritesWithin.bind
          (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inl h)))
            (WritesWithin.subU64At p PflOff.totalLockedMm _ _ nT)) fun _ => WritesWithin.pure _ _)
      (fun _ => WritesWithin.pure _ _)) fun _ =>
    WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      (WritesWithin.subU64At d DexOff.totalCapital _ _ nD)) fun _ =>
    WritesWithin.bind (WritesWithin.weaken (fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h))))
      (WritesWithin.subU64At d DexOff.vaultBalance _ _ nV)) fun _ => WritesWithin.pure _ _
  refine ⟨?_, w s () t run⟩
  unfold feeAccounting at run
  svm_symexec +split run
  all_goals
    have := hstack.1
    have := hstack.2
    u64_arith
/-- Data-level preconditions for the executed PDA-signed fee transfer. -/
structure FeeTransferResources (s : SvmState) (tp src mint dst seed : Ptr) (fee : UInt64) (dec bump : UInt8) :
    Prop where
  inputs : ConstructiveAuto.TransferInputsGeneral s tp src mint dst src fee dec
  (room : StackRoom s 449) (seedSpan : WireAuto.CpiBufAuto.inAccMem seed 32)
  callerLength : s.callerProgramId.length = 32
  pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s seed) bump) s.callerProgramId =
    pubkeyToBytes (accKey s src)
  (offCurve : ConcreteIsOffCurvePda (accKey s src)) (tokenLow : ACC_MEM_LO.toNat ≤ tp.toNat)
  (sourceLow : ACC_MEM_LO.toNat ≤ src.toNat) (destLow : ACC_MEM_LO.toNat ≤ dst.toNat)
/-- The signed fee transfer consumes exactly 448 stack bytes and writes only the two SPL balances. -/
theorem feeTransfer_exists {s : SvmState} {tp src mint dst seed fee : Ptr} {dec bump : UInt8}
    (r : FeeTransferResources s tp src mint dst seed fee dec bump) :
    ∃ t, CPI.tokenTransferCheckedSigned tp src mint dst src fee dec TAG_DEX_VAULT seed bump s = .ok () t ∧
      t.stackSp = s.stackSp - 448 ∧ ConstructiveAuto.TransferPost src dst fee s t := by
  obtain ⟨t, run, post⟩ := ConstructiveAuto.tokenTransferCheckedSigned_exec_ok_general
    r.inputs r.room r.seedSpan r.callerLength r.pda r.offCurve
  have tf := r.inputs.tokenSpan.2
  have sf := r.inputs.sourceSpan.2
  have df := r.inputs.destSpan.2
  have rm := r.room.1
  exact ⟨t, run, (LeanSVM.Verify.SplTokenSpecs.tokenTransferCheckedSigned_general_frame
    (defaultCpiHandler_satisfies_cpiPolicyAgave (bytesToPubkey s.callerProgramId))
    r.inputs.handler (by omega) r.room.2 r.tokenLow (by omega) r.inputs.tokenKey
    ⟨r.sourceLow, by
      rw [r.inputs.sourceSize]
      change src.toNat + 88 + 165 < 2 ^ 64
      omega⟩
    ⟨r.destLow, by
      rw [r.inputs.destSize]
      change dst.toNat + 88 + 165 < 2 ^ 64
      omega⟩ run).1, post⟩
/-- The extracted accounting prefix is definitionally the runtime positive-fee branch. -/
theorem feeBlock_eq_positive (d p lp cap lock fee tp src mint dst seed : Ptr) (positive : fee > 0) :
    TypedLiqPhases.liqFeeBlock d p lp cap lock fee tp src mint dst seed = (do
      feeAccounting d p lp cap lock fee
      let dec ← Dex.get_decimals d
      let bump ← Dex.get_vaultBump d
      CPI.tokenTransferCheckedSigned tp src mint dst src fee dec TAG_DEX_VAULT seed bump) := by
  unfold TypedLiqPhases.liqFeeBlock feeAccounting TypedLiqPhases.feeFreeOf
  rw [ite_eq_left positive]
  by_cases hf : (if fee < cap then fee else cap) > 0
  all_goals by_cases hl : fee - (if fee < cap then fee else cap) > 0
  all_goals simp only [hf, hl, ↓reduceIte, bind_assoc, pure_bind]
private theorem feeBalance_noWrap (a : Ptr) (span : inAccMem a 253) :
    (AccountView.dataPtr a + 64).toNat + 8 ≤ 2 ^ 64 := by
  have endBound := span.2
  change (a + 88 + 64).toNat + 8 ≤ 2 ^ 64
  rw [UInt64.toNat_add, UInt64.toNat_add]
  change ((a.toNat + 88) % 2 ^ 64 + 64) % 2 ^ 64 + 8 ≤ 2 ^ 64
  omega
section
/- Shared premises of the fee block theorems. `positive` is omitted from the all-fee theorem. -/
variable {d m p lp : Ptr} (f : Frame d m p lp) {s : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
  (c : Ctx s s d m p lp D M H L) (fee tp src mint dst seed : Ptr) (positive : fee > 0)
  (avail : fee.toNat ≤ H.capital.toNat + L.lockedMm.toNat) (locked : L.lockedMm.toNat ≤ H.totalLockedMm.toNat)
  (capital : fee.toNat ≤ D.totalCapital.toNat) (vault : fee.toNat ≤ D.vaultBalance.toNat)
  (ready : ∀ u, feeAccounting d p lp H.capital L.lockedMm fee s = .ok () u →
    FeeTransferResources u tp src mint dst seed fee D.decimals D.vaultBump)
  (sourceFrame : Avoids (AccountView.dataPtr src + 64) 8 (FeeAccountingFootprint d p lp))
  (destFrame : Avoids (AccountView.dataPtr dst + 64) 8 (FeeAccountingFootprint d p lp))
  (dexDisj : Avoids d Dex.size (ConstructiveAuto.transferBalanceWrites src dst))
  (mktDisj : Avoids m Market.size (ConstructiveAuto.transferBalanceWrites src dst))
  (hdrDisj : Avoids p PortfolioHeader.size (ConstructiveAuto.transferBalanceWrites src dst))
  (legDisj : Avoids lp Leg.size (ConstructiveAuto.transferBalanceWrites src dst))
include f c positive avail locked capital vault ready sourceFrame destFrame dexDisj mktDisj hdrDisj legDisj
/-- Constructive positive-fee execution with the actual five accounting words and two SPL words.
The transfer premise supplies SPL account data and PDA facts, never an execution assumption. -/
theorem feeBlock_spec :
    ∃ u t, TypedLiqPhases.liqFeeBlock d p lp H.capital L.lockedMm fee tp src mint dst seed s = .ok () t ∧
      Ctx s u d m p lp (TypedLiqPhases.feeDex D fee) M (feeHeader H fee) (feeLeg H L fee) ∧
      Dex.read t d = TypedLiqPhases.feeDex D fee ∧ Market.read t m = M ∧
      PortfolioHeader.read t p = feeHeader H fee ∧ Leg.read t lp = feeLeg H L fee ∧
      t.stackSp = s.stackSp - 448 ∧
      splBalance t src = splBalance s src - fee ∧ splBalance t dst = splBalance s dst + fee ∧
      MemStackOr s t (LiquidationFeeFootprint d p lp src dst) := by
  obtain ⟨u, accounting, sameSp, cu⟩ := feeAccounting_exists f c fee avail locked capital vault
  have res := ready u accounting
  obtain ⟨t, transfer, stack, post⟩ := feeTransfer_exists res
  have mem := (feeAccounting_frame f accounting).2
  have memPrefix : MemStackOr s u (LiquidationFeeFootprint d p lp src dst) := fun x hx =>
    mem x fun h => hx <| Or.inr <| by
      unfold LiquidationFeeFootprint at *
      rcases h with h | h | h | h | h
      all_goals simp only [h, true_or, or_true]
  refine ⟨u, t, ?_, cu, (Dex.read_eq_of_memStackOr f.vd post.memory dexDisj).trans cu.rd,
    (Market.read_eq_of_memStackOr f.vm post.memory mktDisj).trans cu.rm,
    (PortfolioHeader.read_eq_of_memStackOr f.vp post.memory hdrDisj).trans cu.rh,
    (Leg.read_eq_of_memStackOr f.vl post.memory legDisj).trans cu.rl, sameSp ▸ stack,
    post.sourceBalance.trans (congrArg (· - fee) (readU64_eq_of_mem_eq_outside
      (feeBalance_noWrap src res.inputs.sourceSpan) mem sourceFrame)),
    post.destBalance.trans (congrArg (· + fee) (readU64_eq_of_mem_eq_outside
      (feeBalance_noWrap dst res.inputs.destSpan) mem destFrame)),
    memPrefix.trans_same (post.memory.weaken fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))⟩
  rw [feeBlock_eq_positive d p lp H.capital L.lockedMm fee tp src mint dst seed positive]
  exact bind_step accounting (bind_step (fieldRun Dex.decimals cu.rd)
    (bind_step (fieldRun Dex.vaultBump cu.rd) transfer))
omit positive in
/-- Zero and positive fees share exact readback, SPL balances, and the actual stack cost.
The returned context starts at the post-CPI state, so it allows the two SPL balance writes. -/
theorem feeBlock_all_fees :
    ∃ t, TypedLiqPhases.liqFeeBlock d p lp H.capital L.lockedMm fee tp src mint dst seed s = .ok () t ∧
      Ctx t t d m p lp (TypedLiqPhases.feeDex D fee) M (feeHeader H fee) (feeLeg H L fee) ∧
      t.stackSp = s.stackSp - (if fee > 0 then 448 else 0) ∧
      splBalance t src = splBalance s src - fee ∧ splBalance t dst = splBalance s dst + fee ∧
      MemStackOr s t (LiquidationFeeFootprint d p lp src dst) := by
  by_cases positive : fee > 0
  · obtain ⟨u, t, run, cu, rd, rm, rh, rl, stack, source, dest, mem⟩ := feeBlock_spec f c fee tp src mint dst seed
      positive avail locked capital vault ready sourceFrame destFrame dexDisj mktDisj hdrDisj legDisj
    exact ⟨t, run, ⟨rd, rm, rh, rl, MemStackOr.refl _ _⟩,
      by simpa only [positive, ↓reduceIte] using stack, source, dest, mem⟩
  · obtain rfl := u64_eq_zero_of_not_pos positive
    have ff : TypedLiqPhases.feeFreeOf 0 H.capital = 0 := AbstractLiqMultiCoverA.minU_zero_left H.capital
    exact ⟨s, liqFeeBlock_zero d p lp H.capital L.lockedMm tp src mint dst seed s,
      by simpa only [TypedLiqPhases.feeDex, feeHeader, feeLeg, ff, UInt64.sub_zero, UInt64.sub_self] using c,
      by simp only [positive, ↓reduceIte, UInt64.sub_zero],
      (UInt64.sub_zero _).symm, (UInt64.add_zero _).symm, MemStackOr.refl _ _⟩
end
/-- The insolvent branch uses the same market, portfolio, and selected target as the breach bundle. -/
theorem multiLeg_mode0_common_target {input : Ptr} {s : SvmState}
    (h : MultiLegMode0Conditions input s)
    (bundle : MultiLegBreachLiqBundle h.sIn (AccountView.dataPtr h.victim) h.i h.M h.H h.L) :
    0 < legShortfallNat h.H h.L h.M ∧
      ∃ t, Core.dispatch input s = .ok () t ∧
        (Leg.read t (legPtrAt (AccountView.dataPtr h.victim) h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
        (PortfolioHeader.read t (AccountView.dataPtr h.victim)).totalMm.toNat < h.H.totalMm.toNat ∧
        activeLegCount t (AccountView.dataPtr h.victim) <
          activeLegCount h.sIn (AccountView.dataPtr h.victim) := by
  have breach := (bundle_target_breach bundle).2.2
  have covers := h.lossCoversMm
  obtain ⟨t, -, dispatch, count, bound, countDrop, -, -, -, mm, -, raw, -⟩ := multiLeg_mode0_constructive h
  refine ⟨?_, t, dispatch, raw, mm, by omega⟩
  unfold legShortfallNat
  omega
end Percolator.Verify.AbstractLiqMultiFinalC
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalC."
