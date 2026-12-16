import Percolator.Verify.AbstractGovToIncPack

/-!
# Target Account Writability & Size Extraction for `ApplyGovProposal` (`actionKind ∈ {0, 1}`)

Proves `applyGov_target_wrt_and_size`: when `handleApplyGovProposal` succeeds with
`actionKind ∈ {0, 1}`, slot 3 (`target`) is writable (`metaIsWritable`) and has exact size
`IncentiveTarget.size` (`144`).
-/

namespace Percolator.Verify.AbstractGovIncApplyTgt

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.AbstractGovToIncDefs

/-- For `actionKind ∈ {0, 1}`, a successful `handleApplyGovProposal` guarantees slot 3 (`target`)
    is writable (`metaIsWritable`) and has exact size `IncentiveTarget.size` (`144`). -/
theorem applyGov_target_wrt_and_size {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (h1lt : 1 < metas.length) (h3lt : 3 < metas.length)
    (hnd3 : ((txAccSpecs c metas sg)[3]'((txAccSpecs_length c metas sg).symm ▸ h3lt)).isDup = false)
    (hApply : handleApplyGovProposal ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost)
    (hKind01 : (GovProposal.read (serializeTx c metas sg ix pid)
        (AccountView.dataPtr (slotOf c metas sg 1))).actionKind = 0 ∨
      (GovProposal.read (serializeTx c metas sg ix pid)
        (AccountView.dataPtr (slotOf c metas sg 1))).actionKind = 1) :
    metaIsWritable metas (metas[3]'h3lt).key = true ∧
    (c.acctOrEmpty (metas[3]'h3lt).key).data.size = IncentiveTarget.size.toNat := by
  have hInfo3 := serializeTx_slot_info c metas sg ix pid hB h3lt hnd3
  have hLo3 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 3).toNat := hInfo3.1
  have h0lt : 0 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have hLo : 249 ≤ (serializeTx c metas sg ix pid).stackSp.toNat :=
    show 249 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleApplyGovProposal applyDeadlineSlot checkRec checkSized checkPdaKey
    AccountView.requireNonDup at hApply
  simp only [bind_assoc] at hApply
  svm_symexec hApply
  obtain ⟨-, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  rw [ha0] at hcursor
  have ha1 : prop = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : applied = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have ha3 : target = slotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hcursor_2
  subst ha3
  have hSp1Lo : 145 ≤ s₁.stackSp.toNat := by
    have := hstack.1
    have hD : 249 ≤ STACK_MEM_HI.toNat := by decide
    omega
  have hSp1Hi : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hstack.2
    omega
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_7
  have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_10
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + AppliedProposal.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz2 ▸ hInfo2.2.1
  have hHi3 : (slotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
  have hFrOf : ∀ {sM : SvmState},
      SymExec.SymFrame (fun x =>
        (((SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.magicOff) 4 x ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.appliedOff) 1 x) ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.cfgOff) 32 x) ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.proposalKeyOff) 32 x) ∨
          SymExec.WSpan (AccountView.dataPtr (slotOf c metas sg 2) + AppliedProposal.proposalIdOff) 8 x)
        (serializeTx c metas sg ix pid) sM →
      sM.readU8 (slotOf c metas sg 3 + ABI.accIsWritableOffset) =
        (serializeTx c metas sg ix pid).readU8 (slotOf c metas sg 3 + ABI.accIsWritableOffset) ∧
      sM.readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) =
        (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg 3 + ABI.accDataLenOffset) := by
    intro sM hFrM
    have hMem : ∀ x : UInt64,
        (slotOf c metas sg 3).toNat ≤ x.toNat → x.toNat < (slotOf c metas sg 3).toNat + 88 →
        sM.mem x = (serializeTx c metas sg ix pid).mem x := fun x hx1 hx2 => by
      refine hFrM.mem x fun hBad => ?_
      rcases hBad with hSt | hW
      · have hStLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have hSp0 : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
        rw [hSp0] at hSt
        omega
      · have hIn2 : inSpan (AccountView.dataPtr (slotOf c metas sg 2)) AppliedProposal.size x := by
          rcases hW with (((w | w) | w) | w) | w
          all_goals exact field_wspan_in_data (sz := AppliedProposal.size) hHi2 (by decide) w
        have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
        unfold inSpan at hIn2
        rw [hPD2] at hIn2
        have hSp := serializeTx_nonDup_disj_slots c metas sg ix pid hB h3lt h2lt (by decide) hnd3 hnd2
        dsimp only [slotOf] at hIn2 hx1 hx2 hHi2 ⊢
        rcases hSp with hL | hR
        all_goals omega
    refine ⟨?_, ?_⟩
    · have hOff : (slotOf c metas sg 3 + ABI.accIsWritableOffset).toNat = (slotOf c metas sg 3).toNat + 2 := by
        have : ABI.accIsWritableOffset.toNat = 2 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      exact hMem _ (by omega) (by omega)
    · have hOff : (slotOf c metas sg 3 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 3).toNat + 80 := by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [u64_add_toNat_noWrap (by omega), this]
      exact slot_u64_eq_of_mem_agree (by omega) fun x hx1 hx2 => hMem x (by omega) (by omega)
  have hK : (serializeTx c metas sg ix pid).readU8
      (AccountView.dataPtr (slotOf c metas sg 1) + GovProposal.actionKindOff) =
      (GovProposal.read (serializeTx c metas sg ix pid)
        (AccountView.dataPtr (slotOf c metas sg 1))).actionKind := rfl
  split at hApply
  · svm_symexec hApply
    obtain ⟨hWrEq, hLenEq⟩ := hFrOf hframe
    unfold applyAddTarget checkSized AccountView.requireNonDup at hApply
    simp only [bind_assoc] at hApply
    svm_symexec hApply
    rw [hWrEq] at hreq_23
    rw [hLenEq] at hreq_25
    exact ⟨hInfo3.2.2.2.2.2.2.2.2.1.mp hreq_23, slot_size_of_read hB h3lt hnd3 hreq_25⟩
  · rename_i hNe0
    svm_symexec hApply
    obtain ⟨hWrEq, hLenEq⟩ := hFrOf hframe
    split at hApply
    · unfold applySetWeight checkRec AccountView.requireNonDup at hApply
      simp only [bind_assoc] at hApply
      svm_symexec hApply
      rw [hLenEq] at hreq_23
      rw [hWrEq] at hreq_25
      exact ⟨hInfo3.2.2.2.2.2.2.2.2.1.mp hreq_25, slot_size_of_read hB h3lt hnd3 hreq_23⟩
    · rename_i hNe1
      rcases hKind01 with h0 | h1
      · exact absurd (beq_iff_eq.mpr (hK.trans h0)) hNe0
      · exact absurd (beq_iff_eq.mpr (hK.trans h1)) hNe1

end Percolator.Verify.AbstractGovIncApplyTgt

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGovIncApplyTgt."
