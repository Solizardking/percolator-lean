import Percolator.Verify.AbstractIncClaimFrame
import Percolator.Verify.AbstractGovOpTailF
import Percolator.Verify.TypedGovAllocAllFrame
import Percolator.Verify.AbstractIncentivesSpecs

/-!
# Slot-Level Frame and Zero-Data Effects for Op 5 (`AllocRecord`)

Proves `allocRecord_slot_effects`: any successful execution of `handleAllocRecord` (for a program
other than the System program) preserves `SlotBody` of every non-duplicate slot `j ≠ 1`, requires
`slot 1`'s original account to carry no data, and leaves the first four data bytes of `slot 1` zero.
The System-program CPI tail is the Governance `allocTail`, so its frame is
`TypedGovAllocAllFrame.allocTail_slotBody_or_zero`.
-/

namespace Percolator.Verify.AbstractIncClaimAllocTail

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedGovSplTailHelpers
open Percolator.Verify.TypedGovAllocAllFrame

theorem allocRecord_slot_effects {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (hPidNeSys : pid ≠ systemProgId)
    (hOk : handleAllocRecord ACC_MEM_LO (serializeTx c metas sg ix pid) = .ok () sPost) :
    ∃ (h1lt : 1 < metas.length),
      ((txAccSpecs c metas sg)[1]'((txAccSpecs_length c metas sg).symm ▸ h1lt)).isDup = false ∧
      (c.acctOrEmpty (metas[1]'h1lt).key).data.size = 0 ∧
      (∀ j (hj : j < metas.length),
        ((txAccSpecs c metas sg)[j]'((txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false →
        j ≠ 1 →
        ∀ x, SlotBody (incSlotOf c metas sg j) (c.acctOrEmpty (metas[j]'hj).key).data.size x →
          sPost.mem x = (serializeTx c metas sg ix pid).mem x) ∧
      (∀ k, k < 4 → k < (sPost.readU64 (incSlotOf c metas sg 1 + ABI.accDataLenOffset)).toNat →
        sPost.mem (AccountView.dataPtr (incSlotOf c metas sg 1) + UInt64.ofNat k) = 0) := by
  unfold handleAllocRecord at hOk
  obtain ⟨⟨payer, record, sysProg, progId, size, lamports, buf⟩, mid, hPref, hTail⟩ := (bind_ok_iff ..).mp hOk
  have hMidHand : mid.cpiHandler = defaultCpiHandler :=
    cpiHandlerFree_preserves_cpiHandler (by
      unfold allocRecPrefix allocPrefix AccountView.requireNonDup
      cpi_free) hPref
  have hLo : 616 ≤ (serializeTx c metas sg ix pid).stackSp.toNat :=
    show 616 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix pid).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold allocRecPrefix allocPrefix AccountView.requireNonDup at hPref
  simp only [bind_assoc] at hPref
  svm_symexec hPref
  rcases v with ⟨n0, a0, ix0, pid0⟩
  rcases Prod.mk.inj hret with ⟨hPayer, hret⟩
  rcases Prod.mk.inj hret with ⟨hRec, hret⟩
  rcases Prod.mk.inj hret with ⟨hSys, hret⟩
  rcases Prod.mk.inj hret with ⟨hPidEq, hret⟩
  rcases Prod.mk.inj hret with ⟨hSzEq, hret⟩
  rcases Prod.mk.inj hret with ⟨hLampEq, hBufEq⟩
  subst hPayer hRec hSys hPidEq hLampEq hBufEq
  have hSzLe : size.toNat ≤ ABI.maxPermittedDataIncrease.toNat := by
    rw [hSzEq]
    split
    · decide
    · split
      · decide
      · split
        · decide
        · decide
  obtain ⟨hn, ha0, -, hPid⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := AbstractGovOpTailA.metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  subst ha0
  have ha1 : record = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : sysProg = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd1 := nonDup_of_mem_marker hB h1lt hreq_2
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_3
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hMidAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat →
      mid.mem x = (serializeTx c metas sg ix pid).mem x := fun x hx =>
    hframe.mem x fun hBad => hBad.elim (by
      have hSp : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
      rw [hSp]
      omega) False.elim
  have hInfo2 := serializeTx_slot_info c metas sg ix pid hB h2lt hnd2
  have hMidSys : accKey mid (incSlotOf c metas sg 2) = systemProgId := by
    have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
    have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hK8 : (AccountView.keyPtr (incSlotOf c metas sg 2)).toNat = (incSlotOf c metas sg 2).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
    exact (readPubkey_eq_of_memEqRange (by omega) fun x ⟨hx1, _⟩ => hMidAbv x (by omega)).trans hsysProg
  obtain ⟨hProgLo, hProgNW, hProgDisj⟩ := parseIxOnly_progId_disj hB hparse
  have hProgVal : readPubkey mid progId = pid :=
    (readPubkey_eq_of_memEqRange (Nat.le_of_lt hProgNW)
      fun x ⟨hx1, _⟩ => hMidAbv x (Nat.le_trans hProgLo hx1)).trans hPid
  have hAll := fun j (hj : j < metas.length) hndj =>
    allocTail_slotBody_or_zero (pid := pid) hB hPidNeSys hSzLe hj hndj hLen3 hnd0 hnd1 hnd2
      hMidAbv hMidHand (by
        have := hstack.1
        omega) (by
        have := hstack.2
        omega) hMidSys hProgLo hProgNW hProgVal
      (fun x h1 h2 => hProgDisj 0 h0lt hnd0 x h1 h2)
      (fun x h1 h2 => hProgDisj 1 h1lt hnd1 x h1 h2) hTail
  refine ⟨h1lt, hnd1, (hAll 1 h1lt hnd1).1, fun j hj hndj hjne1 x hx => ?_, (hAll 1 h1lt hnd1).2.2⟩
  have hHiJ : (incSlotOf c metas sg j).toNat + 88 + (c.acctOrEmpty (metas[j]'hj).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := (serializeTx_slot_info c metas sg ix pid hB hj hndj).2.1
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine (hAll j hj hndj).2.1 (Ne.symm hjne1) x (show TypedGovSafetyDefs.SlotBody (incSlotOf c metas sg j)
    (c.acctOrEmpty (metas[j]'hj).key).data.size x from ⟨?_, ?_, fun hIn => ?_⟩)
  · rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩
    all_goals omega
  · rcases hx with ⟨_, h2⟩ | ⟨_, h2⟩
    all_goals omega
  · unfold inSpan at hIn
    rw [u64_add_toNat_noWrap (by omega), h72] at hIn
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals omega

end Percolator.Verify.AbstractIncClaimAllocTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncClaimAllocTail."
