import Percolator.Verify.AbstractVaultLpWithdrawPre
import Percolator.Verify.AbstractVaultQueueLiveWdMid

/-!
Helper lemmas for `pvWithdrawPreCpi_bounds`: `pvApplyWithdrawReceipt` stack step and
`pvWB1Pre` pro-rata payout bound.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpWithdrawPreAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultLpWithdrawPre

theorem applyWithdraw_stackStep {receipt owner : AccountView} {rem burn : UInt64}
    {s t : SvmState} (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyWithdrawReceipt receipt owner rem burn s = .ok () t) :
    MathSpecs.StackStep s t 8 := by
  unfold pvApplyWithdrawReceipt pvCommitExitQueue at run
  have hRm : MathSpecs.StackRoom s 8 := ⟨room, hi⟩
  svm_symexec +split run
  all_goals exact hstack.mono (by decide)

private theorem queued_rule {rData delay burn live slot payout : UInt64} {s t : SvmState}
    (hRm : MathSpecs.StackRoom s 16)
    (run : pvQueuedPayout rData delay burn live slot s = .ok payout t) :
    SymFrame (fun _ => False) s t ∧ MathSpecs.StackStep s t 16 ∧ t.cpiHandler = s.cpiHandler ∧
    payout.toNat ≤ live.toNat :=
  have h := AbstractVaultQueueLiveWdMid.pvQueuedPayout_exact hRm.1 hRm.2 run
  ⟨h.1, h.2.1, h.2.2.1.1, h.2.2.2.1⟩

theorem pvWB1Pre_bounds {a a' : AbstractVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {slot cap mk nm payout mk' nm' : UInt64} {s uB2 : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvWB1Pre a ix slot cap mk nm s = .ok (a', payout, mk', nm') uB2) :
    a' = a ∧ mk' = mk ∧ nm' = nm ∧
    ∃ (u : SvmState),
      let burn := s.readU64 (ix.ptr + 1)
      let cur := s.readU64 (a.receipt.dataPtr + PvRecOff.shares)
      let tot := s.readU64 (a.vault.dataPtr + PvOff.totalShares)
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 24 ∧
      0 < burn.toNat ∧ burn.toNat ≤ cur.toNat ∧ cur.toNat ≤ tot.toNat ∧
      DEAD_PV_SHARES.toNat ≤ tot.toNat - burn.toNat ∧
      payout.toNat ≤ burn.toNat * cap.toNat / tot.toNat ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) = tot - burn ∧
      u.cpiHandler = s.cpiHandler ∧
      pvApplyWithdrawReceipt a.receipt a.owner (cur - burn) burn u = .ok () uB2 := by
  unfold pvWB1Pre accruePvReceipt at run
  have hRm : MathSpecs.StackRoom s 32 := ⟨room, hi⟩
  svm_symexec +split run using [queued_rule]
  all_goals
    obtain ⟨_, sApp, hApp, hPure⟩ := (bind_ok_iff ..).mp run
    obtain ⟨hRes, hEqU⟩ := (pure_ok_iff ..).mp hPure
    cases hRes
    subst hEqU
    have hBT := UInt64.le_iff_toNat_le.mp (UInt64.le_trans hreq.1.1.2 hreq.1.2)
    refine ⟨rfl, rfl, rfl, _, ?_, hstack.mono (by decide), UInt64.lt_iff_toNat_lt.mp hreq.1.1.1,
      UInt64.le_iff_toNat_le.mp hreq.1.1.2, UInt64.le_iff_toNat_le.mp hreq.1.2,
      u64_sub_toNat_noWrap hBT ▸ UInt64.le_iff_toNat_le.mp hreq.2, ?_, ?_, ?_, hApp⟩
    · svm_frame_close
    · first
      | exact hmulDiv_2 ▸ hpvQueuedPayout_2
      | exact Nat.le_trans hpvQueuedPayout_2 (Nat.zero_le _)
    · svm_pres_close
  · simp_all only [writeU64_cpiHandler]
  · rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ hmulDiv with hE | hE
    all_goals simp_all only [writeU64_cpiHandler]

#print axioms applyWithdraw_stackStep
#print axioms pvWB1Pre_bounds

end Percolator.Verify.AbstractVaultLpWithdrawPreAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpWithdrawPreAux."
