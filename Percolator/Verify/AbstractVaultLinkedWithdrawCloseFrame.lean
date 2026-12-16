import Percolator.Verify.AbstractSameSlotPoolVaultWdSteps
import LeanSVM.Verify.Hygiene

/-!
Byte frame of the receipt close in `PercolatorVault` Op 3 (Issue #176).

`close_frame`: a full burn (`pvApplyWithdrawReceipt receipt owner 0 burn`) writes only the stack, the receipt
data and the two lamport words of the receipt and the owner. It is the zero branch of the private
`AbstractSameSlotPoolVaultWdSteps.wd_receipt_frame`, restated so that the linked Core replay can keep every
other header byte of the owner account.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawCloseFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault

theorem close_frame {receipt owner : AccountView} {burn : UInt64} {s t : SvmState}
    (rspan : SpanValid receipt 240) (_ : 8 ≤ s.stackSp.toNat) (_ : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : pvApplyWithdrawReceipt receipt owner 0 burn s = .ok () t) :
    MemStackOr s t (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨
      inSpan (receipt + ABI.accLamportsOffset) 8 x ∨ inSpan (owner + ABI.accLamportsOffset) 8 x) := by
  have data : SpanValid receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
  unfold pvApplyWithdrawReceipt at run
  simp only [beq_self_eq_true, ↓reduceIte] at run
  obtain ⟨_, z, zeroRun, run⟩ := (bind_ok_iff ..).mp run
  have effect := LeanSVM.CPI.zeroWords_exact receipt.dataPtr 0 (PvRecOff.size >>> 3) s z (by
    have bound := data.2
    change receipt.dataPtr.toNat + 0 + 19 * 8 < 2 ^ 64
    change receipt.dataPtr.toNat + 152 < 2 ^ 64 at bound
    omega) zeroRun
  have zeroFrame : MemStackOr s z (inSpan receipt.dataPtr PvRecOff.size) := fun x out =>
    effect.2.2 x (by
      have avoids : ¬ inSpan receipt.dataPtr PvRecOff.size x := fun hit => out (Or.inr hit)
      change ¬ (receipt.dataPtr.toNat ≤ x.toNat ∧ x.toNat < receipt.dataPtr.toNat + 152) at avoids
      change x.toNat < receipt.dataPtr.toNat + 0 ∨ receipt.dataPtr.toNat + 0 + 19 * 8 ≤ x.toNat
      omega)
  have hlow : STACK_MEM_HI.toNat ≤ receipt.dataPtr.toNat := Nat.le_trans rspan.1 (by
    have := rspan.2
    change receipt.toNat ≤ receipt.dataPtr.toNat
    change receipt.toNat + 240 < 2 ^ 64 at this
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by
      change receipt.toNat + 88 < 2 ^ 64
      omega)]
    omega)
  svm_symexec run
  have tailFrame : MemStackOr z t (fun x => inSpan receipt.dataPtr PvRecOff.size x ∨
      inSpan (receipt + ABI.accLamportsOffset) 8 x ∨
      inSpan (owner + ABI.accLamportsOffset) 8 x) := by svm_frame_close
  exact (zeroFrame.weaken (fun _ => Or.inl)).trans_same tailFrame

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawCloseFrame."
end Percolator.Verify.AbstractVaultLinkedWithdrawCloseFrame
