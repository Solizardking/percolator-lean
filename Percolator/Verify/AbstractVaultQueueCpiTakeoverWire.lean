import Percolator.Verify.AbstractVaultQueueCpiTakeoverAuth
import Percolator.Verify.AbstractVaultQueueCpiTransfer
import LeanSVM.Verify.Hygiene

/-!
Slot-binding and geometry lemmas (`expectedCpiInfos_bind`, `expectedCpiInfos_inj_of_nodup`,
`takeover_slot7_geom`) for Op 4 (`handleVaultTakeoverLiquidate`) CPI wire proofs.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueCpiTakeoverWire

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractVaultQueueCpiBind
open Percolator.Verify.AbstractVaultQueueCpiTakeoverAuthHelpers
open Percolator.Verify.AbstractVaultQueueCpiTransfer

theorem takeover_slot7_geom {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {mem : UInt64 → UInt8} {inv : CpiInvocation} {mi : CpiAccountInfo} {i9 : ι}
    (hBindAll : ∀ info ∈ inv.infos, ∃ k, L.Binds info k ∧ info.dataLen.toNat ≤ L.origLen k)
    (hInj : ∀ a ∈ inv.infos, ∀ b ∈ inv.infos, ∀ k, L.Binds a k → L.Binds b k → a = b)
    (hMiMem : mi ∈ inv.infos) (hMiBind : L.Binds mi i9) (hMiLen : mi.dataLen = PflOff.size) :
    TakeoverSlot7Geom mem inv mi := by
  have hMiBind' := hMiBind
  obtain ⟨_, hOwn, hLam, hData, hInfEnd⟩ := hMiBind
  have hF9 := L.fits i9
  have hL9 := L.lamportsPtr_toNat i9
  have hO9 := L.ownerPtr_toNat i9
  have hD9 := L.dataPtr_toNat i9
  have hA9 := L.above i9
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMiLe : mi.dataLen.toNat ≤ L.origLen i9 := by
    obtain ⟨k, hBk, hLe⟩ := hBindAll mi hMiMem
    have hEq : k = i9 := by
      by_cases h : k = i9
      · exact h
      · have hd := L.disjoint k i9 h
        have hDk := L.dataPtr_toNat k
        have hEqN := congrArg UInt64.toNat (hBk.2.2.2.1.symm.trans hData)
        have hFk := L.fits k
        omega
    exact hEq ▸ hLe
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hL8 : (mi.lamportsPtr + 8).toNat = (L.slotPtr i9).toNat + 80 := by
    rw [hLam, u64_add_toNat_noWrap (by omega), h8]
    omega
  have hOwnN := congrArg UInt64.toNat hOwn
  have hLamN := congrArg UInt64.toNat hLam
  have hDataN := congrArg UInt64.toNat hData
  refine ⟨hMiLen, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun info hIn hNe => ?_⟩
  iterate 7
    unfold spansDisjoint
    omega
  obtain ⟨k, hBk, hLe⟩ := hBindAll info hIn
  have hNeK : k ≠ i9 := fun hEq => hNe (hInj info hIn mi hMiMem i9 (hEq ▸ hBk) hMiBind')
  obtain ⟨_, hKOwn, hKLam, hKData, hKInfEnd⟩ := hBk
  have hDisj := L.disjoint k i9 hNeK
  have hFk := L.fits k
  have hLk := L.lamportsPtr_toNat k
  have hOk := L.ownerPtr_toNat k
  have hDk := L.dataPtr_toNat k
  have hKL8 : (info.lamportsPtr + 8).toNat = (L.slotPtr k).toNat + 80 := by
    rw [hKLam, u64_add_toNat_noWrap (by omega), h8]
    omega
  have hKOwnN := congrArg UInt64.toNat hKOwn
  have hKLamN := congrArg UInt64.toNat hKLam
  have hKDataN := congrArg UInt64.toNat hKData
  unfold spansDisjoint
  omega

theorem sysInvokeSignedC_meta {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {u t : SvmState}
    (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0 t) :
    t.cpiHandler = u.cpiHandler ∧ t.callerSlotPrivileges = u.callerSlotPrivileges := by
  unfold sysInvokeSignedC at hRun
  dsimp only at hRun
  repeat' first | cases hRun | split at hRun
  exact ⟨rfl, rfl⟩

end Percolator.Verify.AbstractVaultQueueCpiTakeoverWire

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiTakeoverWire."
