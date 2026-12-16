import Percolator.Verify.TypedVaultQueueCpiTakeoverAuth
import Percolator.Verify.TypedVaultQueueCpiTransfer
import LeanSVM.Verify.Hygiene

/-!
Slot-binding and geometry lemmas (`expectedCpiInfos_bind`, `expectedCpiInfos_inj_of_nodup`,
`takeover_slot7_geom`) for Op 4 (`handleVaultTakeoverLiquidate`) CPI wire proofs.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverWire

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.TypedVaultQueueCpiBind
open Percolator.Verify.TypedVaultQueueCpiTakeoverAuthHelpers
open Percolator.Verify.TypedVaultQueueCpiTransfer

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
  refine ⟨hMiLen, by rw [hData]
                     omega, by rw [hOwn]
                               omega, by omega,
    by rw [hLam, hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hOwn, hLam]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       exact Or.inr (by omega),
    by rw [hOwn, hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hLam]
       unfold spansDisjoint
       rw [hLam] at hL8
       exact Or.inr (by omega),
    by rw [hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    fun info hIn hNe => ?_⟩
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
  refine ⟨by rw [hKData, hData]
             unfold spansDisjoint
             rcases hDisj with h | h
             · exact Or.inl (by omega)
             · exact Or.inr (by omega),
    by rw [hKOwn, hData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKLam, hData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hData]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hKData, hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKOwn, hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKLam, hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hOwn]
       unfold spansDisjoint
       exact Or.inl (by omega),
    by rw [hKData]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKOwn]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by rw [hKLam]
       unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by unfold spansDisjoint
       rcases hDisj with h | h
       · exact Or.inl (by omega)
       · exact Or.inr (by omega),
    by unfold spansDisjoint
       exact Or.inl (by omega)⟩

theorem sysInvokeSignedC_meta {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {u t : SvmState}
    (hRun : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen u = .ok 0 t) :
    t.cpiHandler = u.cpiHandler ∧ t.callerSlotPrivileges = u.callerSlotPrivileges := by
  unfold sysInvokeSignedC at hRun
  dsimp only at hRun
  split at hRun
  · cases hRun
  · split at hRun
    · cases hRun
    · split at hRun
      · cases hRun
      · split at hRun
        · cases hRun
        · split at hRun
          · cases hRun
          · split at hRun
            · cases hRun
            · split at hRun
              · cases hRun
              · cases hRun
                exact ⟨rfl, rfl⟩

end Percolator.Verify.TypedVaultQueueCpiTakeoverWire

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverWire."
