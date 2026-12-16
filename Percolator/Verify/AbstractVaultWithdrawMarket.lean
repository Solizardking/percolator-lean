import LeanSVM.Verify.SlotFrameAuto
import Percolator.Verify.AbstractVaultWithdrawExistsC
import Percolator.Verify.AbstractVaultWithdrawPricing

/-! The valuation step is indexed by its scratch consumption. A flat book
    needs only the context. An open book may also spend scratch in NAV and
    oracle authentication. Both paths return the same credited capital. -/

namespace Percolator.Verify.AbstractVaultWithdrawMarket
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault Percolator.Verify.AbstractVaultWithdrawExists

abbrev pending (a : Accs) := inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8

structure Markets (a : Accs) (n start count slot : UInt64) (budget : Nat) (s : SvmState) : Prop where
  countRun : pvDepositMktCount a.vault.dataPtr a.vaultPfl (n - 1) s = .ok count s
  startRun : (if n > 11 then a.percProg.nextCursor else pure 0) s = .ok start s
  limit : count ≤ MAX_LEGS
  cpi : (if s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) == 0 then n - 11 else count) = count
  bounds : n ≥ 11 + count
  check : ∀ w (ctx : Ptr), MemStackOr s w (fun _ => False) → Plain s w →
    ctx.toNat + 24 ≤ STACK_MEM_HI.toNat → w.stackSp = ctx →
    w.readU64 (ctx + 0) = start → w.readU64 (ctx + 8) = a.percProg.keyPtr →
    w.readU64 (ctx + 16) = count → StackRoom w (budget + 116) → w.stackSp.toNat % 8 = 0 →
    ∃ nav u v, loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 w = .ok (capOf a w, nav) u ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true u = .ok () v ∧
      MemStackOr w v (fun _ => False) ∧ Plain w v ∧ StackStep w v budget

/-- Stable under both the clock allocation and the single pending-share write. -/
def Ready (a : Accs) (n start count slot : UInt64) (budget : Nat) (s : SvmState) :=
  ∀ w, MemStackOr s w (pending a) → Plain s w → Markets a n start count slot budget w

theorem flat_spot_check {vData ctx : Ptr} {pfl perc : AccountView} {s : SvmState}
    (flat : s.readU64 (pfl.dataPtr + PflOff.totalIm) = 0) :
    pvCheckDepositSpotAligned vData pfl perc ctx true s = .ok () s := by
  simp only [pvCheckDepositSpotAligned, loadU64, rawLoadU64, Bind.bind, SolanaM.bind, flat,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]

theorem flat {a : Accs} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (lay : Lay a ix) (fresh : FreshHyp a s) (burn : B1Hyp a ix (capOf a s) s) :
    Ready a 11 0 0 s.slot 0 s := by
  intro w fw _
  have f := fresh.heap lay fw
  refine ⟨flat_count a 11 w f, rfl, by decide, ?_, by decide, ?_⟩
  · rw [f.flat]
    rfl
  intro t ctx ft _ _ _ _ _ _ _ _
  have facts := f.stk lay ft
  have keep := (fw.trans ft).weaken (w2 := Wall a) fun _ h => h.elim Or.inr False.elim
  exact ⟨_, t, t, fresh_flat _ _ _ _ _ _ t facts.k1 facts.k2 facts.k3 facts.k4 facts.inact
    (fit_wall a ix lay s t keep burn.fit), flat_spot_check facts.flat,
    MemStackOr.refl _ _, Plain.refl _, StackStep.refl _ _⟩

/-- The snapshot division is skipped for immediate exits. The receipt
    update may still divide when it partially consumes a queued request. -/
def QueueBudget (a : Accs) (s : SvmState) (bytes : Nat) :=
  bytes = 8 ∨ s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots) = 0

theorem QueueBudget.frame {a : Accs} {ix : LeanSVM.ByteSlice} {s w : SvmState} {bytes : Nat}
    (budget : QueueBudget a s bytes) (lay : Lay a ix) (fr : MemStackOr s w (pending a)) :
    QueueBudget a w bytes := by
  apply Or.imp_right _ budget
  rw [CpiBufAuto.readU64_outside_writes fr
    (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide))
    (SlotFrameAuto.av_same_sub lay.mV (by decide) (by decide) (by decide))]
  exact id

end Percolator.Verify.AbstractVaultWithdrawMarket

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawMarket."
