import Percolator.Verify.AbstractSameSlotPoolVaultDepCfg
import Percolator.Verify.AbstractVaultAmmRewards

/-!
Pure handler-body split and initialization/prefix/apply/table field readbacks
for `PercolatorVault` Op 2 (`DepositVault`) in Issue #138.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultDepHelper

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerOps
open Percolator.Verify.AbstractShareLedgerVault Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultDeposit Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractSameSlotPoolTypes
open Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

theorem dep_body_split {a : DepositAccounts} {amount : UInt64} {magic : UInt32}
    {s t : SvmState} (run : depositBody a amount magic s = .ok () t) :
    ∃ initialized preState priced written staged minOut slot nav minted total accs,
      depositInit a magic s = .ok () initialized ∧
      depositPrefix a amount initialized = .ok (minOut, slot, nav) preState ∧
      depositPricing a.vault.dataPtr amount (preState.readU64 (a.vault.dataPtr + PvOff.totalShares))
        nav preState = .ok (minted, total) priced ∧
      pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total
        priced = .ok () written ∧
      depTable a written = .ok accs staged ∧
      cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0 staged =
        .ok () t := by
  have grouped : (do
    depositInit a magic
    let (minOut, slot, nav) ← depositPrefix a amount
    let total ← loadU64 a.vault.dataPtr PvOff.totalShares
    let (minted, total') ← depositPricing a.vault.dataPtr amount total nav
    SolanaM.require (minted >= minOut) VErr.minSharesNotMet
    pvApplyDepositReceipt a.receipt.dataPtr a.vault.dataPtr (magic != 0) slot amount minted total'
    let accs ← depTable a
    cpiVaultTransfer7 a.percProg accs IxOp.depositCollateral amount 0 0 0 0 0) s = .ok () t := by
    simpa only [depositBody, depositInit, depositPrefix, depositPricing, depTable,
      bind_assoc, deposit_bind_ite, pure_bind] using run
  obtain ⟨⟨⟩, initialized, init, run1⟩ := (bind_ok_iff ..).mp grouped
  obtain ⟨⟨minOut, slot, nav⟩, preState, pre, run2⟩ := (bind_ok_iff ..).mp run1
  dsimp only at run2
  rw [Percolator.Verify.AbstractVaultWithdrawCpi.bind_loadU64_eq] at run2
  obtain ⟨⟨minted, total⟩, priced, price, run3⟩ := (bind_ok_iff ..).mp run2
  dsimp only at run3
  svm_symexec run3
  obtain ⟨⟨⟩, written, write, run4⟩ := (bind_ok_iff ..).mp run3
  obtain ⟨accs, staged, table, cpi⟩ := (bind_ok_iff ..).mp run4
  exact ⟨initialized, preState, priced, written, staged, minOut, slot, nav, minted, total, accs,
    init, pre, price, write, table, cpi⟩

theorem dep_init_extra {a : DepositAccounts} {s t : SvmState}
    (poolSpan : SpanValid a.vault.dataPtr PvOff.size)
    (recSpan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (separate : spansDisjoint a.vault.dataPtr PvOff.size a.receipt.dataPtr PvRecOff.size)
    (poolKey : SpanValid a.vault.keyPtr 32) (ownerKey : SpanValid a.depositor.keyPtr 32)
    (poolKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.vault.keyPtr 32)
    (ownerKeySep : spansDisjoint a.receipt.dataPtr PvRecOff.size a.depositor.keyPtr 32)
    (run : depositInit a (s.readU32 (a.receipt.dataPtr + PvRecOff.magic)) s = .ok () t) :
    MemStackOr s t (inSpan a.receipt.dataPtr PvRecOff.size) ∧
      t.stackSp = s.stackSp ∧ t.slot = s.slot ∧ DepCfg s t ∧
      t.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) =
        (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)) ∧
      t.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot) =
        (if s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == 0 then 0
          else s.readU64 (a.receipt.dataPtr + PvRecOff.withdrawUnlockSlot)) ∧
      (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ≠ 0 → t = s) := by
  have base := deposit_initialize_frame poolSpan recSpan separate poolKey ownerKey poolKeySep
    ownerKeySep run
  unfold depositInit at run
  split at run
  · rename_i fresh
    svm_symexec run
    have zero := zeroWords_span recSpan (by decide) (by assumption)
    have unlZero := readU64_zero_of_span recSpan (off := PvRecOff.withdrawUnlockSlot)
      (by decide) zero.1
    have hmeta : t.slot = s.slot ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
      have zm := zeroWords_slot_linked _ _ _ hzero
      cases hcopy_1
      cases hcopy
      subst hs₂
      exact zm
    refine ⟨base.1, base.2.1, hmeta.1, ⟨base.2.2.2.2.2.2, hmeta.2⟩, base.2.2.2.1, ?_,
      fun hne => (hne (beq_iff_eq.mp fresh)).elim⟩
    simp only [fresh, ite_true]
    rw [← unlZero]
    svm_pres_close
  · rename_i existing
    svm_symexec run
    subst hpost
    exact ⟨base.1, rfl, rfl, ⟨rfl, rfl⟩, base.2.2.2.1,
      by simp only [existing, Bool.false_eq_true, ite_false], fun _ => rfl⟩

private theorem dep_nav_full_step {β : Type} {f : (UInt64 × UInt64) → SolanaM β} {r : β}
    {data ctx slot : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 192 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (ctxEq : ctx = s.stackSp)
    (run : (loadFreshPvNav data pfl perc ctx slot 1 >>= f) s = .ok r t) :
    ∃ q u, loadFreshPvNav data pfl perc ctx slot 1 s = .ok q u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 192 ∧
      DepCfg s u ∧ u.readU64 (ctx + 16) = s.readU64 (ctx + 16) ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := vault_nav_stack room hi head
  refine ⟨q, u, head, effect.1, effect.2, dep_nav_cfg head, ?_, tail⟩
  have limit : STACK_MEM_HI.toNat + 24 < 2 ^ 64 := by decide
  have h16 : (16 : UInt64).toNat = 16 := rfl
  subst ctxEq
  have hadd := u64_add_toNat_noWrap (a := s.stackSp) (b := 16) (by omega)
  exact effect.1.readU64_preserved (by omega) (by omega) (fun _ _ hit => hit)

private theorem dep_spot_full_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {data ctx : UInt64} {pfl perc : AccountView} {s t : SvmState}
    (room : 2080 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (count : (s.readU64 (ctx + 16)).toNat ≤ 255)
    (run : (pvCheckDepositSpotAligned data pfl perc ctx false >>= f) s = .ok r t) :
    ∃ u, pvCheckDepositSpotAligned data pfl perc ctx false s = .ok () u ∧
      SymExec.SymFrame (fun _ => False) s u ∧ MathSpecs.StackStep s u 2080 ∧
      DepCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have effect := deposit_spot_stack room hi count head
  exact ⟨u, head, effect.1, effect.2, dep_spot_cfg (by omega) head, tail⟩

theorem dep_prefix_spec {a : DepositAccounts} {amount minOut slot nav : UInt64}
    {s t : SvmState} (room : MathSpecs.StackRoom s 2400) (bound : a.n.toNat ≤ 255)
    (enough : 10 ≤ a.n.toNat) (run : depositPrefix a amount s = .ok (minOut, slot, nav) t) :
    slot = s.slot ∧ SymExec.SymFrame (fun _ => False) s t ∧
      MathSpecs.StackStep s t 2400 ∧ DepCfg s t := by
  obtain ⟨lo, hi⟩ := room
  unfold depositPrefix at run
  obtain ⟨optional, u, head, run⟩ := (bind_ok_iff ..).mp run
  have pureOp : PureM (OracleAmmMatcher.ammOptIxU64 a.ix 17 9) := by
    unfold OracleAmmMatcher.ammOptIxU64
    exact SvmPeel.PureOp.pureM
  rw [pureOp s optional u head] at run
  unfold PercolatorVault.getClockSlot at run
  svm_symexec +split run using [deposit_count_step, dep_nav_full_step, dep_spot_full_step]
  all_goals try first | assumption | rfl | omega
  all_goals try (solve | simp_all only [writeU64_stackSp, SymExec.withStackSp])
  all_goals try (solve |
    rw [hloadFreshPvNav_2, show s₆.readU64 (ctx + 16) = count from by svm_pres_close]
    exact hpvDepositMktCount)
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hret
    have hSlot : s₂.readU64 (a_1 + 0) = s.slot := by
      rcases hclock_1 with ⟨-, h1, -⟩ | ⟨-, -, -, -, h, -⟩
      · exact absurd (h1.symm.trans hreq) (by decide)
      · rw [u64_add_0, h, hs₁]
        rfl
    refine ⟨hSlot, by svm_pres_close, PeelFrameAuto.StackStep.mono hstack (by decide), ?_⟩
    have clock := dep_clock_cfg hclock
    have startCfg : DepCfg s s₆ := by
      simpa only [DepCfg, hs₆, hs₅, hs₄, hs₃, hs₁, SymExec.withStackSp,
        writeU64_cpiHandler, dep_write64_linked] using clock
    exact ⟨hpvCheckDepositSpotAligned_1.1.trans (hloadFreshPvNav_1.1.trans startCfg.1),
      hpvCheckDepositSpotAligned_1.2.trans (hloadFreshPvNav_1.2.trans startCfg.2)⟩

theorem dep_apply_extra {rData vData : Ptr} {existing : Bool}
    {curSlot amount minted total : UInt64} {s t : SvmState}
    (recSpan : SpanValid rData PvRecOff.size) (poolSpan : SpanValid vData PvOff.size)
    (separate : spansDisjoint rData PvRecOff.size vData PvOff.size)
    (run : pvApplyDepositReceipt rData vData existing curSlot amount minted total s = .ok () t) :
    MemStackOr s t (fun x => inSpan rData PvRecOff.size x ∨ inSpan vData PvOff.size x) ∧
      t.stackSp = s.stackSp ∧ DepCfg s t ∧
      t.readU64 (vData + PvOff.lockupSlots) = s.readU64 (vData + PvOff.lockupSlots) ∧
      t.readU64 (vData + PvOff.withdrawDelaySlots) = s.readU64 (vData + PvOff.withdrawDelaySlots) ∧
      t.readU64 (rData + PvRecOff.pendingWithdrawShares) =
        s.readU64 (rData + PvRecOff.pendingWithdrawShares) ∧
      t.readU64 (rData + PvRecOff.withdrawUnlockSlot) =
        s.readU64 (rData + PvRecOff.withdrawUnlockSlot) ∧
      t.readU64 (rData + PvRecOff.lastDepositSlot) = curSlot ∧
      readPubkey t (rData + PvRecOff.owner) = readPubkey s (rData + PvRecOff.owner) := by
  have eff := compiled_pv_applyDeposit_effects recSpan poolSpan separate run
  have base := deposit_apply_fields recSpan poolSpan separate run
  unfold pvApplyDepositReceipt at run
  svm_symexec +split run using [accruePvReceipt]
  all_goals
    refine ⟨base.1, ?_, ⟨?_, ?_⟩, by svm_pres_close, by svm_pres_close, base.2.2.2.1,
      by svm_pres_close, eff.2.2.1, by svm_pres_close⟩
    all_goals first | rfl | svm_pres_close

end Percolator.Verify.AbstractSameSlotPoolVaultDepHelper

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultDepHelper."
