import Percolator.Verify.AbstractVaultDustSettleGeom
import Percolator.Verify.AbstractExactVaultSpecModel

/-! # Exact Vault Spec: Receipt Burn Records Shared By Op 3 And Op 9 (Issue #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecWithdrawCommit
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractExactVaultSpecAlgebra (inDirty_cons inDirty_nil)
open Percolator.Verify.AbstractVaultDustSettleGeom

/-- Receipt after `accruePvReceipt`: active share-slots accrued up to `slot`. -/
def accrueRec (r : ReceiptRec) (slot : UInt64) : ReceiptRec :=
  { r with
    cumShareSlots := PercolatorVault.satAdd64 r.cumShareSlots
      (satMul64 (if r.shares ≥ r.pendingWithdrawShares then r.shares - r.pendingWithdrawShares else 0)
        (if slot > r.lastAccrualSlot then slot - r.lastAccrualSlot else 0))
    lastAccrualSlot := slot }

/-- Receipt after `pvCommitExitQueue`: a drained request is cleared, a partial one is consumed pro rata. -/
def queueRec (r : ReceiptRec) (burn : UInt64) : ReceiptRec :=
  if r.pendingWithdrawShares > 0 then
    if burn ≥ r.pendingWithdrawShares then
      { r with pendingWithdrawShares := 0, withdrawRequestSlot := 0, withdrawUnlockSlot := 0, exitCapPayout := 0 }
    else
      { r with
        pendingWithdrawShares := r.pendingWithdrawShares - burn
        exitCapPayout := r.exitCapPayout -
          UInt64.ofNat (burn.toNat * r.exitCapPayout.toNat / r.pendingWithdrawShares.toNat) }
  else r

/-- The tombstone left by a full burn: every word zero, magic `MAGIC_CLOSED`. -/
def closedRec : ReceiptRec :=
  ⟨MAGIC_CLOSED, Pubkey.zero, Pubkey.zero, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- Receipt after `pvApplyWithdrawReceipt` leaving `rem` shares. -/
def applyRec (r : ReceiptRec) (rem burn : UInt64) : ReceiptRec :=
  if rem = 0 then closedRec
  else queueRec { r with shares := rem, minShares := if r.minShares ≤ rem then r.minShares else rem } burn

theorem accrue_exact {r slot : UInt64} {s t : SvmState} (valid : SpanValid r PvRecOff.size)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : accruePvReceipt r slot s = .ok () t) :
    ReceiptRec.read t r = accrueRec (ReceiptRec.read s r) slot ∧
      MemStackOr s t (inSpan r PvRecOff.size) ∧ MathSpecs.StackStep s t 0 := by
  unfold accruePvReceipt at h
  svm_symexec h
  refine ⟨?_, by svm_frame_close, hstack⟩
  simp only [ReceiptRec.read, accrueRec, ReceiptRec.mk.injEq]
  and_intros
  all_goals svm_pres_close

theorem queue_exact {r burn : UInt64} {s t : SvmState} (valid : SpanValid r PvRecOff.size)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : pvCommitExitQueue r burn s = .ok () t) :
    ReceiptRec.read t r = queueRec (ReceiptRec.read s r) burn ∧
      MemStackOr s t (inSpan r PvRecOff.size) ∧ MathSpecs.StackStep s t 8 := by
  unfold pvCommitExitQueue at h
  svm_symexec +split h
  · refine ⟨?_, by svm_frame_close, hstack.mono (by omega)⟩
    simp only [ReceiptRec.read, queueRec, hc, hc_1, ↓reduceIte, ReceiptRec.mk.injEq]
    and_intros
    all_goals svm_pres_close
  · refine ⟨?_, by svm_frame_close, hstack⟩
    simp only [ReceiptRec.read, queueRec, hc, hc_1, ↓reduceIte, ReceiptRec.mk.injEq]
    rw [← hmulDiv_2, UInt64.ofNat_toNat]
    and_intros
    all_goals svm_pres_close
  · subst hpost
    refine ⟨?_, MemStackOr.refl _ _, MathSpecs.StackStep.refl _ _⟩
    simp only [ReceiptRec.read, queueRec, hc, ↓reduceIte]

/-- Kit candidate: a `MemStackOr` frame whose footprint inside a valid span lies in the dirty fields. -/
theorem kept_of_stackOr {s t : SvmState} {base len : Ptr} {dirty : List (Nat × Nat)} {W : Ptr → Prop}
    (F : MemStackOr s t W) (valid : SpanValid base len)
    (sub : ∀ x, inSpan base len x → W x → InDirty base dirty x) : Kept s t base len dirty :=
  ⟨valid, fun x hx out => F x fun bad => bad.elim (fun low => by
    have := valid.1
    unfold inSpan at hx
    omega) fun w => out (sub x hx w)⟩

/-- A full burn leaves the tombstone record. -/
theorem close_exact {receipt owner : AccountView} {burn : UInt64} {s t : SvmState}
    (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88) (disjoint : spansDisjoint receipt 240 owner 88)
    (h : pvApplyWithdrawReceipt receipt owner 0 burn s = .ok () t) :
    ReceiptRec.read t (dataPtr receipt) = closedRec := by
  have data : SpanValid (dataPtr receipt) PvRecOff.size := rspan.subspan (off := 88) (subSz := 152) (by decide)
  unfold pvApplyWithdrawReceipt at h
  simp only [beq_self_eq_true, ite_true] at h
  obtain ⟨_, z, zeroRun, h⟩ := (bind_ok_iff ..).mp h
  have cleared := (zeroWords_span data (by decide) zeroRun).1
  svm_symexec h
  have F : MemStackOr z t (fun x => inSpan (dataPtr receipt + PvRecOff.magic) 4 x ∨
      inSpan (owner + ABI.accLamportsOffset) 8 x ∨ inSpan (receipt + ABI.accLamportsOffset) 8 x) := by
    svm_frame_close
  have K : Kept z t (dataPtr receipt) PvRecOff.size [(0, 4)] := kept_of_stackOr F data fun x hx w => by
    have n0 := (data.field_noWrap (off := PvRecOff.magic) (w := 4) (by decide)).1
    have n1 := (ospan.field_noWrap (off := ABI.accLamportsOffset) (w := 8) (by decide)).1
    have n2 := (rspan.field_noWrap (off := ABI.accLamportsOffset) (w := 8) (by decide)).1
    have n3 := (rspan.field_noWrap (off := 88) (w := 152) (by decide)).1
    refine (inDirty_cons _ _ _ _).mpr (Or.inl ?_)
    unfold inSpan at hx w
    unfold spansDisjoint at disjoint
    rw [n0, n1, n2] at w
    change (dataPtr receipt).toNat = receipt.toNat + 88 at n3
    change _ ∧ _ < _ + 152 at hx
    change _ + 240 ≤ _ ∨ _ + 88 ≤ _ at disjoint
    change (_ + 0 ≤ _ ∧ _ < _ + 0 + 4) ∨ (_ + 72 ≤ _ ∧ _ < _ + 72 + 8) ∨ (_ + 72 ≤ _ ∧ _ < _ + 72 + 8) at w
    omega
  simp only [closedRec, ReceiptRec.read, ReceiptRec.mk.injEq]
  exact ⟨by svm_pres_close,
    (K.readKey (off := PvRecOff.vault) (by decide) (by decide)).trans
      (readPubkey_zero_of_span (off := PvRecOff.vault) data (by decide) cleared),
    (K.readKey (off := PvRecOff.owner) (by decide) (by decide)).trans
      (readPubkey_zero_of_span (off := PvRecOff.owner) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.shares) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.shares) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.lastDepositSlot) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.lastDepositSlot) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.pendingWithdrawShares) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.pendingWithdrawShares) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.withdrawUnlockSlot) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.withdrawUnlockSlot) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.startSlot) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.startSlot) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.withdrawRequestSlot) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.withdrawRequestSlot) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.exitCapPayout) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.exitCapPayout) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.minShares) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.minShares) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.cumShareSlots) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.cumShareSlots) data (by decide) cleared),
    (K.readU64 (off := PvRecOff.lastAccrualSlot) (by decide) (by decide)).trans
      (readU64_zero_of_span (off := PvRecOff.lastAccrualSlot) data (by decide) cleared)⟩

theorem apply_exact {receipt owner : AccountView} {rem burn : UInt64} {s t : SvmState}
    (rspan : SpanValid receipt 240) (ospan : SpanValid owner 88) (disjoint : spansDisjoint receipt 240 owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : pvApplyWithdrawReceipt receipt owner rem burn s = .ok () t) :
    ReceiptRec.read t (dataPtr receipt) = applyRec (ReceiptRec.read s (dataPtr receipt)) rem burn := by
  have data : SpanValid (dataPtr receipt) PvRecOff.size := rspan.subspan (off := 88) (subSz := 152) (by decide)
  by_cases zero : rem = 0
  · subst zero
    rw [close_exact rspan ospan disjoint h]
    simp only [applyRec, ↓reduceIte]
  · unfold pvApplyWithdrawReceipt at h
    simp only [beq_iff_eq, zero, ite_false] at h
    svm_symexec h
    have s1 := hstack.1
    have s2 := hstack.2
    rw [(queue_exact data (by omega) (by omega) h).1]
    simp only [applyRec, zero, ↓reduceIte]
    congr 1
    simp only [ReceiptRec.read, ReceiptRec.mk.injEq]
    and_intros
    all_goals svm_pres_close

/-- The burn stage both withdrawals run between the payout computation and the Core CPI. -/
def burnStage (a : SettleAccs) (slot burn curSh totSh : UInt64) : SolanaM Unit := do
  accruePvReceipt (dataPtr a.receipt) slot
  storeU64 (dataPtr a.vault) PvOff.totalShares (totSh - burn)
  pvApplyWithdrawReceipt a.receipt a.owner (curSh - burn) burn

/-- A step writing only the stack and `SettleFoot` dirties one vault word, `totalShares`. -/
theorem foot_vault {a : SettleAccs} (G : SettleGeom a) {s t : SvmState} (F : MemStackOr s t (SettleFoot a)) :
    Kept s t (dataPtr a.vault) PvOff.size [(152, 8)] := kept_of_stackOr F G.vspan fun x hx w => by
  have nat := (G.vspan.field_noWrap (off := PvOff.totalShares) (w := 8) (by decide)).1
  have vr := G.vr
  have vo := G.vo
  refine (inDirty_cons _ _ _ _).mpr (Or.inl ?_)
  unfold SettleFoot inSpan at w
  unfold inSpan at hx
  unfold spansDisjoint at vr vo
  rw [nat] at w
  change _ + 304 ≤ _ ∨ _ + 240 ≤ _ at vr
  change _ + 304 ≤ _ ∨ _ + 88 ≤ _ at vo
  change _ ∧ _ < _ + 304 at hx
  change (_ + 152 ≤ _ ∧ _ < _ + 152 + 8) ∨ (_ ∧ _ < _ + 240) ∨ (_ ∧ _ < _ + 88) at w
  omega

/-- **Burn stage, record form**: the receipt becomes `applyRec (accrueRec r slot) (curSh - burn) burn`, the
    vault keeps every byte except `totalShares`, which becomes `totSh - burn`. -/
theorem burnStage_exact {a : SettleAccs} {slot burn curSh totSh : UInt64} {s t : SvmState} (G : SettleGeom a)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : burnStage a slot burn curSh totSh s = .ok () t) :
    ReceiptRec.read t (dataPtr a.receipt) =
      applyRec (accrueRec (ReceiptRec.read s (dataPtr a.receipt)) slot) (curSh - burn) burn ∧
    Kept s t (dataPtr a.vault) PvOff.size [(152, 8)] ∧
    t.readU64 (dataPtr a.vault + PvOff.totalShares) = totSh - burn ∧
    MemStackOr s t (SettleFoot a) ∧ MathSpecs.StackStep s t 8 := by
  have vr := G.vrData
  have nat := G.rdataNat
  have r2 := G.rspan.2
  unfold burnStage at h
  obtain ⟨_, sA, hAcc, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rec1, f1, st1⟩ := accrue_exact G.rdata hi hAcc
  have a1 := st1.1
  have a2 := st1.2
  svm_symexec h
  have b1 := hstack.1
  have b2 := hstack.2
  have fS : MemStackOr sA sA₁ (inSpan (dataPtr a.vault + PvOff.totalShares) 8) := by svm_frame_close
  have appF := AbstractVaultQueueNiWithdrawAux.applyWithdraw_frame G.rspan G.ospan G.ro (by omega) (by omega) h
  have appS := (AbstractVaultWithdrawExists.app_pl _ _ _ _ _ _ _ (by omega) h).2
  have c1 := appS.1
  have c2 := appS.2
  have foot : MemStackOr s t (SettleFoot a) :=
    ((f1.weaken fun x w => Or.inr (Or.inl (by
      unfold inSpan at w ⊢
      rw [nat] at w
      change _ ∧ _ < _ + 88 + 152 at w
      change _ ∧ _ < _ + 240
      omega))).trans_same (fS.weaken fun _ => Or.inl)).trans_same (appF.weaken fun _ => Or.inr)
  have same : ReceiptRec.read sA₁ (dataPtr a.receipt) = ReceiptRec.read sA (dataPtr a.receipt) :=
    ReceiptRec.read_same (kept_of_stackOr fS G.rdata fun x hx w => by
      have n := (G.vspan.field_noWrap (off := PvOff.totalShares) (w := 8) (by decide)).1
      unfold inSpan at hx w
      unfold spansDisjoint at vr
      rw [n] at w
      change _ + 304 ≤ _ ∨ _ + 152 ≤ _ at vr
      change _ ∧ _ < _ + 152 at hx
      change _ + 152 ≤ _ ∧ _ < _ + 152 + 8 at w
      omega)
  refine ⟨?_, foot_vault G foot, ?_, foot, ⟨by omega, by omega⟩⟩
  · rw [apply_exact G.rspan G.ospan G.ro (by omega) (by omega) h, same, rec1]
  · have vo := G.vo
    have vr' := G.vr
    unfold spansDisjoint at vo vr'
    change _ + 304 ≤ _ ∨ _ + 240 ≤ _ at vr'
    change _ + 304 ≤ _ ∨ _ + 88 ≤ _ at vo
    exact (keepWord appF G.vspan (by decide) (fun x lo up w => by
      unfold inSpan at w
      change _ + 152 ≤ _ at lo
      change _ < _ + 152 + 8 at up
      change (_ ∧ _ < _ + 240) ∨ (_ ∧ _ < _ + 88) at w
      omega)).trans (by svm_pres_close)

end Percolator.Verify.AbstractExactVaultSpecWithdrawCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecWithdrawCommit."
