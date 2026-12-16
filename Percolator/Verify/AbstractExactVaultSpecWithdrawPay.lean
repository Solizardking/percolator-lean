import Percolator.Verify.AbstractExactVaultSpecWithdrawTail
import Percolator.Verify.AbstractVaultWithdrawPricing

/-! # Exact Vault Spec: Op 3 Payout And Burn From The Spot-Aligned State (Issue #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecWithdrawPay
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractVaultDustSettleGeom
open Percolator.Verify.AbstractExactVaultSpecWithdrawCommit Percolator.Verify.AbstractExactVaultSpecWithdrawTail
open Percolator.Verify.AbstractVaultWithdrawPricing
open Percolator.Verify.AbstractVaultWithdrawExists (hwB1 hwB1b hwB2 hwCpi)

theorem queued_exact {rd delay burn live slot payout tot cap : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : pvQueuedPayout rd delay burn live slot s = .ok payout t) :
    payout = (Quote.mk burn tot cap (s.readU64 (rd + PvRecOff.pendingWithdrawShares))
      (s.readU64 (rd + PvRecOff.exitCapPayout)) delay).limit live ∧
    (delay > 0 → s.readU64 (rd + PvRecOff.pendingWithdrawShares) > 0 ∧
      burn ≤ s.readU64 (rd + PvRecOff.pendingWithdrawShares) ∧
      s.readU64 (rd + PvRecOff.withdrawUnlockSlot) ≤ slot) ∧
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 := by
  unfold pvQueuedPayout at h
  split at h
  · rename_i dpos
    unfold pvExitCapLimit at h
    svm_symexec h
    have e : capLimit = prorate burn (s.readU64 (rd + PvRecOff.exitCapPayout))
        (s.readU64 (rd + PvRecOff.pendingWithdrawShares)) := by
      unfold prorate MathSpecs.floorMulDiv
      rw [← hmulDiv_2, UInt64.ofNat_toNat]
    refine ⟨?_, fun _ => ⟨hreq, hreq_1, hreq_2⟩, hframe.to_memStackOr hi, hstack⟩
    have nz : (delay == 0) = false := beq_eq_false_iff_ne.mpr (UInt64.pos_iff_ne_zero.mp dpos)
    rw [hret, e]
    simp only [Quote.limit, nz, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rename_i dz
    svm_symexec h
    subst hpost
    refine ⟨?_, fun p => absurd p dz, MemStackOr.refl _ _, MathSpecs.StackStep.refl _ _⟩
    rw [hret]
    have z : delay = 0 := UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos dz)
    simp only [Quote.limit, z, beq_self_eq_true, ↓reduceIte]

/-- `hwB1b` (queue gate, burn stage, payment run) from `sA`, a stack-only step after `s0`: the payout handed
    to the payment run is the `Quote.limit` of the `s0` words, and the pre-CPI state `sPost` is in record form. -/
theorem b1b_after {a : SettleAccs} {slot burn curSh totSh cap live mk nm : UInt64} {s0 sA t : SvmState}
    (G : SettleGeom a) (fr0 : MemStackOr s0 sA (fun _ => False)) (st0 : MathSpecs.StackStep s0 sA 8)
    (room : 24 ≤ s0.stackSp.toNat) (hi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : hwB1b a slot burn curSh totSh live mk nm sA = .ok () t) :
    (s0.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
      s0.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0 ∧
      burn ≤ s0.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) ∧
      s0.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ slot) ∧
    ∃ sPost, hwCpi a ((Quote.mk burn totSh cap (s0.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
        (s0.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout))
        (s0.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots))).limit live) mk nm sPost = .ok () t ∧
      ReceiptRec.read sPost (dataPtr a.receipt) =
        applyRec (accrueRec (ReceiptRec.read s0 (dataPtr a.receipt)) slot) (curSh - burn) burn ∧
      Kept s0 sPost (dataPtr a.vault) PvOff.size [(152, 8)] ∧
      sPost.readU64 (dataPtr a.vault + PvOff.totalShares) = totSh - burn ∧
      MemStackOr s0 sPost (SettleFoot a) ∧ MathSpecs.StackStep s0 sPost 24 := by
  have a1 := st0.1
  have a2 := st0.2
  unfold hwB1b hwB2 at h
  svm_symexec h
  obtain ⟨payout, sB, hQ, h⟩ := (bind_ok_iff ..).mp h
  have h' : (burnStage a slot burn curSh totSh >>= fun _ => hwCpi a payout mk nm) sB = .ok () t := by
    simpa only [burnStage, bind_assoc] using h
  obtain ⟨_, sPost, hB, hC⟩ := (bind_ok_iff ..).mp h'
  obtain ⟨pay, guards, capF, stB⟩ := queued_exact (tot := totSh) (cap := cap) (by omega) (by omega) hQ
  have b1 := stB.1
  have b2 := stB.2
  have eD := keepWord (off := PvOff.withdrawDelaySlots) fr0 G.vspan (by decide) (fun _ _ _ w => w)
  have eP := keepWord (off := PvRecOff.pendingWithdrawShares) fr0 G.rdata (by decide) (fun _ _ _ w => w)
  have eC := keepWord (off := PvRecOff.exitCapPayout) fr0 G.rdata (by decide) (fun _ _ _ w => w)
  have eU := keepWord (off := PvRecOff.withdrawUnlockSlot) fr0 G.rdata (by decide) (fun _ _ _ w => w)
  rw [eD, eP, eC] at pay
  rw [eD, eP, eU] at guards
  subst pay
  exact ⟨guards, sPost, hC, burn_records G (fr0.trans_same capF) ⟨by omega, by omega⟩ room hi hB⟩

/-- The Op 3 quote read off a state: burn, `totalShares`, credited capital, queued request, exit cap, delay. -/
def quoteAt (a : SettleAccs) (burn cap : UInt64) (x : SvmState) : Quote :=
  ⟨burn, x.readU64 (dataPtr a.vault + PvOff.totalShares), cap,
    x.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares),
    x.readU64 (dataPtr a.receipt + PvRecOff.exitCapPayout),
    x.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots)⟩

/-- **Op 3 from the spot-aligned state**: guards, the exact payout `Quote.payout` handed to the payment run
    `hwCpi`, and the records of the pre-CPI state `sPost`, all in `aligned` words. -/
theorem b1_records {a : SettleAccs} {ix : LeanSVM.ByteSlice} {slot cap mk nm : UInt64} {aligned t : SvmState}
    (G : SettleGeom a) (room : 24 ≤ aligned.stackSp.toNat) (hi : aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : hwB1 a ix slot cap mk nm aligned = .ok () t) :
    let burn := aligned.readU64 (ix.ptr + 1)
    let curSh := aligned.readU64 (dataPtr a.receipt + PvRecOff.shares)
    let totSh := aligned.readU64 (dataPtr a.vault + PvOff.totalShares)
    (0 < burn ∧ burn ≤ curSh ∧ curSh ≤ totSh ∧ DEAD_PV_SHARES ≤ totSh - burn) ∧
    (aligned.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 →
      aligned.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0 ∧
      burn ≤ aligned.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) ∧
      aligned.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ slot) ∧
    ∃ sPost, hwCpi a (quoteAt a burn cap aligned).payout mk nm sPost = .ok () t ∧
      ReceiptRec.read sPost (dataPtr a.receipt) =
        applyRec (accrueRec (ReceiptRec.read aligned (dataPtr a.receipt)) slot) (curSh - burn) burn ∧
      Kept aligned sPost (dataPtr a.vault) PvOff.size [(152, 8)] ∧
      sPost.readU64 (dataPtr a.vault + PvOff.totalShares) = totSh - burn ∧
      MemStackOr aligned sPost (SettleFoot a) ∧ MathSpecs.StackStep aligned sPost 24 := by
  unfold hwB1 at h
  svm_symexec +split h
  · have live : (0 : UInt64) = (quoteAt a (aligned.readU64 (ix.ptr + 1)) cap aligned).live := by
      subst hc
      simp only [quoteAt, Quote.live, prorate, MathSpecs.floorMulDiv, UInt64.toNat_zero, Nat.mul_zero, Nat.zero_div]
      rfl
    obtain ⟨g, sPost, hC, rest⟩ := b1b_after (cap := cap) G (fun _ _ => rfl) (MathSpecs.StackStep.refl _ _) room hi
      (live ▸ h)
    exact ⟨⟨hreq.1.1.1, hreq.1.1.2, hreq.1.2, hreq.2⟩, g, sPost, hC, rest⟩
  · have live : livePayout = (quoteAt a (aligned.readU64 (ix.ptr + 1)) cap aligned).live := by
      simp only [quoteAt, Quote.live, prorate, MathSpecs.floorMulDiv]
      rw [← hmulDiv_2, UInt64.ofNat_toNat]
    subst live
    obtain ⟨g, sPost, hC, rest⟩ := b1b_after (cap := cap) G (hframe.to_memStackOr hi) hstack room hi h
    exact ⟨⟨hreq.1.1.1, hreq.1.1.2, hreq.1.2, hreq.2⟩, g, sPost, hC, rest⟩

end Percolator.Verify.AbstractExactVaultSpecWithdrawPay

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecWithdrawPay."
