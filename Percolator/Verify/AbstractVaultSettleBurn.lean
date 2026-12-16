import Percolator.Verify.AbstractVaultSettleNav
import LeanSVM.Verify.Hygiene

/-!
# Vault Op 9 burn and receipt-update stages (Issue #198)

* `settle_b1_extra`: `stB1` from the spot-aligned state up to Op 3's `hwB2`. The burn is the whole queued
  request `pend`, the payout is EXACTLY `stPay` (live pro-rata value capped by the request-time
  `exitCapPayout`), and only `vault.totalShares`, the receipt accrual words and stack memory are written.
* `settle_b2_extra`: Op 3's `hwB2` (shared by Op 9) up to the payment run `hwCpi`, with the receipt effects
  of both branches (closed receipt, or partial burn keeping magic, vault and owner bindings).

Both stages are `Plain`: they change memory and the stack pointer only, never a configuration field.
-/

namespace Percolator.Verify.AbstractVaultSettleBurn

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.Verify.AbstractShareLedgerVaultWithdraw Percolator.Verify.AbstractShareLedgerVaultWithdrawCommit
open Percolator.Verify.AbstractVaultWithdrawExists (Accs hwB2 hwCpi Plain PlainM)
open Percolator.Verify.AbstractVaultSettleStage

/-- Live pro-rata value of `pend` shares: `floor(pend * cap / totSh)` as a `u64`, `0` on a zero-capital vault. -/
def stLive (cap pend totSh : UInt64) : UInt64 :=
  if cap = 0 then 0 else UInt64.ofNat (pend.toNat * cap.toNat / totSh.toNat)

/-- The exact Op 9 payout: the live pro-rata value capped by the request-time `exitCapPayout`. -/
def stPay (cap pend totSh exitCap : UInt64) : UInt64 :=
  if stLive cap pend totSh ≤ exitCap then stLive cap pend totSh else exitCap

/-- The exact payout never exceeds the live pro-rata value. -/
theorem stPay_le (cap pend totSh exitCap : UInt64) :
    (stPay cap pend totSh exitCap).toNat ≤ pend.toNat * cap.toNat / totSh.toNat := by
  have live : (stLive cap pend totSh).toNat ≤ pend.toNat * cap.toNat / totSh.toNat := by
    unfold stLive
    split
    · exact Nat.zero_le _
    · rw [UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
  unfold stPay
  split
  · exact live
  · exact Nat.le_trans (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp ‹_›))) live

private theorem exitCap_pl (r b l c : UInt64) : PlainM (pvExitCapLimit r b l c) 8 := by
  unfold pvExitCapLimit
  refine PlainM.bindc (PlainM.ofPure (PureM.loadU64 _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  refine PlainM.bindc (PlainM.ofPure (PureM.loadU64 _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  refine PlainM.bindc (PlainM.ofPure (PureM.require _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  refine PlainM.bindc (PlainM.ofPure (PureM.require _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  refine PlainM.bindc (PlainM.ofPure (PureM.require _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  refine PlainM.bindc (PlainM.ofPure (PureM.loadU64 _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  exact PlainM.bindc (PlainM.mulDiv _ _ _) (n2 := 0) (fun _ => PlainM.pure _) (by omega)

private theorem exitCap_exact {rData : Ptr} {burn live slot payout : UInt64} {s t : SvmState}
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hb : s.readU64 (rData + PvRecOff.pendingWithdrawShares) = burn)
    (h : pvExitCapLimit rData burn live slot s = .ok payout t) :
    payout = (if live ≤ s.readU64 (rData + PvRecOff.exitCapPayout) then live
      else s.readU64 (rData + PvRecOff.exitCapPayout)) ∧
    MemStackOr s t (fun _ => False) ∧ MathSpecs.StackStep s t 8 ∧ Plain s t := by
  have pl := (exitCap_pl _ _ _ _ s payout t room h).1
  unfold pvExitCapLimit at h
  svm_symexec h
  rw [hb] at hmulDiv_1 hmulDiv_2
  rw [Nat.mul_div_cancel_left _ hmulDiv_1] at hmulDiv_2
  rw [← UInt64.toNat_inj.mp hmulDiv_2]
  exact ⟨hret, hframe.to_memStackOr hi, hstack, pl⟩

/-- **Op 9 burn stage (Issue #198)**: see the module comment. `pend` is the queued request read at `s`. -/
theorem settle_b1_extra {a : Accs} {pend slot cap mk nm : UInt64} {s t : SvmState}
    (vspan : SpanValid a.vault.dataPtr PvOff.size)
    (rspan : SpanValid a.receipt.dataPtr PvRecOff.size)
    (room : 32 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPend : s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) = pend)
    (run : stB1 a pend slot cap mk nm s = .ok () t) :
    ∃ (payout : UInt64) (u : SvmState),
      MemStackOr s u (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
        inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x) ∧
      MathSpecs.StackStep s u 16 ∧
      pend ≤ s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ∧
      s.readU64 (a.receipt.dataPtr + PvRecOff.shares) ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) ∧
      DEAD_PV_SHARES ≤ s.readU64 (a.vault.dataPtr + PvOff.totalShares) - pend ∧
      u.readU64 (a.vault.dataPtr + PvOff.totalShares) = s.readU64 (a.vault.dataPtr + PvOff.totalShares) - pend ∧
      payout = stPay cap pend (s.readU64 (a.vault.dataPtr + PvOff.totalShares))
        (s.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout)) ∧
      hwB2 a pend (s.readU64 (a.receipt.dataPtr + PvRecOff.shares)) payout mk nm u = .ok () t ∧
      Plain s u := by
  unfold stB1 at run
  svm_symexec +split run
  · obtain ⟨payout, sB, hQ, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨exact, capF, stB, plB⟩ := exitCap_exact (by omega) hi hPend hQ
    svm_symexec run using [accruePvReceipt]
    have live : stLive cap pend (s.readU64 (a.vault.dataPtr + PvOff.totalShares)) = 0 := by
      simp only [stLive, hc, ↓reduceIte]
    refine ⟨payout, sB₃, ?_, ⟨by
        have := stB.1
        have := hstack.1
        omega, by
        have := stB.2
        have := hstack.2
        omega⟩, hreq.1.1, hreq.1.2, hreq.2, by svm_pres_close, ?_, run, ?_⟩
    · exact (capF.weaken (fun _ f => f.elim)).trans_same (by svm_frame_close)
    · rw [exact]
      unfold stPay
      rw [live]
    · exact plB.trans ⟨_, _, by
        rw [hsB₃, hsB₂, hsB₁]
        rfl⟩
  · obtain ⟨payout, sB, hQ, run⟩ := (bind_ok_iff ..).mp run
    have lo := hstack.1
    have up := hstack.2
    have mFr := hframe.to_memStackOr hi
    have plM := (PlainM.mulDiv _ _ _ s _ _ (by omega) hmulDiv).1
    have hPend' : s₁.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) = pend :=
      (mFr.readU64_outside rspan (by decide) (fun _ _ w => w)).trans hPend
    obtain ⟨exact, capF, stB, plB⟩ := exitCap_exact (by omega) (by omega) hPend' hQ
    clear hstack hframe
    svm_symexec run using [accruePvReceipt]
    have live : stLive cap pend (s.readU64 (a.vault.dataPtr + PvOff.totalShares)) = livePayout := by
      simp only [stLive, hc, ↓reduceIte]
      rw [← hmulDiv_2]
      exact UInt64.ofNat_toNat
    have eCap : s₁.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout) =
        s.readU64 (a.receipt.dataPtr + PvRecOff.exitCapPayout) :=
      mFr.readU64_outside rspan (by decide) (fun _ _ w => w)
    refine ⟨payout, sB₃, ?_, ⟨by
        have := stB.1
        have := hstack.1
        omega, by
        have := stB.2
        have := hstack.2
        omega⟩, hreq.1.1, hreq.1.2, hreq.2, by svm_pres_close, ?_, run, ?_⟩
    · exact ((mFr.trans_same capF).weaken (fun _ f => f.elim)).trans_same (by svm_frame_close)
    · rw [exact, eCap]
      unfold stPay
      rw [live]
    · exact (plM.trans plB).trans ⟨_, _, by
        rw [hsB₃, hsB₂, hsB₁]
        rfl⟩

/-- **Receipt update stage shared by Op 3 and Op 9**: `hwB2` up to the payment run. -/
theorem settle_b2_extra {a : Accs} {current burn payout mk nm : UInt64} {s t : SvmState}
    (rspan : SpanValid a.receipt 240) (ospan : SpanValid a.owner 88)
    (disjoint : spansDisjoint a.receipt 240 a.owner 88)
    (room : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (covered : burn ≤ current)
    (queued : s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares) ≤ current)
    (run : hwB2 a burn current payout mk nm s = .ok () t) :
    ∃ u : SvmState,
      MemStackOr s u (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
        inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨
        inSpan (a.owner + ABI.accLamportsOffset) 8 x) ∧
      MathSpecs.StackStep s u 8 ∧
      (u.readU64 (a.receipt.dataPtr + PvRecOff.shares)).toNat = current.toNat - burn.toNat ∧
      (u.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat =
        (s.readU64 (a.receipt.dataPtr + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
      (current = burn → u.readU32 (a.receipt.dataPtr + PvRecOff.magic) = MAGIC_CLOSED) ∧
      (current ≠ burn →
        u.readU32 (a.receipt.dataPtr + PvRecOff.magic) = s.readU32 (a.receipt.dataPtr + PvRecOff.magic) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s (a.receipt.dataPtr + PvRecOff.vault) ∧
        readPubkey u (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s (a.receipt.dataPtr + PvRecOff.owner)) ∧
      Plain s u ∧ hwCpi a payout mk nm u = .ok () t := by
  unfold hwB2 at run
  obtain ⟨_, u, hApp, hcpi⟩ := (bind_ok_iff ..).mp run
  have hpl := Percolator.Verify.AbstractVaultWithdrawExists.app_pl a.receipt a.owner (current - burn) burn s () u
    room hApp
  have hfr := withdraw_receipt_frame_shared rspan ospan disjoint room hi hApp
  have eff := vault_receipt_burn_effect rspan ospan disjoint room hi covered queued hApp
  refine ⟨u, hfr, hpl.2, eff.1, eff.2.1, eff.2.2.1, fun hne => ⟨eff.2.2.2 hne, ?_⟩, hpl.1, hcpi⟩
  have hsub := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp covered)
  have hrem : current - burn ≠ 0 := by
    intro hz
    have h0 : (current - burn).toNat = 0 := congrArg UInt64.toNat hz
    rw [hsub] at h0
    apply hne
    apply UInt64.toNat_inj.mp
    have hle := UInt64.le_iff_toNat_le.mp covered
    omega
  have hdata : SpanValid a.receipt.dataPtr PvRecOff.size := rspan.subspan (by decide)
  obtain ⟨hpfr, _, _⟩ := vault_apply_partial_effect hdata room hi hrem hApp
  have hfit := hdata.field_noWrap (by decide :
    PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)
  refine ⟨hpfr.readPubkey_outside hdata (by decide) (fun x hx hw => ?_),
    hpfr.readPubkey_outside hdata (by decide) (fun x hx hw => ?_)⟩
  · have hv := hdata.field_noWrap (by decide : PvRecOff.vault.toNat + 32 ≤ PvRecOff.size.toNat)
    unfold inSpan at hx hw
    rw [hfit.1] at hw
    rw [hv.1] at hx
    change _ + 8 ≤ _ ∧ _ < _ + 8 + 32 at hx
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at hw
    omega
  · have ho := hdata.field_noWrap (by decide : PvRecOff.owner.toNat + 32 ≤ PvRecOff.size.toNat)
    unfold inSpan at hx hw
    rw [hfit.1] at hw
    rw [ho.1] at hx
    change _ + 40 ≤ _ ∧ _ < _ + 40 + 32 at hx
    change _ + 72 ≤ _ ∧ _ < _ + 72 + 64 at hw
    omega

end Percolator.Verify.AbstractVaultSettleBurn

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSettleBurn."
