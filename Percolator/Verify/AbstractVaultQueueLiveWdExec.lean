import Percolator.Verify.AbstractVaultCpiEndToEnd
import Percolator.Verify.AbstractVaultQueueLiveWdCore
import Percolator.Verify.AbstractVaultOpenPay
import LeanSVM.Verify.Hygiene

/-!
# Positive-Payout Delayed Withdrawal Dispatch Witnesses

`wWdDispatch_flat_ok`: real compiled `.ok` delayed withdrawal (`burn = 500`, `payout = 249 > 0`)
under `calleeLinkedProgramCpiHandler vPercProg Core.dispatch defaultCpiHandler`.
`wWdDispatch_reject_err`: the same withdrawal CANNOT succeed under `rejectCpiHandler`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueLiveWdExec

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.PercolatorVault LeanSVM.Verify.CpiInvokeAuto
open AbstractVaultQueueNiFixture AbstractVaultQueueLiveCfg
open AbstractVaultQueueLiveFixture AbstractVaultQueueLiveWdPremises
open AbstractVaultQueueLiveWdCore AbstractVaultWithdrawExists AbstractVaultWithdrawCpi AbstractVaultWithdrawFinal
open AbstractVaultWithdrawFull AbstractVaultCpiDischarge AbstractVaultOpenPay AbstractVaultQueueNiCommit

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) :=
  inferInstanceAs (Decidable (_ ∧ _))

private instance (s : SvmState) (n : Nat) : Decidable (StackRoom s n) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem wd_fresh : FreshHypN wdAccs.vault wdAccs.vaultPfl wdAccs.percProg wdAccs.percProg []
    wWdS0Flat.slot 0 wWdS0Flat := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have hLegs : ∀ j : Fin 8, (PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride + LegOff.active).toNat <
      wPflAcct.data.size ∧
      byteArrayRead wPflAcct.data (PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride + LegOff.active).toNat =
        0 := by
    decide +kernel
  have hFlat : ∀ j : Fin 8, wWdS0Flat.readU8 (AccountView.dataPtr (wdAcc 5) + PflOff.headerSize +
        UInt64.ofNat j.val * PflOff.legStride + LegOff.active) = 0 := fun j => by
    have hOff : AccountView.dataPtr (wdAcc 5) + PflOff.headerSize +
        UInt64.ofNat j.val * PflOff.legStride + LegOff.active =
        AccountView.dataPtr (wdAcc 5) + (PflOff.headerSize + UInt64.ofNat j.val * PflOff.legStride +
          LegOff.active) := by
      simp only [UInt64.add_assoc]
    rw [hOff, wd_readU8 5 (by decide) hL5 _ (hLegs j).1]
    exact (hLegs j).2
  have hPos0 : posPnlSumAt wWdS0Flat (AccountView.dataPtr (wdAcc 5)) = 0 := by
    unfold posPnlSumAt
    have step : ∀ idx : Nat, idx < 8 → posPnlFrom (AccountView.dataPtr (wdAcc 5)) wWdS0Flat idx =
        posPnlFrom (AccountView.dataPtr (wdAcc 5)) wWdS0Flat (idx + 1) := fun idx h => by
      rw [posPnlFrom_lt8 _ _ h, hFlat ⟨idx, h⟩]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    rw [step 0 (by decide), step 1 (by decide), step 2 (by decide), step 3 (by decide),
      step 4 (by decide), step 5 (by decide), step 6 (by decide), step 7 (by decide),
      posPnlFrom_ge8 _ _ (by decide)]
  refine ⟨by dsimp only [wdAccs]
             rw [show readPubkey wWdS0Flat (wdAcc 5).keyPtr = (wWdMetas[5]'(by decide)).key from wd_key 5 (by decide),
               wd_readPk 0 (by decide) hL0 PvOff.vaultPortfolio (by decide +kernel)]
             decide +kernel,
    by dsimp only [wdAccs]
       rw [show readPubkey wWdS0Flat (wdAcc 5).ownerPtr = (wChain2Flat.acctOrEmpty (wWdMetas[5]'(by decide)).key).owner
           from wd_owner 5 (by decide),
         show readPubkey wWdS0Flat (wdAcc 10).keyPtr = (wWdMetas[10]'(by decide)).key from wd_key 10 (by decide)]
       decide,
    by dsimp only [wdAccs]
       rw [wd_dataLen 5 (by decide)]
       decide +kernel,
    by dsimp only [wdAccs]
       rw [wd_readU32 5 (by decide) hL5 PflOff.magic (by decide +kernel)]
       decide +kernel,
    by decide, trivial, nofun,
    fun i hi hAct => by
      have h0 := hFlat ⟨i.toNat, hi⟩
      rw [UInt64.ofNat_toNat] at h0
      exact absurd h0 hAct,
    by dsimp only [wdAccs]
       rw [hPos0]
       decide,
    by dsimp only [wdAccs]
       rw [wd_readU64 5 (by decide) hL5 PflOff.capital (by decide +kernel),
         wd_readU64 5 (by decide) hL5 PflOff.totalLockedMm (by decide +kernel)]
       decide +kernel,
    by dsimp only [wdAccs]
       rw [hPos0, wd_readU64 5 (by decide) hL5 PflOff.capital (by decide +kernel),
         wd_readU64 5 (by decide) hL5 PflOff.totalLockedMm (by decide +kernel)]
       decide +kernel⟩

/-- Real compiled `.ok` delayed withdrawal (`burn = 500`, `exitCap = 249 > 0`, `payout = 249 > 0`)
under `calleeLinkedProgramCpiHandler vPercProg Core.dispatch defaultCpiHandler`. -/

theorem wWdDispatch_flat_ok : ∃ postWd, PercolatorVault.dispatch ACC_MEM_LO wWdS0Flat = .ok () postWd := by
  have hL0 : wChain2Flat.accts (wWdMetas[0]'(by decide)).key =
      some (wAcct vVaultKey vVaultProg wVaultAfterReqData) := rfl
  have hL1 : wChain2Flat.accts (wWdMetas[1]'(by decide)).key =
      some (wAcct wLpARec vVaultProg wLpARecAfterReqData) := rfl
  have hL5 : wChain2Flat.accts (wWdMetas[5]'(by decide)).key = some wPflAcct := rfl
  have hTot : wWdS0Flat.readU64 (AccountView.dataPtr wdAccs.vault + PvOff.totalShares) = 2002 := by
    dsimp only [wdAccs]
    rw [wd_readU64 0 (by decide) hL0 PvOff.totalShares (by decide +kernel)]
    decide +kernel
  have hCap : capOf wdAccs wWdS0Flat = 1000 := by
    unfold capOf
    dsimp only [wdAccs]
    rw [wd_readU64 5 (by decide) hL5 PflOff.capital (by decide +kernel),
      wd_readU64 5 (by decide) hL5 PflOff.totalLockedMm (by decide +kernel)]
    decide +kernel
  have hPay : expectedPayoutOf wdAccs wdIxSlice 249 wWdS0Flat = 249 := by
    have hD : wWdS0Flat.readU64 ((wdAcc 0).dataPtr + PvOff.withdrawDelaySlots) = 10 := by
      rw [wd_readU64 0 (by decide) hL0 PvOff.withdrawDelaySlots (by decide +kernel)]
      decide +kernel
    have hE : wWdS0Flat.readU64 ((wdAcc 1).dataPtr + PvRecOff.exitCapPayout) = 249 := by
      rw [wd_readU64 1 (by decide) hL1 PvRecOff.exitCapPayout (by decide +kernel)]
      decide +kernel
    have hP : wWdS0Flat.readU64 ((wdAcc 1).dataPtr + PvRecOff.pendingWithdrawShares) = 500 := by
      rw [wd_readU64 1 (by decide) hL1 PvRecOff.pendingWithdrawShares (by decide +kernel)]
      decide +kernel
    unfold expectedPayoutOf
    dsimp only [wdAccs]
    simp only [wd_ix_readU64_1, hD, hE, hP]
    decide
  have hA : wdAcc 0 = 17179869192 ∧ wdAcc 3 = 17179900656 ∧ wdAcc 4 = 17179911160 ∧
      wdAcc 5 = 17179921632 ∧ wdAcc 6 = 17179932944 ∧ wdAcc 7 = 17179943280 ∧
      wdAcc 8 = 17179953704 ∧ wdAcc 9 = 17179964208 ∧ wdAcc 10 = 17179974544 := by decide +kernel
  have hRoom0 : StackRoom wWdS0Flat 2000 := by decide
  have hMemH : ∀ x ∈ Hdrs wdAccs, inAccMem x 88 := by
    simp only [Hdrs, Seven, wdAccs, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.mem_nil_iff, false_implies, implies_true, and_true, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1,
      hA.2.2.2.2.1, hA.2.2.2.2.2.1, hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.2]
    decide
  have hSlots0 : ∀ x ∈ Seven wdAccs, CallerAccount wWdS0Flat x := by
    simp only [Seven, wdAccs, CallerAccount, List.forall_mem_cons, List.mem_nil_iff, false_implies,
      implies_true, and_true, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2.1,
      hA.2.2.2.2.2.2.1, hA.2.2.2.2.2.2.2.1]
    decide +kernel
  have hAvW : ∀ x ∈ Hdrs wdAccs, Avoids x 88 (Wall wdAccs) := fun x hx y hy hW => by
    unfold inSpan at hy
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have hMem : x ∈ Seven wdAccs ∨ x = wdAccs.vault ∨ x = wdAccs.percProg := by
      simpa only [Hdrs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] using hx
    rcases hMem with hS | rfl | rfl
    · exact (wd_coreClear x (List.mem_append_left _ hS)).2 y ⟨hy.1, by omega⟩ hW
    · have hV : wdAccs.vault.toNat + 88 ≤ (AccountView.dataPtr wdAccs.vault + PvOff.totalShares).toNat ∧
          wdAccs.vault.toNat + 88 ≤ (AccountView.dataPtr wdAccs.vault + PvOff.totalPendingShares).toNat ∧
          wdAccs.vault.toNat + 88 ≤ wdAccs.receipt.toNat ∧
          wdAccs.vault.toNat + 88 ≤ wdAccs.owner.toNat := by decide +kernel
      rcases hW with ((h1 | h2) | h3) | h4
      all_goals
        unfold inSpan at *
        omega
    · exact (wd_coreClear wdAccs.percProg (List.mem_append_right _ (List.mem_cons_self ..))).2 y ⟨hy.1, by omega⟩ hW
  obtain ⟨v, hRun, _⟩ := handleWithdrawVault_full_cps (P := fun _ => True)
    ACC_MEM_LO wdAccs [] wdIxSlice wdProgPtr wWdS0Flat wd_safe wd_hdr (hRoom0.mono (by omega))
    (by decide) ⟨wd_lay, nofun, nofun, nofun, nofun⟩ wd_nav wd_fresh wd_b1 wd_queue
    (fun live u hLive pc _ => by
      have hLiveEq : live = 249 := UInt64.toNat_inj.mp (by
        rw [hLive, wd_ix_readU64_1, hCap, hTot]
        decide)
      subst hLiveEq
      rw [hPay]
      obtain ⟨m0, sp0, hU⟩ := pc.plain
      have hRoomU : StackRoom u 1300 := pc.step.room_after (hRoom0.mono (by omega))
      have hBump : u.readU8 (AccountView.dataPtr wdAccs.vault + PvOff.pdaBump) =
          wWdS0Flat.readU8 (AccountView.dataPtr wdAccs.vault + PvOff.pdaBump) :=
        readU8_outside_writes pc.frame (inAccMem_sub wd_lay.mV (off := PvOff.pdaBump) (w := 1) (by decide))
          (avBump_wall wd_lay)
      obtain ⟨v, hv, _, _, _, _, _⟩ := hwCpi_run wdAccs 249 0 u (by decide) hRoomU hMemH wd_lay.mV
        (fun x hx => by
          have := hSlots0 x hx
          unfold CallerAccount at this ⊢
          rw [hU]
          exact this)
        (by rw [hBump]
            exact wd_cpiMemH.frame pc.frame pc.plain hMemH hAvW)
        (by rw [hU]
            exact (by decide : wWdS0Flat.callerProgramId.length = 32))
        (by rw [hU]
            rfl)
        (fun P fP plP spP => by
          have hFrP : MemStackOr wWdS0Flat P (Wall wdAccs) :=
            (pc.frame.trans fP).weaken fun _ hx => hx.elim id False.elim
          have hPlP : Plain wWdS0Flat P := pc.plain.trans plP
          have hHiP : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
            have h1 := hRoomU.1
            have h2 := hRoomU.2
            rw [spP, u64_sub_toNat_noWrap (by have : (56 : UInt64).toNat = 56 := rfl
                                              omega)]
            omega
          have hClrP := wd_coreClear wdAccs.percProg (List.mem_append_right _ (List.mem_cons_self ..))
          have hP1 := hClrP.1.1
          have hP2 := hClrP.1.2
          have hPkP : accKey P wdAccs.percProg = vPercProg :=
            (readPubkey_outside_writes hFrP (inAccMem_sub hClrP.1 (off := ABI.accKeyOffset) (w := 32)
              (by decide)) (fun y hy hW => hClrP.2 y (by
                unfold inSpan at hy
                have hO : (wdAccs.percProg + ABI.accKeyOffset).toNat = wdAccs.percProg.toNat + 8 := by
                  dsimp only [wdAccs]
                  rw [hA.2.2.2.2.2.2.2.2]
                  decide
                have : (32 : UInt64).toNat = 32 := rfl
                exact ⟨by omega, by omega⟩) hW)).trans (wd_key 10 (by decide))
          have hHndP : P.cpiHandler = calleeLinkedProgramCpiHandler (accKey P wdAccs.percProg)
              Core.dispatch defaultCpiHandler := by
            obtain ⟨_, _, hP⟩ := hPlP
            rw [hPkP, hP]
            rfl
          exact core_discharges_CoreVaultWithdrawPaymentContract hHiP
            ⟨hP1, by generalize wdAccs.percProg.toNat = p at hP2 ⊢
                     omega⟩ hHndP
            (corePremises_frame wd_corePremises wd_coreClear hFrP hPlP))
      exact ⟨v, hv, trivial⟩)
  exact ⟨v, vault_dispatch_op3_of_handle wd_hdr wd_ix_readU8_0 hRun⟩

/-- Kernel-evaluated: the compiled dispatch on `wWdS0Rej` does not return `.ok`. -/
theorem wWdReject_check : WitnessAuto.stepOk (PercolatorVault.dispatch ACC_MEM_LO wWdS0Rej) = false := by
  decide +kernel

/-- Positive-payout (`249 > 0`) withdrawal CANNOT succeed under `rejectCpiHandler`. -/
theorem wWdDispatch_reject_err : ∀ postWd, PercolatorVault.dispatch ACC_MEM_LO wWdS0Rej ≠ .ok () postWd :=
  fun _ hOk => Bool.noConfusion ((congrArg WitnessAuto.stepOk hOk).symm.trans wWdReject_check)

end Percolator.Verify.AbstractVaultQueueLiveWdExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueLiveWdExec."
