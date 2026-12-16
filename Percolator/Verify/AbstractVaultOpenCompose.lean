import Percolator.Verify.AbstractVaultOpenPay
import LeanSVM.Verify.Hygiene

/-!
# Open-Portfolio Vault Delayed & Open-LP Composition (Issues #114, #115, #171)

Provides `handleWithdrawVault_*_of_core_op7`, `vault_withdraw_*_of_core_op7`,
and `vault_delayed_request_and_*_of_core_op7`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultOpenCompose

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenPay

/-- Shared postcondition for delayed vault withdrawal under `StableCoreOp7TrailReadFacts`. -/
abbrev DelayedWithdrawTrailPost (a : Accs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice)
    (s v : SvmState) : Prop :=
  WithdrawPostFull a ix s v (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
  payoutOfFull a ix s =
    (let live := payoutOf a ix s
     let capLim := UInt64.ofNat (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat
       (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)).toNat
       (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)).toNat)
     if live ≤ capLim then live else capLim) ∧
  (s.readU64 (ix.ptr + 1) = s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
    payoutOfFull a ix s =
      (let live := payoutOf a ix s
       let exitCap := s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout)
       if live ≤ exitCap then live else exitCap) ∧
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0)

/-- Shared postcondition for delayed request-then-withdraw composition. -/
abbrev DelayedReqWithdrawTailPost (a : Accs) (mktsW : List AccountView) (r : ReqAccs)
    (ixR ixW : LeanSVM.ByteSlice) (s0 s1' v : SvmState) : Prop :=
  WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s1' (WViews a mktsW) x) ∧
  payoutOfFull a ixW s1' =
    (let reqShares := s0.readU64 (ixR.ptr + 1)
     let capAtReq := UInt64.ofNat (floorMulDiv reqShares.toNat
       (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
         s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
       (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
     let live := payoutOf a ixW s1'
     let capLim := UInt64.ofNat (floorMulDiv (s1'.readU64 (ixW.ptr + 1)).toNat capAtReq.toNat reqShares.toNat)
     if live ≤ capLim then live else capLim) ∧
  (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
    v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
    v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares))

theorem handleWithdrawVault_delayed_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s) (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat → StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s)) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ DelayedWithdrawTrailPost a mkts ix s v :=
  handleWithdrawVault_delayed_exists input a mkts ix progId s hDelay hPendPos hBurnLe hMatured
    safe hdr room align layT nh fh h BH PH (fun hp => payContractTrail_of_core_op7 (core hp))

theorem handleWithdrawVault_open_lp_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8) (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat → StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s)) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) :=
  handleWithdrawVault_open_lp_exists input a mkts ix progId s hOpen safe hdr room align layT
    nh fh h qh BH PH (fun hp => payContractTrail5x_of_core_op7 (core hp))

theorem vault_delayed_request_and_withdraw_of_core_op7 {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1') (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (core : 0 < (payoutOfFull a ixW s1').toNat →
      StableCoreOp7TrailReadFacts s1' a mktsW (payoutOfFull a ixW s1')) :
    ∃ s1 v, handleRequestWithdrawVault inputR s0 = .ok () s1 ∧ ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧ handleWithdrawVault inputW s1' = .ok () v ∧
      DelayedReqWithdrawTailPost a mktsW r ixR ixW s0 s1' v :=
  vault_delayed_request_and_withdraw_succeeds inputR inputW r a mktsR mktsW ixR ixW progIdR progIdW
    s0 s1' hDelay hdrR roomR alignR layR rh fhR hMatured hBurnLeReq hSync safe hdrW roomW alignW layT nhW
    fhW hB1W BH PH (fun hp => payContractTrail_of_core_op7 (core hp))

theorem vault_withdraw_delayed_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s) (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat → StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ DelayedWithdrawTrailPost a mkts ix s v := by
  obtain ⟨v, run, post⟩ := handleWithdrawVault_delayed_of_core_op7 input a mkts ix progId s hDelay hPendPos
    hBurnLe hMatured safe hdr room align layT nh fh h BH PH core
  exact ⟨v, vault_dispatch_op3_of_handle hdr opcode run, post⟩

theorem vault_withdraw_open_lp_of_core_op7 {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8) (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat → StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) := by
  obtain ⟨v, run, post⟩ := handleWithdrawVault_open_lp_of_core_op7 input a mkts ix progId s hOpen safe hdr
    room align layT nh fh h qh BH PH core
  exact ⟨v, vault_dispatch_op3_of_handle hdr opcode run, post⟩

theorem vault_delayed_request_and_dispatch_of_core_op7 {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1') (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (core : 0 < (payoutOfFull a ixW s1').toNat →
      StableCoreOp7TrailReadFacts s1' a mktsW (payoutOfFull a ixW s1'))
    (opcode : s1'.readU8 ixW.ptr = 3) :
    ∃ s1 v, handleRequestWithdrawVault inputR s0 = .ok () s1 ∧ ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧ PercolatorVault.dispatch inputW s1' = .ok () v ∧
      DelayedReqWithdrawTailPost a mktsW r ixR ixW s0 s1' v := by
  obtain ⟨s1, v, request, requestPost, sync, run, post⟩ := vault_delayed_request_and_withdraw_of_core_op7
    inputR inputW r a mktsR mktsW ixR ixW progIdR progIdW s0 s1' hDelay hdrR roomR alignR layR rh fhR
    hMatured hBurnLeReq hSync safe hdrW roomW alignW layT nhW fhW hB1W BH PH core
  exact ⟨s1, v, request, requestPost, sync, vault_dispatch_op3_of_handle hdrW opcode run, post⟩

end Percolator.Verify.AbstractVaultOpenCompose

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenCompose."
