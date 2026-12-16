import Percolator.Verify.AbstractVaultSovereignOpenDispatch
import Percolator.Verify.AbstractVaultOpenTrailGeom

/-!
The open-leg Op 3 premise bundle implies the `20%` exit gate on the PRE-state (Issue #195).
`open_wd_five`: under `OpenWdHyps` with a positive payout, a pending matured request, the vault
portfolio words of `s` satisfy `5 * totalIm <= capital - payout + totalLockedMm`. So a state whose
portfolio words violate that inequality does not satisfy `OpenWdHyps` (`open_wd_closed`): the open-leg
gate of the Sovereign Exit model is closed there.
Proof: `open_wd_pay_trace` runs the compiled handler under the bundle and keeps the Core payment
trace (the caller state `P` and the staged CPI state `u`). The linked Core read facts of the bundle at
that `u` contain the inequality on the marshaled callee state, and `initial_word_from_caller` reads
the three callee words back as the caller's portfolio words, which the vault prefix never writes.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignOpenFive

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenPay Percolator.Verify.AbstractVaultOpenCompose
open Percolator.Verify.AbstractVaultOpenTrailBase Percolator.Verify.AbstractVaultOpenTrailGeom
open Percolator.Verify.AbstractVaultOpenDispatch Percolator.Verify.AbstractVaultSovereignDispatch
open Percolator.Verify.AbstractVaultSovereignOpenDispatch

private abbrev layout (P : SvmState) (a : Accs) (mkts : List AccountView) :=
  VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts

/-- Core payment trace of a compiled open-leg withdrawal ending in `v`: the caller state `P` reached by
    the vault prefix and the staged CPI state `u`. -/
def PayTrace (a : Accs) (mkts : List AccountView) (pay : UInt64) (s v : SvmState) : Prop :=
  ∃ P u, MemStackOr s P (Wall a) ∧ Plain s P ∧ StackStep s P 592 ∧ u.txDataAllocated = P.txDataAllocated ∧
    memReadBytes u.mem ((layout P a mkts).call.inv u).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes pay ∧
    CpiForwardSpec P u v (layout P a mkts).call a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (layout P a mkts).entries (layout P a mkts).views 1208

/-- Under the open-leg bundle with a positive payout the compiled handler runs and exposes its Core
    payment trace. -/
theorem open_wd_pay_trace {n : UInt64} {input : Ptr} {a : Accs} {mkts : List AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState} (H : OpenWdHyps n input a mkts ix progId s)
    (qh : QueueHyp a ix s.slot s) (hpos : 0 < (payoutOfFull a ix s).toNat) :
    ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧ PayTrace a mkts (payoutOfFull a ix s) s v := by
  have lay := H.lay.toLay
  have pt := payoutOf_toNat_full a ix s H.burn
  refine handleWithdrawVault_full_cps input a mkts ix progId s H.safe H.hdr (H.room.mono (by omega)) H.align
    H.lay H.nav H.fresh H.burn qh (P := PayTrace a mkts (payoutOfFull a ix s) s) fun live u hlive pc hp => ?_
  have hrl : live = payoutOf a ix s := UInt64.toNat_inj.mp (hlive.trans pt.symm)
  subst hrl
  rw [show expectedPayoutOf a ix (payoutOf a ix s) s = payoutOfFull a ix s from by
    unfold payoutOfFull
    rw [livePayoutOf_eq_payoutOf]]
  obtain ⟨m0, sp0, e0⟩ := pc.plain
  have PH := H.payment
  have C := payContractTrail_of_core_op7 (H.core hpos)
  have rpos : payoutOfFull a ix s > 0 := UInt64.lt_iff_toNat_lt.mpr hpos
  have roomU : StackRoom u 1300 := pc.step.room_after (H.room.mono (by omega))
  have HU : CpiMemHTrail a mkts (u.readU8 (dataPtr a.vault + PvOff.pdaBump)) u := by
    rw [readU8_outside_writes pc.frame
      (inAccMem_sub lay.mV (off := PvOff.pdaBump) (w := 1) (by decide)) (avBump_wall lay)]
    exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
  have sub56 : ∀ P0 : SvmState, P0.stackSp = u.stackSp - 56 → StackStep u P0 56 := fun P0 spEq => by
    have e56 : (56 : UInt64).toNat = 56 := rfl
    have hRm1 := roomU.1
    have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
    unfold StackStep
    rw [spEq, hs]
    omega
  obtain ⟨v, hv, _, _, _, _, _, _, _, P, t, frame, plain, stack, allocated, bytes, spec⟩ :=
    hwCpi_trail_run a mkts (payoutOfFull a ix s) u rpos PH.hlen roomU PH.mem lay.mV
      (fun x hx => by
        have hSl := PH.slots x hx
        unfold CallerAccount at hSl ⊢
        rwa [e0])
      HU (e0 ▸ PH.callerLen) (e0 ▸ PH.noBase) (fun P0 f0 pl0 spEq =>
        C P0 ((pc.frame.trans f0).weaken fun _ hx => hx.elim id False.elim) (pc.plain.trans pl0)
          ((pc.step.trans (sub56 P0 spEq)).mono (by omega)))
  exact ⟨v, hv, P, t, (pc.frame.trans frame).weaken fun _ hx => hx.elim id False.elim, pc.plain.trans plain,
    (pc.step.trans (sub56 P stack)).mono (by omega), allocated, bytes, spec⟩

/-- A vault portfolio word is never written by the vault prefix (`Wall`). -/
theorem pfl_word_avoids_wall (a : Accs) (ix : LeanSVM.ByteSlice) (lay : Lay a ix)
    {off len : UInt64} (ho : off.toNat + len.toNat ≤ PflOff.size.toNat) :
    Avoids (dataPtr a.vaultPfl + off) len (Wall a) := by
  intro x hx hw
  have h1 : inAccMem a.receipt 240 := by
    have h2 := lay.mR.2
    have h3 : (dataPtr a.receipt).toNat = a.receipt.toNat + ABI.accDataOffset.toNat :=
      lay.mHr.add_toNat (off := ABI.accDataOffset) (by decide)
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    rw [h3, h88] at h2
    exact ⟨lay.mHr.1, by omega⟩
  have hP := lay.mP.add_toNat (off := off) (by omega)
  have dRP := lay.dRP
  have dOP := lay.dOP
  have dVP := lay.dVP
  unfold inSpan at hx
  rcases hw with ((hR | hO) | hTs) | hTp
  · have := lay.mP.2
    have := h1.2
    unfold inSpan at hR
    unfold spansDisjoint at dRP
    omega
  · have := lay.mP.2
    have := lay.mHo.2
    unfold inSpan at hO
    unfold spansDisjoint at dOP
    omega
  · have hS := lay.mV.add_toNat (off := PvOff.totalShares) (by decide)
    have := lay.mP.2
    have := lay.mV.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPvSz : PvOff.size.toNat = 304 := rfl
    have hPfSz : PflOff.size.toNat = 976 := rfl
    have hOffTs : PvOff.totalShares.toNat = 152 := rfl
    unfold inSpan at hTs
    unfold spansDisjoint at dVP
    omega
  · have hPnd := lay.mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    have := lay.mP.2
    have := lay.mV.2
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hPvSz : PvOff.size.toNat = 304 := rfl
    have hPfSz : PflOff.size.toNat = 976 := rfl
    have hOffTp : PvOff.totalPendingShares.toNat = 296 := rfl
    unfold inSpan at hTp
    unfold spansDisjoint at dVP
    omega

/-- **The open-leg bundle implies the exit gate on the pre-state**: with a positive payout, a pending
    matured request and `OpenWdHyps`, the portfolio words of `s` satisfy
    `5 * totalIm <= capital - payout + totalLockedMm`. -/
theorem open_wd_five {n : UInt64} {input : Ptr} {a : Accs} {mkts : List AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState} (H : OpenWdHyps n input a mkts ix progId s)
    (pending : s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (matured : s.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (hpos : 0 < (payoutOfFull a ix s).toNat) :
    5 * (s.readU64 (dataPtr a.vaultPfl + PflOff.totalIm)).toNat ≤
      (s.readU64 (dataPtr a.vaultPfl + PflOff.capital)).toNat - (payoutOfFull a ix s).toNat +
        (s.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat := by
  have lay := H.lay.toLay
  have burnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) :=
    H.burnEq ▸ UInt64.le_refl _
  obtain ⟨v, _, P, u, frame, plain, step, allocated, bytes, spec⟩ :=
    open_wd_pay_trace H ⟨fun _ => pending, fun _ => burnLe, fun _ => matured⟩ hpos
  obtain ⟨fb, handler, budget, transport⟩ := H.core hpos P frame plain step
  obtain ⟨geom, access, hCallee⟩ := transport u allocated spec.wire bytes spec.ok.privileges
  obtain ⟨raw, marshal⟩ := geom.marshal_exists
  have facts := hCallee raw marshal
  have hi : P.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h1 := step.2
    have h2 := H.room.2
    omega
  have idx : 1 < ((layout P a mkts).call.inv u).infos.length := Nat.lt_of_lt_of_le (by decide) access.seven
  have word (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :
      raw.readU64 ((calleeView u ((layout P a mkts).call.inv u) 1).dataPtr + off) =
        s.readU64 (dataPtr a.vaultPfl + off) := by
    have h1 : raw.readU64 ((calleeView u ((layout P a mkts).call.inv u) 1).dataPtr + off) =
        P.readU64 (dataPtr a.vaultPfl + off) :=
      initial_word_from_caller spec.wire hi geom marshal 1 idx off (Nat.le_trans fit access.portfolio)
    rw [h1]
    exact readU64_outside_writes frame (inAccMem_sub lay.mP (off := off) (w := 8) fit)
      (pfl_word_avoids_wall a ix lay (off := off) (len := 8) fit)
  have five := facts.five
  change 5 * (raw.readU64 _).toNat ≤ (raw.readU64 _).toNat - _ + (raw.readU64 _).toNat at five
  rw [word PflOff.totalIm (by decide), word PflOff.capital (by decide),
    word PflOff.totalLockedMm (by decide)] at five
  exact five

/-- A state whose portfolio words violate the exit-gate inequality for its positive payout does not
    satisfy the open-leg bundle: the open-leg Op 3 gate is closed there. -/
theorem open_wd_closed {n : UInt64} {input : Ptr} {a : Accs} {mkts : List AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (pending : s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (matured : s.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (hpos : 0 < (payoutOfFull a ix s).toNat)
    (hGate : ¬ (5 * (s.readU64 (dataPtr a.vaultPfl + PflOff.totalIm)).toNat ≤
      (s.readU64 (dataPtr a.vaultPfl + PflOff.capital)).toNat - (payoutOfFull a ix s).toNat +
        (s.readU64 (dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat)) :
    ¬ OpenWdHyps n input a mkts ix progId s :=
  fun H => hGate (open_wd_five H pending matured hpos)

end Percolator.Verify.AbstractVaultSovereignOpenFive

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignOpenFive."
