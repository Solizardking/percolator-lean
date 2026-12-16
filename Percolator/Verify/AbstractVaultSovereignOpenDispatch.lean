import Percolator.Verify.AbstractVaultSovereignDispatch
import Percolator.Verify.AbstractVaultOpenDispatch

/-!
Non-flat (`totalIm > 0`, open legs) compiled `PercolatorVault.dispatch` Op 3 bridge for the #191
Sovereign Exit LTS (Issue #195). `OpenWdHyps` bundles the open-leg premises of
`vault_withdraw_delayed_of_core_op7` (the core of `vault_withdraw_delayed_of_spot_aligned_core_op7`),
and `vault_wd_open_dispatch_slot` adds slot and `depositCap` preservation to its postcondition.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultSovereignOpenDispatch

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenPay Percolator.Verify.AbstractVaultOpenCompose
open Percolator.Verify.AbstractVaultOpenDispatch Percolator.Verify.AbstractVaultSovereignDispatch

/-- Premises of the open-leg delayed Op 3 at the current state and slot (fresh legs, aligned oracle
    reads through `WithdrawSafety`, payment geometry, and the linked Core Op 7 read facts). -/
structure OpenWdHyps (n : UInt64) (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop where
  delay : s.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots) > 0
  burnEq : s.readU64 (ix.ptr + 1) = s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
  opcode : s.readU8 ix.ptr = 3
  safe : WithdrawSafety a mkts n s
  hdr : HdrN n input a ix progId s
  room : StackRoom s 2000
  align : s.stackSp.toNat % 8 = 0
  lay : LayTrail a ix mkts
  nav : NavHyp a ix s.slot s
  fresh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s
  burn : B1HypFull a ix s
  balances : BalHyps a
  payment : PayHypsTrail a mkts s
  core : 0 < (payoutOfFull a ix s).toNat → StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s)

/-- `SpotAlignedReads` (the premise of `vault_withdraw_delayed_of_spot_aligned_core_op7`) supplies
    the `WithdrawSafety` component of `OpenWdHyps`. -/
theorem OpenWdHyps.ofSpotAligned {n : UInt64} {input : Ptr} {a : Accs} {mkts feeds : List AccountView}
    {amm feedStart : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState}
    (spot : SpotAlignedReads a mkts feeds n amm feedStart s)
    (delay : s.readU64 (dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (burnEq : s.readU64 (ix.ptr + 1) = s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (opcode : s.readU8 ix.ptr = 3) (hdr : HdrN n input a ix progId s) (room : StackRoom s 2000)
    (align : s.stackSp.toNat % 8 = 0) (lay : LayTrail a ix mkts) (nav : NavHyp a ix s.slot s)
    (fresh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s) (burn : B1HypFull a ix s)
    (balances : BalHyps a) (payment : PayHypsTrail a mkts s)
    (core : 0 < (payoutOfFull a ix s).toNat → StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s)) :
    OpenWdHyps n input a mkts ix progId s :=
  ⟨delay, burnEq, opcode, spot.withdrawSafety, hdr, room, align, lay, nav, fresh, burn, balances, payment, core⟩

/-- The compiled open-leg withdrawal handler never moves the Clock slot. -/
theorem vault_wd_open_handle_slot {n : UInt64} {input : Ptr} {a : Accs} {mkts : List AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState} (H : OpenWdHyps n input a mkts ix progId s)
    (qh : QueueHyp a ix s.slot s) :
    ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧ v.slot = s.slot := by
  have lay := H.lay.toLay
  have pt := payoutOf_toNat_full a ix s H.burn
  refine handleWithdrawVault_full_cps input a mkts ix progId s H.safe H.hdr (H.room.mono (by omega)) H.align
    H.lay H.nav H.fresh H.burn qh (P := fun v => v.slot = s.slot) fun live u hlive pc hp => ?_
  have hrl : live = payoutOf a ix s := UInt64.toNat_inj.mp (hlive.trans pt.symm)
  subst hrl
  rw [show expectedPayoutOf a ix (payoutOf a ix s) s = payoutOfFull a ix s from by
    unfold payoutOfFull
    rw [livePayoutOf_eq_payoutOf]]
  obtain ⟨m0, sp0, e0⟩ := pc.plain
  by_cases hz : (payoutOfFull a ix s).toNat = 0
  · have p0 : payoutOfFull a ix s = 0 := UInt64.toNat_inj.mp hz
    rw [p0]
    exact ⟨u, cpi_zero a (trailStartOf mkts) (UInt64.ofNat mkts.length) u
      (fit_wall a ix lay s u pc.frame H.burn.fit), e0 ▸ rfl⟩
  · have hpos : 0 < (payoutOfFull a ix s).toNat := Nat.pos_of_ne_zero hz
    have PH := H.payment
    have C := payContractTrail_of_core_op7 (H.core hpos)
    have rpos : payoutOfFull a ix s > 0 := UInt64.lt_iff_toNat_lt.mpr hpos
    have roomU : StackRoom u 1300 := pc.step.room_after (H.room.mono (by omega))
    have HU : CpiMemHTrail a mkts (u.readU8 (dataPtr a.vault + PvOff.pdaBump)) u := by
      rw [readU8_outside_writes pc.frame
        (inAccMem_sub lay.mV (off := PvOff.pdaBump) (w := 1) (by decide)) (avBump_wall lay)]
      exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
    obtain ⟨v, hv, _, _, _, _, _, _, _, P, t, _, plP, _, _, _, spec⟩ :=
      hwCpi_trail_run a mkts (payoutOfFull a ix s) u rpos PH.hlen roomU PH.mem lay.mV
        (fun x hx => by
          have hSl := PH.slots x hx
          unfold CallerAccount at hSl ⊢
          rwa [e0])
        HU (e0 ▸ PH.callerLen) (e0 ▸ PH.noBase) (fun P0 f0 pl0 spEq => by
          have e56 : (56 : UInt64).toNat = 56 := rfl
          have hRm1 := roomU.1
          have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
          have sub56 : StackStep u P0 56 := by
            unfold StackStep
            rw [spEq, hs]
            omega
          exact C P0 ((pc.frame.trans f0).weaken fun _ hx => hx.elim id False.elim) (pc.plain.trans pl0)
            ((pc.step.trans sub56).mono (by omega)))
    obtain ⟨_, _, hP⟩ := plP
    exact ⟨v, hv, spec.frame.slotEq.trans (hP ▸ e0 ▸ rfl)⟩

/-- Compiled non-flat Op 3: with open legs (`totalIm > 0` allowed) and a matured full-burn request,
    `PercolatorVault.dispatch` succeeds, keeps the slot and `depositCap`, satisfies
    `WithdrawPostFull` (exact SPL debit of the Core vault and credit of the owner), and clears the queue. -/
theorem vault_wd_open_dispatch_slot {n : UInt64} {input : Ptr} {a : Accs} {mkts : List AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr} {s : SvmState} (H : OpenWdHyps n input a mkts ix progId s)
    (pending : s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (matured : s.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ v.slot = s.slot ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
      v.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
      v.readU64 (dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
      v.readU64 (dataPtr a.vault + PvOff.depositCap) = s.readU64 (dataPtr a.vault + PvOff.depositCap) := by
  have lay := H.lay.toLay
  have burnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (dataPtr a.receipt + PvRecOff.pendingWithdrawShares) :=
    H.burnEq ▸ UInt64.le_refl _
  obtain ⟨v, run, post, _, cleared⟩ := vault_withdraw_delayed_of_core_op7 input a mkts ix progId s H.delay
    pending burnLe matured H.safe H.hdr H.room H.align H.lay H.nav H.fresh H.burn H.balances
    (fun _ => H.payment) H.core H.opcode
  obtain ⟨v', run', slotEq⟩ := vault_wd_open_handle_slot H
    ⟨fun _ => pending, fun _ => burnLe, fun _ => matured⟩
  have hv : v' = v := (SvmStep.ok.inj ((vault_dispatch_op3_of_handle H.hdr H.opcode run').symm.trans run)).2
  subst hv
  have mH1 : Avoids (dataPtr a.vault + PvOff.depositCap) 8 (CpiFoot s (WViews a mkts)) := fun x hx hw => by
    have ad := lay.mV.add_toNat (off := PvOff.depositCap) (by decide)
    unfold inSpan at hx
    simp only [PvOff.depositCap, UInt64.reduceToNat] at ad hx
    have hSz : PvOff.size.toNat = 304 := rfl
    exact (H.payment.avF x hw).2.2 ⟨by omega, by omega⟩
  obtain ⟨_, hPend0, _, hUnl0, _⟩ := cleared H.burnEq
  exact ⟨v', run, slotEq, post, hPend0, hUnl0,
    readU64_outside_writes post.1 (inAccMem_sub lay.mV (by decide)) fun x hx hw =>
      hw.elim (depositCap_avoids_wall a ix lay x hx) (mH1 x hx)⟩

end Percolator.Verify.AbstractVaultSovereignOpenDispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignOpenDispatch."
