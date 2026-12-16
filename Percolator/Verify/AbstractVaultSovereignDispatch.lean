import Percolator.Verify.AbstractVaultSovereignNav

/-!
Slot-preservation and constructive `PercolatorVault.dispatch` Op 3 (`WithdrawVault`) bridge
with `v.slot = s.slot`, `depositCap` preservation, and real portfolio NAV (`capOf a v`)
decrement for the concrete #191 Sovereign Exit LTS.
-/

namespace Percolator.Verify.AbstractVaultSovereignDispatch

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenPay Percolator.Verify.AbstractVaultOpenCompose
open Percolator.Verify.AbstractInsAndVaultDelayedExit Percolator.Verify.AbstractVaultSovereignNav

private theorem bind_ok_s {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem bind_err_s {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {e : UInt64} {s t : SvmState} (h : m s = .err e t) : (m >>= f) s = .err e t := by
  change SolanaM.bind m f s = .err e t
  unfold SolanaM.bind
  rw [h]

theorem nextCursor_withSlot (acc p : Ptr) (s : SvmState) (sl : UInt64)
    (h : AccountView.nextCursor acc s = .ok p s) :
    AccountView.nextCursor acc { s with slot := sl } = .ok p { s with slot := sl } := by
  have hr8 : ({ s with slot := sl } : SvmState).readU8 acc = s.readU8 acc := rfl
  have hr64 : ({ s with slot := sl } : SvmState).readU64 (acc + ABI.accDataLenOffset) =
      s.readU64 (acc + ABI.accDataLenOffset) := rfl
  unfold AccountView.nextCursor at h ⊢
  rw [bind_ok_s (rfl : rawLoadU8 acc s = .ok (s.readU8 acc) s)] at h
  rw [bind_ok_s (rfl : rawLoadU8 acc { s with slot := sl } =
    .ok (({ s with slot := sl } : SvmState).readU8 acc) { s with slot := sl }), hr8]
  dsimp only at h ⊢
  by_cases hc : s.readU8 acc = ABI.nonDupMarker
  · have hEq : (s.readU8 acc == ABI.nonDupMarker) = true := beq_iff_eq.mpr hc
    simp only [hEq, ↓reduceIte] at h ⊢
    rw [bind_ok_s (rfl : rawLoadU64 (acc + ABI.accDataLenOffset) s =
      .ok (s.readU64 (acc + ABI.accDataLenOffset)) s)] at h
    rw [bind_ok_s (rfl : rawLoadU64 (acc + ABI.accDataLenOffset) { s with slot := sl } =
      .ok (({ s with slot := sl } : SvmState).readU64 (acc + ABI.accDataLenOffset)) { s with slot := sl }), hr64]
    cases h
    rfl
  · have hNe : (s.readU8 acc == ABI.nonDupMarker) = false := beq_false_of_ne hc
    simp only [hNe, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases h
    rfl

private theorem skipAccounts_withSlot (n : Nat) :
    ∀ (rem c p : Ptr) (s : SvmState) (sl : UInt64), rem.toNat = n →
      Input.skipAccounts c rem s = .ok p s →
      Input.skipAccounts c rem { s with slot := sl } = .ok p { s with slot := sl } := by
  induction n with
  | zero =>
    intro rem c p s sl hr hok
    have hr0 : rem = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts at hok ⊢
    simp only [↓reduceDIte, Pure.pure, SolanaM.pure] at hok ⊢
    cases hok
    rfl
  | succ k ih =>
    intro rem c p s sl hr hok
    have hne : rem ≠ 0 := fun h0 => by
      subst h0
      simp at hr
    unfold Input.skipAccounts at hok ⊢
    simp only [hne, ↓reduceDIte] at hok ⊢
    cases hnc : AccountView.nextCursor c s with
    | err e st =>
      rw [bind_err_s hnc] at hok
      cases hok
    | ok nxt s1 =>
      have hs1 : s1 = s := LeanSVM.Verify.PureM.nextCursor c s nxt s1 hnc
      rw [hs1] at hnc
      rw [bind_ok_s hnc] at hok
      rw [bind_ok_s (nextCursor_withSlot c nxt s sl hnc)]
      have h1 : (1 : UInt64).toNat = 1 := rfl
      have hrsub : (rem - 1).toNat = k := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
        omega
      exact ih (rem - 1) nxt p s sl hrsub hok

theorem parseIxOnly_withSlot {input progId : Ptr} {n : UInt64} {v : AccountView}
    {ix : LeanSVM.ByteSlice} {s : SvmState} (sl : UInt64)
    (h : Input.parseIxOnly input s = .ok (n, v, ix, progId) s) :
    Input.parseIxOnly input { s with slot := sl } = .ok (n, v, ix, progId) { s with slot := sl } := by
  have hrIn : ({ s with slot := sl } : SvmState).readU64 input = s.readU64 input := rfl
  unfold Input.parseIxOnly Input.numAccounts at h ⊢
  rw [bind_ok_s (rfl : rawLoadU64 input s = .ok (s.readU64 input) s)] at h
  rw [bind_ok_s (rfl : rawLoadU64 input { s with slot := sl } =
    .ok (({ s with slot := sl } : SvmState).readU64 input) { s with slot := sl }), hrIn]
  dsimp only at h ⊢
  cases hsk : Input.skipAccounts (Input.firstAccount input) (s.readU64 input) s with
  | err e st =>
    rw [bind_err_s hsk] at h
    cases h
  | ok p s1 =>
    have hs1 : s1 = s := Input.skipAccounts_preserves_state _ _ _ _ _ hsk
    rw [hs1] at hsk
    rw [bind_ok_s hsk] at h
    rw [bind_ok_s (skipAccounts_withSlot (s.readU64 input).toNat (s.readU64 input)
      (Input.firstAccount input) p s sl rfl hsk)]
    have hrP : ({ s with slot := sl } : SvmState).readU64 p = s.readU64 p := rfl
    rw [bind_ok_s (rfl : rawLoadU64 p s = .ok (s.readU64 p) s)] at h
    rw [bind_ok_s (rfl : rawLoadU64 p { s with slot := sl } =
      .ok (({ s with slot := sl } : SvmState).readU64 p) { s with slot := sl }), hrP]
    cases h
    rfl

theorem depositCap_avoids_wall (a : Accs) (ix : LeanSVM.ByteSlice) (lay : Lay a ix) :
    Avoids (dataPtr a.vault + PvOff.depositCap) 8 (Wall a) := fun x hx hw => by
  have h1 : inAccMem a.receipt 240 := by
    have h2 := lay.mR.2
    have h3 : (dataPtr a.receipt).toNat = a.receipt.toNat + ABI.accDataOffset.toNat :=
      lay.mHr.add_toNat (off := ABI.accDataOffset) (by decide)
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    rw [h3, h88] at h2
    exact ⟨lay.mHr.1, by omega⟩
  have hV := lay.mV.add_toNat (off := PvOff.depositCap) (by decide)
  have d1 := lay.dVR
  have d2 := lay.dVO
  unfold inSpan at hx
  simp only [PvOff.depositCap, UInt64.reduceToNat] at hx hV
  rcases hw with ((hR | hO) | hTs) | hTp
  · have := lay.mV.2
    have := h1.2
    unfold inSpan at hR
    unfold spansDisjoint at d1
    simp only [PvOff.size, UInt64.reduceToNat] at hR d1
    omega
  · have := lay.mV.2
    have := lay.mHo.2
    unfold inSpan at hO
    unfold spansDisjoint at d2
    simp only [PvOff.size, UInt64.reduceToNat] at hO d2
    omega
  · have hS := lay.mV.add_toNat (off := PvOff.totalShares) (by decide)
    unfold inSpan at hTs
    simp only [PvOff.totalShares, UInt64.reduceToNat] at hTs hS
    omega
  · have hP := lay.mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    unfold inSpan at hTp
    simp only [PvOff.totalPendingShares, UInt64.reduceToNat] at hTp hP
    omega

theorem vault_wd_flat_dispatch_slot {input : Ptr} {a : Accs} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {s : SvmState} (H : DelayedFlatHyps input a ix progId s)
    (opcode : s.readU8 ix.ptr = 3)
    (hAuth : 0 < (payoutOfFull a ix s).toNat →
      s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch defaultCpiHandler)
    (hDisj : 0 < (payoutOfFull a ix s).toNat →
      ([a.dex, a.vaultPfl, a.vaultAuthPda, a.destTok, a.mint, a.dexVault, a.tokProg]).Pairwise fun x y =>
        x.toNat + 88 + (s.readU64 (x + ABI.accDataLenOffset)).toNat + 10240 ≤ y.toNat ∨
        y.toNat + 88 + (s.readU64 (y + ABI.accDataLenOffset)).toNat + 10240 ≤ x.toNat) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ v.slot = s.slot ∧ DelayedFlatPost a ix s v ∧
      v.readU64 (dataPtr a.vault + PvOff.depositCap) = s.readU64 (dataPtr a.vault + PvOff.depositCap) ∧
      (payoutOfFull a ix s).toNat ≤ (capOf a s).toNat ∧
      (capOf a v).toNat = (capOf a s).toNat - (payoutOfFull a ix s).toNat := by
  have qh : QueueHyp a ix s.slot s := ⟨fun _ => H.pending, fun _ => H.burnLe, fun _ => H.matured⟩
  have safe := flat_safety_nil H.lay H.fresh
  have hdrN := HdrN.ofHdr H.hdr
  have layT := flat_layout_nil H.lay
  have fh := flat_fresh_nil H.fresh H.burn
  have pt := payoutOf_toNat_full a ix s H.burn
  let Post (v : SvmState) : Prop := v.slot = s.slot ∧
    WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a []) x) ∧
    v.readU64 (dataPtr a.vault + PvOff.depositCap) = s.readU64 (dataPtr a.vault + PvOff.depositCap) ∧
    (payoutOfFull a ix s).toNat ≤ (capOf a s).toNat ∧
    (capOf a v).toNat = (capOf a s).toNat - (payoutOfFull a ix s).toNat
  have hFinal : ∃ v, PercolatorVault.handleWithdrawVault input s = .ok () v ∧ Post v := by
    by_cases hz : (payoutOfFull a ix s).toNat = 0
    · refine handleWithdrawVault_full_cps input a [] ix progId s safe hdrN
          (H.room.mono (by omega)) H.align layT H.nav fh H.burn qh (P := Post) fun live u hlive pc hp => ?_
      have hrl : live = payoutOf a ix s := UInt64.toNat_inj.mp (hlive.trans pt.symm)
      subst hrl
      have p0 : payoutOfFull a ix s = 0 := UInt64.toNat_inj.mp hz
      rw [show expectedPayoutOf a ix (payoutOf a ix s) s = payoutOfFull a ix s from by
        unfold payoutOfFull
        rw [livePayoutOf_eq_payoutOf], p0]
      have bd : splBalance u a.destTok = splBalance s a.destTok :=
        readU64_outside_writes pc.frame H.balances.mDest H.balances.avDest
      have bv : splBalance u a.dexVault = splBalance s a.dexVault :=
        readU64_outside_writes pc.frame H.balances.mDexV H.balances.avDexV
      have hCapEq := (capOf_frame_wall H.lay pc.frame).2.2
      obtain ⟨_, _, hu⟩ := pc.plain
      refine ⟨u, cpi_zero a (trailStartOf []) 0 u (fit_wall a ix H.lay s u pc.frame H.burn.fit),
        hu ▸ rfl, ⟨pc.frame.weaken fun _ hx => Or.inl hx, pc.tot, hp, pc.rqf,
          by rw [bd, p0, UInt64.add_zero], by rw [bv, p0, UInt64.sub_zero],
          by rw [bd, hz, Nat.add_zero], by rw [bv, hz, Nat.add_zero], fun hlt => absurd hlt (by omega)⟩,
        readU64_outside_writes pc.frame (inAccMem_sub H.lay.mV (by decide)) (depositCap_avoids_wall a ix H.lay),
        hz ▸ Nat.zero_le _, by rw [hCapEq, hz, Nat.sub_zero]⟩
    · have hpos : 0 < (payoutOfFull a ix s).toNat := Nat.pos_of_ne_zero hz
      have PH := H.payment hpos
      have C := flat_pay_contract (H.core hpos)
      refine handleWithdrawVault_full_cps input a [] ix progId s safe hdrN
          (H.room.mono (by omega)) H.align layT H.nav fh H.burn qh (P := Post) fun live u hlive pc hp => ?_
      have hrl : live = payoutOf a ix s := UInt64.toNat_inj.mp (hlive.trans pt.symm)
      subst hrl
      rw [show expectedPayoutOf a ix (payoutOf a ix s) s = payoutOfFull a ix s from by
        unfold payoutOfFull
        rw [livePayoutOf_eq_payoutOf]]
      have rpos : payoutOfFull a ix s > 0 := UInt64.lt_iff_toNat_lt.mpr hpos
      obtain ⟨m0, sp0, e0⟩ := pc.plain
      have roomU : StackRoom u 1300 := pc.step.room_after (H.room.mono (by omega))
      have HU : CpiMemHTrail a [] (u.readU8 (dataPtr a.vault + PvOff.pdaBump)) u := by
        rw [readU8_outside_writes pc.frame
          (inAccMem_sub H.lay.mV (off := PvOff.pdaBump) (w := 1) (by decide)) (avBump_wall H.lay)]
        exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
      have avFu : ∀ x, CpiFoot u (WViews a []) x → ¬ inSpan a.receipt 240 x ∧ ¬ inSpan a.owner 88 x ∧
          ¬ inSpan (dataPtr a.vault) PvOff.size x := fun x hx =>
        PH.avF x (foot_frame pc.frame (fun y hy => PH.mem y (List.mem_append_left _ hy))
          (fun y hy => PH.avW y (List.mem_append_left _ hy)) hx)
      obtain ⟨v, hv, b1, b2, b1nw, b2nw, gw, f5, ft, P, t, hFrUP, plP, hSpP, _, hBytesT, spec⟩ :=
        hwCpi_trail_run a [] (payoutOfFull a ix s) u rpos PH.hlen roomU PH.mem H.lay.mV
          (fun x hx => by
            have hSl := PH.slots x hx
            unfold CallerAccount at hSl ⊢
            rwa [e0])
          HU (e0 ▸ PH.callerLen) (e0 ▸ PH.noBase) (fun P0 f0 pl0 sp0 => by
            have e56 : (56 : UInt64).toNat = 56 := rfl
            have hRm1 := roomU.1
            have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
            have sub56 : StackStep u P0 56 := by
              unfold StackStep
              rw [sp0, hs]
              omega
            exact C P0 ((pc.frame.trans f0).weaken fun _ hx => hx.elim id False.elim) (pc.plain.trans pl0)
              ((pc.step.trans sub56).mono (by omega)))
      have bd : splBalance u a.destTok = splBalance s a.destTok :=
        readU64_outside_writes pc.frame H.balances.mDest H.balances.avDest
      have bv : splBalance u a.dexVault = splBalance s a.dexVault :=
        readU64_outside_writes pc.frame H.balances.mDexV H.balances.avDexV
      have wV : ∀ {off len : UInt64}, off.toNat + len.toNat ≤ PvOff.size.toNat →
          Avoids (dataPtr a.vault + off) len (CpiFoot u (WViews a [])) := fun {off len} ho x hx hw => by
        have ad := H.lay.mV.add_toNat (off := off) (by omega)
        unfold inSpan at hx
        exact (avFu x hw).2.2 ⟨by omega, by omega⟩
      have mH1 : Avoids (dataPtr a.vault + PvOff.depositCap) 8 (CpiFoot s (WViews a [])) := fun x hx hw => by
        have ad := H.lay.mV.add_toNat (off := PvOff.depositCap) (by decide)
        unfold inSpan at hx
        simp only [PvOff.depositCap, UInt64.reduceToNat] at ad hx
        have hSz : PvOff.size.toNat = 304 := rfl
        exact (PH.avF x hw).2.2 ⟨by omega, by omega⟩
      have hFrS : MemStackOr s v (fun x => Wall a x ∨ CpiFoot s (WViews a []) x) :=
        (pc.frame.trans ft).weaken fun _ hx => hx.elim Or.inl fun hf =>
          Or.inr (foot_frame pc.frame (fun y hy => PH.mem y (List.mem_append_left _ hy))
            (fun y hy => PH.avW y (List.mem_append_left _ hy)) hf)
      have hNavDec := hwCpi_nav_decrement H.lay (H.core hpos).clear (H.core hpos).percMem H.burn.fit
        (hAuth hpos) (hDisj hpos) (H.core hpos).core pc.frame pc.plain hFrUP plP hSpP roomU hBytesT spec
      obtain ⟨_, _, hP⟩ := plP
      exact ⟨v, hv, spec.frame.slotEq.trans (hP ▸ e0 ▸ rfl),
        ⟨hFrS, by rw [readU64_outside_writes ft (inAccMem_sub H.lay.mV (by decide)) (wV (by decide))]
                  exact pc.tot,
          by rw [readU64_outside_writes ft (inAccMem_sub H.lay.mV (by decide)) (wV (by decide))]
             exact hp,
          pc.rqf.frame ft H.lay.mR H.lay.mHr H.lay.mHo (fun x hx hw => (avFu x hw).1 hx)
            (fun x hx hw => (avFu x hw).2.1 hx),
          by rw [b1, bd], by rw [b2, bv],
          by rw [b1, bd, UInt64.toNat_add, Nat.mod_eq_of_lt (bd ▸ b1nw)],
          by rw [b2, bv, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (bv ▸ b2nw)),
                Nat.sub_add_cancel (bv ▸ b2nw)],
          fun _ => ⟨gw, f5⟩⟩,
        readU64_outside_writes hFrS (inAccMem_sub H.lay.mV (by decide)) fun x hx hw =>
          hw.elim (depositCap_avoids_wall a ix H.lay x hx) (mH1 x hx),
        hNavDec.1, hNavDec.2⟩
  obtain ⟨v, hRun, hSlot, hWPost, hDepCap, hPayLe, hNavDec⟩ := hFinal
  exact ⟨v, vault_dispatch_op3_of_handle hdrN opcode hRun, hSlot, ⟨hWPost,
    payoutOfFull_delayed_eq a ix s H.delay, fun hfull =>
      ⟨payoutOfFull_delayed_full_drain a ix s H.delay H.pending hfull, by
        by_cases hcz : s.readU64 (dataPtr a.receipt + PvRecOff.shares) - s.readU64 (ix.ptr + 1) = 0
        · exact hWPost.2.2.2.1.2.1 hcz
        · exact (hWPost.2.2.2.1.2.2 hcz).1 H.pending (hfull ▸ UInt64.le_refl _)⟩⟩,
    hDepCap, hPayLe, hNavDec⟩

end Percolator.Verify.AbstractVaultSovereignDispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSovereignDispatch."
