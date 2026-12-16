import Percolator.Verify.AbstractVaultWithdrawFullK
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
theorem CoreVaultWithdrawTrailPaymentContract5x.toContract {s : SvmState}
    {percProg dex vaultPfl pda destTok mint dexVault tokProg : AccountView}
    {mkts : List AccountView} {amount : UInt64}
    (h : CoreVaultWithdrawTrailPaymentContract5x s percProg dex vaultPfl pda destTok mint dexVault
      tokProg mkts amount) :
    CoreVaultWithdrawTrailPaymentContract s percProg dex vaultPfl pda destTok mint dexVault
      tokProg mkts amount := by
  intro u hu hinv hbytes hpriv
  obtain ⟨prop, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := h u hu hinv hbytes hpriv
  exact ⟨prop, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10.toGateWords⟩
/-- Caller-stable Core payment contract using explicit `5 × totalIm ≤ postEquity` postcondition. -/
def PayContractTrail5x (a : Accs) (mkts : List AccountView) (pay : UInt64) (s : SvmState) : Prop :=
  ∀ P, MemStackOr s P (Wall a) → Plain s P → StackStep s P 592 →
    CoreVaultWithdrawTrailPaymentContract5x P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts pay
theorem PayContractTrail5x.toPayContractTrail {a : Accs} {mkts : List AccountView} {pay : UInt64} {s : SvmState}
    (h : PayContractTrail5x a mkts pay s) : PayContractTrail a mkts pay s :=
  fun P f pl st => (h P f pl st).toContract
theorem hwCpi_trail_run (a : Accs) (mkts : List AccountView) (pay : UInt64) (u : SvmState)
    (hp : pay > 0) (hlen : mkts.length ≤ 8) (room : StackRoom u 1300)
    (mem : ∀ x ∈ WHdrs a mkts, inAccMem x 88) (mV : inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat)
    (callerSlots : ∀ x ∈ WViews a mkts, CallerAccount u x)
    (H : CpiMemHTrail a mkts (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u)
    (callerLen : u.callerProgramId.length = 32) (noBase : u.cpiBaselineMem = none)
    (C : ∀ P, MemStackOr u P (fun _ => False) → Plain u P → P.stackSp = u.stackSp - 56 →
      CoreVaultWithdrawTrailPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts pay) :
    ∃ v, hwCpi a pay (trailStartOf mkts) (UInt64.ofNat mkts.length) u = .ok () v ∧
      splBalance v a.destTok = splBalance u a.destTok + pay ∧
      splBalance v a.dexVault = splBalance u a.dexVault - pay ∧
      (splBalance u a.destTok).toNat + pay.toNat < 2 ^ 64 ∧
      pay.toNat ≤ (splBalance u a.dexVault).toNat ∧
      GateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      FiveImGateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      MemStackOr u v (CpiFoot u (WViews a mkts)) ∧
      ∃ P t, MemStackOr u P (fun _ => False) ∧ Plain u P ∧ P.stackSp = u.stackSp - 56 ∧
        t.txDataAllocated = P.txDataAllocated ∧
        memReadBytes t.mem ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
          a.dexVault a.tokProg mkts).call.inv t).dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes pay ∧
        CpiForwardSpec P t v (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
          a.dexVault a.tokProg mkts).call a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
          (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
          (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views 1208 := by
  have r56 : StackRoom u 56 := room.mono (by omega)
  have fr := stk7_frame a u r56
  have HP : CpiMemHTrail a mkts ((stk7 a u).readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) (stk7 a u) := by
    rw [rd8_sub fr mV av_false (off := PvOff.pdaBump) (by decide)]
    exact H.frame fr (stk7_plain a u) mem (fun _ _ => av_false)
  have e56 : (56 : UInt64).toNat = 56 := rfl
  have r1 := room.1
  have hs : (u.stackSp - 56).toNat = u.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
  have vkm := CpiBufAuto.inAccMem_hdr_key (mem a.vault (by simp [WHdrs]))
  obtain ⟨sPost, hrun, b1, b2, b1nw, b2nw, gw, fp, ⟨t, allocated, bytes, spec⟩⟩ :=
    cpiVaultTransfer7_trail_committed_exists (s := stk7 a u) (accs7 := u.stackSp - 56)
      (vk := AccountView.keyPtr a.vault) (amount := pay) (mkts := mkts)
      (stk7_table a u r56) hlen ⟨by
        change 1208 ≤ (u.stackSp - 56).toNat
        omega, by
        have := room.2
        change (u.stackSp - 56).toNat ≤ _
        omega⟩
      (UInt64.lt_iff_toNat_lt.mpr (by
        change 1208 < (u.stackSp - 56).toNat
        omega))
      (fun x hx => mem x (List.mem_append_left _ hx)) (mem a.percProg (by simp [WHdrs])) callerSlots
      HP.nodup HP.wDex HP.wPfl HP.wDest HP.wDexV HP.hnd HP.hc vkm.1 (by
        have := vkm.2
        omega)
      callerLen HP.pdaEq HP.offCurve noBase HP.link HP.geom (C _ fr (stk7_plain a u) rfl)
  have sd : splBalance (stk7 a u) a.destTok = splBalance u a.destTok :=
    CpiBufAuto.readU64_outside_writes fr (bal_mem (mem _ (List.mem_append_left _ (inW _ (by simp))))
      (H.geom.span a.destTok (inW _ (by simp))) H.geom.dFit) av_false
  have sv : splBalance (stk7 a u) a.dexVault = splBalance u a.dexVault :=
    CpiBufAuto.readU64_outside_writes fr (bal_mem (mem _ (List.mem_append_left _ (inW _ (by simp))))
      (H.geom.span a.dexVault (inW _ (by simp))) H.geom.vFit) av_false
  exact ⟨sPost, by rw [hwCpi_eq a pay _ _ u hp]
                   exact (bind_ok_iff ..).mpr ⟨(), sPost, hrun, hwGate_pos a pay sPost gw⟩,
    by rw [b1, sd], by rw [b2, sv], sd ▸ b1nw, sv ▸ b2nw, gw,
    AbstractVaultWithdrawPricing.FiveImGateWords.iff_gateWords.mpr gw,
    (fr.trans fp).weaken fun x hx => hx.elim False.elim fun ⟨y, hy, h1, h2⟩ =>
      ⟨y, hy, h1, (hdr_dlen_eq fr (mem y (List.mem_append_left _ hy)) av_false) ▸ h2⟩,
    ⟨stk7 a u, t, fr, stk7_plain a u, rfl, allocated, bytes, spec⟩⟩
/-- Post-state of generalized `PercolatorVault.handleWithdrawVault` covering queued receipt updates,
    `totalPendingShares` decrement, non-wrapping token transfers, and positive-payout `5 × IM` exit gate. -/
def WithdrawPostFull (a : Accs) (ix : LeanSVM.ByteSlice) (s v : SvmState) (F : Ptr → Prop) : Prop :=
  MemStackOr s v F ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
  v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
    s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
      (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
        else s.readU64 (ix.ptr + 1)) ∧
  RecQueueFacts a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) s v ∧
  splBalance v a.destTok = splBalance s a.destTok + payoutOfFull a ix s ∧
  splBalance v a.dexVault = splBalance s a.dexVault - payoutOfFull a ix s ∧
  (splBalance v a.destTok).toNat = (splBalance s a.destTok).toNat + (payoutOfFull a ix s).toNat ∧
  (splBalance v a.dexVault).toNat + (payoutOfFull a ix s).toNat = (splBalance s a.dexVault).toNat ∧
  (0 < (payoutOfFull a ix s).toNat →
    GateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
    FiveImGateWords v.readU64 (AccountView.dataPtr a.vaultPfl))
theorem payoutOf_toNat_full (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) (h : B1HypFull a ix s) :
    (payoutOf a ix s).toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
      (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat := by
  have hb := h.hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  exact AbstractVaultWithdrawPricing.prorate_nat (UInt64.le_trans hb.1.1.2 hb.1.2) _
theorem payoutOfFull_le_live (a : Accs) (ix : LeanSVM.ByteSlice) (s : SvmState) :
    (payoutOfFull a ix s).toNat ≤ (payoutOf a ix s).toNat := by
  rw [quote_eq]
  exact UInt64.le_iff_toNat_le.mp (quoteAt a ix s).le_live
theorem avBump_wall {a : Accs} {ix : LeanSVM.ByteSlice} (lay : Lay a ix) :
    CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.pdaBump) 1 (Wall a) := fun x hx hw => by
  obtain ⟨-, mV, mR, mHr, mHo, -, -, -, -, -, -, dVR, dVO, -⟩ := lay
  have mR240 := inAccMem_rec240 mHr mR
  rcases hw with ((h | h) | h) | h
  · exact av_disj_sub mV mR240 dVR (o1 := PvOff.pdaBump) (w1 := 1) (o2 := 0) (w2 := 240)
      (by decide) (by decide) x hx (by simpa only [u64_add_0] using h)
  · exact av_disj_sub mV mHo dVO (o1 := PvOff.pdaBump) (w1 := 1) (o2 := 0) (w2 := 88)
      (by decide) (by decide) x hx (by simpa only [u64_add_0] using h)
  all_goals exact av_same_sub mV (by decide) (by decide) (by decide) x hx h
theorem settleWithdrawal {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    {k q : Nat} (ready : Ready a nAccounts (trailStartOf mkts) (UInt64.ofNat mkts.length) s.slot k s)
    (cost : QueueBudget a s q) (bound : k + q ≤ 456)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → ∀ P, MemStackOr s P (Wall a) → Plain s P →
      StackStep s P (40 + (40 + k + q) + 56) →
      CoreVaultWithdrawTrailPaymentContract P a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts (payoutOfFull a ix s)) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  have pt := payoutOf_toNat_full a ix s h
  refine withdrawPrefix input a mkts ix progId s ready cost hdr (room.mono (by omega)) align lay nh h qh
    (P := fun v => WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x))
    fun live u hlive pc hp => ?_
  obtain rfl : live = payoutOf a ix s := UInt64.toNat_inj.mp (hlive.trans pt.symm)
  rw [show expectedPayoutOf a ix (payoutOf a ix s) s = payoutOfFull a ix s from by
    unfold payoutOfFull
    rw [livePayoutOf_eq_payoutOf]]
  have bd : splBalance u a.destTok = splBalance s a.destTok :=
    CpiBufAuto.readU64_outside_writes pc.frame BH.mDest BH.avDest
  have bv : splBalance u a.dexVault = splBalance s a.dexVault :=
    CpiBufAuto.readU64_outside_writes pc.frame BH.mDexV BH.avDexV
  by_cases hz : (payoutOfFull a ix s).toNat = 0
  · have p0 : payoutOfFull a ix s = 0 := UInt64.toNat_inj.mp hz
    rw [p0]
    exact ⟨u, cpi_zero a (trailStartOf mkts) (UInt64.ofNat mkts.length) u (fit_wall a ix lay s u pc.frame h.fit),
      pc.frame.weaken fun _ hx => Or.inl hx, pc.tot, hp, pc.rqf,
      by rw [bd, p0, UInt64.add_zero], by rw [bv, p0, UInt64.sub_zero],
      by rw [bd, hz, Nat.add_zero], by rw [bv, hz, Nat.add_zero], fun hlt => absurd hlt (by omega)⟩
  have hpos := Nat.pos_of_ne_zero hz
  have PH := PH hpos
  have C := C hpos
  have rpos : payoutOfFull a ix s > 0 := UInt64.lt_iff_toNat_lt.mpr hpos
  obtain ⟨m0, sp0, e0⟩ := pc.plain
  have roomU : StackRoom u 1300 := pc.step.room_after (room.mono (by omega))
  have HU : CpiMemHTrail a mkts (u.readU8 (AccountView.dataPtr a.vault + PvOff.pdaBump)) u := by
    rw [CpiBufAuto.readU8_outside_writes pc.frame (inAccMem_sub lay.mV (off := PvOff.pdaBump) (w := 1) (by decide))
      (avBump_wall lay)]
    exact PH.mems.frame pc.frame pc.plain PH.mem PH.avW
  have ff := fun x => foot_frame pc.frame (fun y hy => PH.mem y (List.mem_append_left _ hy))
    (fun y hy => PH.avW y (List.mem_append_left _ hy)) (x := x)
  have avFu := fun x hx => PH.avF x (ff x hx)
  obtain ⟨v, hv, b1, b2, b1nw, b2nw, gw, f5, ft, _⟩ := hwCpi_trail_run a mkts (payoutOfFull a ix s) u rpos PH.hlen
    roomU PH.mem lay.mV (e0 ▸ PH.slots) HU (e0 ▸ PH.callerLen) (e0 ▸ PH.noBase) fun P f pl sp =>
      C P ((pc.frame.trans f).weaken fun _ hx => hx.elim id False.elim) (pc.plain.trans pl) (pc.step.trans (by
        have e56 : (56 : UInt64).toNat = 56 := rfl
        have r1 := roomU.1
        unfold StackStep
        rw [sp, u64_sub_toNat_noWrap (by omega)]
        omega))
  have wV : ∀ {off len : UInt64}, off.toNat + len.toNat ≤ PvOff.size.toNat →
      CpiBufAuto.Avoids (AccountView.dataPtr a.vault + off) len (CpiFoot u (WViews a mkts)) := fun {off len} ho =>
    av_sub_acc lay.mV (fun x hx hw => (avFu x hw).2.2 hx) ho
  exact ⟨v, hv, (pc.frame.trans ft).weaken fun _ hx => hx.elim Or.inl fun hf =>
      Or.inr (ff _ hf),
    (CpiBufAuto.readU64_outside_writes ft (inAccMem_sub lay.mV (by decide)) (wV (by decide))).trans pc.tot,
    (CpiBufAuto.readU64_outside_writes ft (inAccMem_sub lay.mV (by decide)) (wV (by decide))).trans hp,
    pc.rqf.frame ft lay.mR lay.mHr lay.mHo (fun x hx hw => (avFu x hw).1 hx) (fun x hx hw => (avFu x hw).2.1 hx),
    by rw [b1, bd], by rw [b2, bv],
    by rw [b1, bd, UInt64.toNat_add, Nat.mod_eq_of_lt (bd ▸ b1nw)],
    by rw [b2, bv, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (bv ▸ b2nw)),
           Nat.sub_add_cancel (bv ▸ b2nw)],
    fun _ => ⟨gw, f5⟩⟩
/-- Unified constructive theorem for `PercolatorVault.handleWithdrawVault` across both zero and positive
    payouts, `0 ≤ k ≤ 8` trailing market accounts, and immediate (`delay = 0`) or matured queued (`delay > 0`)
    withdrawals. -/
theorem handleWithdrawVault_full_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  exact settleWithdrawal input a mkts ix progId s (checkedMarkets layT fh safe) (q := 8) (Or.inl rfl) (by decide)
    hdr room align layT.toLay nh h qh BH PH C
/-- Generalized positive-payout withdrawal theorem (`0 ≤ k ≤ 8` markets, immediate or matured queue). -/
theorem handleWithdrawVault_full_pos_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (hpos : 0 < (payoutOfFull a ix s).toNat)
    (BH : BalHyps a) (PH : PayHypsTrail a mkts s) (C : PayContractTrail a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  have _ := hpos
  exact handleWithdrawVault_full_exists input a mkts ix progId s safe hdr room align layT nh fh h qh BH
    (fun _ => PH) (fun _ => C)
/-- Path 1 (Step 2): constructive matured-queue `PercolatorVault.handleWithdrawVault` when `withdrawDelaySlots > 0`
    and `s.slot ≥ receipt.withdrawUnlockSlot`: pays `min (live, floor (burn * exitCapPayout / pending))`,
    decrements `vault.totalShares` & `vault.totalPendingShares` & `receipt.pendingWithdrawShares`, and clears the
    exit queue when `burn = pendingWithdrawShares`. -/
theorem handleWithdrawVault_delayed_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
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
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  have qh : QueueHyp a ix s.slot s := ⟨fun _ => hPendPos, fun _ => hBurnLe, fun _ => hMatured⟩
  obtain ⟨v, hv, wp⟩ := handleWithdrawVault_full_exists input a mkts ix progId s safe hdr room align layT
    nh fh h qh BH PH C
  refine ⟨v, hv, wp, payoutOfFull_delayed_eq a ix s hDelay, fun hfull =>
    ⟨payoutOfFull_delayed_full_drain a ix s hDelay hPendPos hfull, ?_⟩⟩
  by_cases hz : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s.readU64 (ix.ptr + 1) = 0
  · exact wp.2.2.2.1.2.1 hz
  · exact (wp.2.2.2.1.2.2 hz).1 hPendPos (hfull ▸ UInt64.le_refl _)
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
