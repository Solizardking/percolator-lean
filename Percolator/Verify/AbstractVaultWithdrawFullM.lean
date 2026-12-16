import Percolator.Verify.AbstractVaultWithdrawFullL
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
private theorem readU64_eq_of_readU8_span {s s' : SvmState} {p1 p2 : Ptr} {sz off : UInt64}
    (m1 : inAccMem p1 sz.toNat) (_m2 : inAccMem p2 sz.toNat) (ho : off.toNat + 8 ≤ sz.toNat)
    (hByte : ∀ o : UInt64, o.toNat < sz.toNat → s'.readU8 (p2 + o) = s.readU8 (p1 + o)) :
    s'.readU64 (p2 + off) = s.readU64 (p1 + off) := by
  have hb : ∀ k : UInt64, k.toNat < 8 → s'.mem (p2 + (off + k)) = s.mem (p1 + (off + k)) := fun k hk => by
    have := m1.2
    have hok := u64_add_toNat_noWrap (a := off) (b := k) (by omega)
    exact hByte (off + k) (by omega)
  unfold SvmState.readU64 SvmState.readU32
  simp only [u64_add_assoc, UInt64.reduceAdd]
  have h0 := hb 0 (by decide)
  simp only [u64_add_0] at h0
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), hb 4 (by decide),
    hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
/-- Cross-transaction Agave account continuity between post-`RequestWithdrawVault` state `s1` (on `r`)
    and pre-`WithdrawVault` state `s1'` (on freshly serialized transaction accounts `a`): preserves both
    account keys and every data byte of `vault` (`304 B`) and `receipt` (`152 B`). -/
structure CrossTxAccountSync (r : ReqAccs) (a : Accs) (s1 s1' : SvmState) : Prop where
  vaultKey : readPubkey s1' (AccountView.keyPtr a.vault) = readPubkey s1 (AccountView.keyPtr r.vault)
  receiptKey : readPubkey s1' (AccountView.keyPtr a.receipt) = readPubkey s1 (AccountView.keyPtr r.receipt)
  vaultBytes : ∀ off : UInt64, off.toNat < PvOff.size.toNat →
    s1'.readU8 (AccountView.dataPtr a.vault + off) = s1.readU8 (AccountView.dataPtr r.vault + off)
  receiptBytes : ∀ off : UInt64, off.toNat < PvRecOff.size.toNat →
    s1'.readU8 (AccountView.dataPtr a.receipt + off) = s1.readU8 (AccountView.dataPtr r.receipt + off)
theorem CrossTxAccountSync.vaultU64 {r : ReqAccs} {a : Accs} {s1 s1' : SvmState}
    (sync : CrossTxAccountSync r a s1 s1')
    (m1 : inAccMem (AccountView.dataPtr r.vault) PvOff.size.toNat)
    (m2 : inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat)
    (off : UInt64) (ho : off.toNat + 8 ≤ PvOff.size.toNat) :
    s1'.readU64 (AccountView.dataPtr a.vault + off) = s1.readU64 (AccountView.dataPtr r.vault + off) :=
  readU64_eq_of_readU8_span m1 m2 ho sync.vaultBytes
theorem CrossTxAccountSync.receiptU64 {r : ReqAccs} {a : Accs} {s1 s1' : SvmState}
    (sync : CrossTxAccountSync r a s1 s1')
    (m1 : inAccMem (AccountView.dataPtr r.receipt) PvRecOff.size.toNat)
    (m2 : inAccMem (AccountView.dataPtr a.receipt) PvRecOff.size.toNat)
    (off : UInt64) (ho : off.toNat + 8 ≤ PvRecOff.size.toNat) :
    s1'.readU64 (AccountView.dataPtr a.receipt + off) = s1.readU64 (AccountView.dataPtr r.receipt + off) :=
  readU64_eq_of_readU8_span m1 m2 ho sync.receiptBytes
theorem reqPost_vaultU64_lo {r : ReqAccs} {ix : LeanSVM.ByteSlice} {mkts : List AccountView}
    {s0 s1 : SvmState} (rp : ReqPost r ix s0 s1) (layR : ReqLay r ix mkts)
    (off : UInt64) (ho : off.toNat + 8 ≤ 296) :
    s1.readU64 (AccountView.dataPtr r.vault + off) = s0.readU64 (AccountView.dataPtr r.vault + off) := by
  have eV : PvOff.size.toNat = 304 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have eP : PvOff.totalPendingShares.toNat = 296 := rfl
  refine CpiBufAuto.readU64_outside_writes rp.1 (inAccMem_sub layR.mV (off := off) (w := 8) (by omega))
    fun x hx hw => hw.elim
      (av_same_sub layR.mV (by omega) (by decide) (Or.inl (by omega)) x hx)
      (av_disj_sub layR.mV layR.mR layR.dVR (o1 := off) (w1 := 8) (o2 := 88) (w2 := 64)
        (by omega) (by decide) x hx)
theorem reqPost_receiptU64_lo {r : ReqAccs} {ix : LeanSVM.ByteSlice} {mkts : List AccountView}
    {s0 s1 : SvmState} (rp : ReqPost r ix s0 s1) (layR : ReqLay r ix mkts)
    (off : UInt64) (ho : off.toNat + 8 ≤ 88) :
    s1.readU64 (AccountView.dataPtr r.receipt + off) = s0.readU64 (AccountView.dataPtr r.receipt + off) := by
  have eR : PvRecOff.size.toNat = 152 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  refine CpiBufAuto.readU64_outside_writes rp.1 (inAccMem_sub layR.mR (off := off) (w := 8) (by omega))
    fun x hx hw => hw.elim
      (av_disj_sub_symm layR.mR layR.mV layR.dVR (o1 := off) (w1 := 8)
        (o2 := PvOff.totalPendingShares) (w2 := 8) (by omega) (by decide) x hx)
      (av_same_sub layR.mR (by omega) (by decide) (Or.inl (by omega)) x hx)
/-- Path 1 (Full cross-tx 2-step composition for `0 ≤ k ≤ 8` markets): constructive `RequestWithdrawVault`
    at `s0` (`withdrawDelaySlots > 0`) on tx buffer `inputR`, cross-tx Agave account-database continuity
    (`CrossTxAccountSync r a s1 s1'`) into freshly serialized matured tx state `s1'` (`inputW`,
    `s1'.slot ≥ s0.slot + withdrawDelaySlots`), and constructive `WithdrawVault` at `s1'` paying
    `min (live, floor (burn * exitCapAtReq / reqShares))`, clearing the queue and restoring
    `vault.totalPendingShares` when `burn = reqShares`. -/
theorem vault_delayed_request_and_withdraw_succeeds {nAccounts : UInt64}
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
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (C : 0 < (payoutOfFull a ixW s1').toNat → PayContractTrail a mktsW (payoutOfFull a ixW s1') s1') :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      handleWithdrawVault inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ CpiFoot s1' (WViews a mktsW) x) ∧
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
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  obtain ⟨s1, hs1, rp⟩ := handleRequestWithdrawVault_delayed_exists inputR r mktsR ixR progIdR s0
    hDelay hdrR roomR alignR layR rh fhR
  have sync := hSync s1 hs1 rp
  have kDel := (sync.vaultU64 layR.mV layT.toLay.mV PvOff.withdrawDelaySlots (by decide)).trans
    (reqPost_vaultU64_lo rp layR PvOff.withdrawDelaySlots (by decide))
  have hPend' := (sync.receiptU64 layR.mR layT.toLay.mR PvRecOff.pendingWithdrawShares (by decide)).trans rp.2.2.1
  have kCap := sync.receiptU64 layR.mR layT.toLay.mR PvRecOff.exitCapPayout (by decide)
  have kTotPend := sync.vaultU64 layR.mV layT.toLay.mV PvOff.totalPendingShares (by decide)
  have g17 := hdrR.g17
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g17
  obtain ⟨v, hv, wp, hpay, hclr⟩ := handleWithdrawVault_delayed_exists inputW a mktsW ixW progIdW s1'
    (kDel.symm ▸ hDelay) (hPend'.symm ▸ g17.1.1.1) (hPend'.symm ▸ hBurnLeReq)
    ((sync.receiptU64 layR.mR layT.toLay.mR PvRecOff.withdrawUnlockSlot (by decide)).symm ▸ rp.2.2.2.1.symm ▸
      hMatured) safe hdrW roomW alignW layT nhW fhW hB1W BH PH C
  refine ⟨s1, v, hs1, rp, sync, hv, wp, by rw [hpay, hPend', kCap, rp.2.2.2.2.2.1], fun hfull => ?_⟩
  obtain ⟨-, c1, c2, c3, c4⟩ := hclr (hfull.trans hPend'.symm)
  refine ⟨c1, c2, c3, c4, ?_⟩
  rw [wp.2.2.1, hfull.trans hPend'.symm, if_t (UInt64.le_refl _), hPend', kTotPend, rp.2.2.2.2.2.2]
  exact UInt64.toNat_inj.mp (by
    rw [u64_sub_toNat_noWrap (by rw [u64_add_toNat_noWrap rh.fitPend]
                                 omega), u64_add_toNat_noWrap rh.fitPend]
    omega)
/-- Path 1 (Positive-payout cross-tx composition): executes `RequestWithdrawVault` on `s0` (`inputR`,
    `withdrawDelaySlots > 0`), syncs post-request `vault` (`304 B`) and `receipt` (`152 B`) account bytes and
    keys into a freshly serialized matured tx buffer `s1'` (`inputW`, `s1'.slot ≥ s0.slot + delay`), derives
    `NavHyp`, `QueueHyp`, and share-burn invariants automatically from `s0` + `CrossTxAccountSync`, and executes
    `WithdrawVault` with `0 < payoutOfFull a ixW s1'`, debiting `dexVault`, crediting `destTok`, enforcing the
    `5 × IM` gate, and restoring queue & `vault.totalPendingShares` on full drain. -/
theorem vault_delayed_request_and_withdraw_pos_cross_tx {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1')
    (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW)
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hBurnPos : 0 < s1'.readU64 (ixW.ptr + 1))
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (fitU0 : (s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.lastDepositSlot)).toNat +
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.lockupSlots)).toNat < 2 ^ 64)
    (lock1 : decide (s1'.slot ≥ s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.lastDepositSlot) +
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.lockupSlots)) = true)
    (pre1 : (s1'.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 ||
      decide (s1'.slot > s0.readU64 (AccountView.dataPtr r.receipt + PvRecOff.lastDepositSlot))) = true)
    (fitLam : s1'.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - s1'.readU64 (ixW.ptr + 1) = 0 →
      (s1'.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (s1'.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (hPosPay : 0 < (payoutOfFull a ixW s1').toNat)
    (BH : BalHyps a) (PH : PayHypsTrail a mktsW s1')
    (C : PayContractTrail a mktsW (payoutOfFull a ixW s1') s1') :
    ∃ s1 v,
      handleRequestWithdrawVault inputR s0 = .ok () s1 ∧
      ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧
      handleWithdrawVault inputW s1' = .ok () v ∧
      WithdrawPostFull a ixW s1' v (fun x => Wall a x ∨ CpiFoot s1' (WViews a mktsW) x) ∧
      0 < (payoutOfFull a ixW s1').toNat ∧
      (splBalance s1' a.destTok).toNat < (splBalance v a.destTok).toNat ∧
      (splBalance v a.dexVault).toNat < (splBalance s1' a.dexVault).toNat ∧
      GateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      FiveImGateWords v.readU64 (AccountView.dataPtr a.vaultPfl) ∧
      (s1'.readU64 (ixW.ptr + 1) = s0.readU64 (ixR.ptr + 1) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0 ∧
        v.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
          s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)) := by
  obtain ⟨s1, hs1, rp⟩ := handleRequestWithdrawVault_delayed_exists inputR r mktsR ixR progIdR s0
    hDelay hdrR roomR alignR layR rh fhR
  have sync := hSync s1 hs1 rp
  have lay := layT.toLay
  have rEq {off : UInt64} (ho : off.toNat + 8 ≤ 88) :=
    (sync.receiptU64 layR.mR lay.mR off (by have : PvRecOff.size.toNat = 152 := rfl
                                            omega)).trans (reqPost_receiptU64_lo rp layR off ho)
  have vEq {off : UInt64} (ho : off.toNat + 8 ≤ 296) :=
    (sync.vaultU64 layR.mV lay.mV off (by have : PvOff.size.toNat = 304 := rfl
                                          omega)).trans (reqPost_vaultU64_lo rp layR off ho)
  have eLastDep := rEq (off := PvRecOff.lastDepositSlot) (by decide)
  have eLockSlots := vEq (off := PvOff.lockupSlots) (by decide)
  have nhW : NavHyp a ixW s1'.slot s1' := by
    refine ⟨eLastDep.symm ▸ eLockSlots.symm ▸ fitU0, eLastDep.symm ▸ eLockSlots.symm ▸ lock1,
      eLastDep.symm ▸ pre1, ?_⟩
    rw [(sync.receiptU64 layR.mR lay.mR PvRecOff.pendingWithdrawShares (by decide)).trans rp.2.2.1,
      (sync.vaultU64 layR.mV lay.mV PvOff.totalPendingShares (by decide)).trans rp.2.2.2.2.2.2]
    have hnw := u64_add_toNat_noWrap rh.fitPend
    have hle := UInt64.le_iff_toNat_le.mp hBurnLeReq
    split
    all_goals omega
  have hB1W : B1HypFull a ixW s1' := by
    refine ⟨?_, fitLam, fhW.fitCap⟩
    have g17 := hdrR.g17
    simp only [Bool.and_eq_true, decide_eq_true_eq] at g17 ⊢
    obtain ⟨⟨⟨-, hReqLeSh⟩, hShLeTot⟩, hDead⟩ := g17
    rw [rEq (off := PvRecOff.shares) (by decide), vEq (off := PvOff.totalShares) (by decide)]
    have h1 := UInt64.le_iff_toNat_le.mp (UInt64.le_trans hReqLeSh hShLeTot)
    have h2 := UInt64.le_iff_toNat_le.mp hBurnLeReq
    have hs1 := u64_sub_toNat_noWrap h1
    have hs2 := u64_sub_toNat_noWrap (by omega : (s1'.readU64 (ixW.ptr + 1)).toNat ≤
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat)
    have hdNat := UInt64.le_iff_toNat_le.mp hDead
    exact ⟨⟨⟨hBurnPos, UInt64.le_trans hBurnLeReq hReqLeSh⟩, hShLeTot⟩, UInt64.le_iff_toNat_le.mpr (by omega)⟩
  obtain ⟨s1b, v, hs1b, rpb, syncb, hv, wp, _, hclr⟩ :=
    vault_delayed_request_and_withdraw_succeeds inputR inputW r a mktsR mktsW ixR ixW progIdR progIdW s0 s1'
      hDelay hdrR roomR alignR layR rh fhR hMatured hBurnLeReq hSync safe hdrW roomW alignW layT nhW fhW hB1W BH
      (fun _ => PH) (fun _ => C)
  obtain ⟨hgw, h5⟩ := wp.2.2.2.2.2.2.2.2 hPosPay
  exact ⟨s1b, v, hs1b, rpb, syncb, hv, wp, hPosPay, by have := wp.2.2.2.2.2.2.1
                                                       omega, by have := wp.2.2.2.2.2.2.2.1
                                                                 omega, hgw, h5, hclr⟩
/-- Path 2 (`n = 12 + 2 * k` accounts with `1 ≤ k ≤ 8` open LP legs while the `5 × IM` gate holds): constructive
    forward theorem directly on the entire `PercolatorVault.handleWithdrawVault` handler for BOTH immediate
    (`withdrawDelaySlots == 0`) and matured queued (`withdrawDelaySlots > 0`) vaults. Executes the `7 + k`
    Core `WithdrawCollateral` CPI, checks the compiled `5 × IM` exit gate (`FiveImGateWords` / `GateWords`),
    and updates vault & receipt accounting cleanly. -/
theorem handleWithdrawVault_open_lp_exists {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (C5 : 0 < (payoutOfFull a ix s).toNat → PayContractTrail5x a mkts (payoutOfFull a ix s) s) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) := by
  obtain ⟨v, hv, wp⟩ := handleWithdrawVault_full_exists input a mkts ix progId s safe hdr room align layT
    nh fh h qh BH PH
    (fun hp => (C5 hp).toPayContractTrail)
  exact ⟨v, hv, hOpen.1, wp⟩
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
