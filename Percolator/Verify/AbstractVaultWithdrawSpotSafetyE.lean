import Percolator.Verify.AbstractVaultWithdrawSpotSafetyD
namespace Percolator.Verify.AbstractVaultWithdrawSpotSafety
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.WireAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractExactVaultSpecFrame (nav_frame)
open Percolator.Verify.AbstractCpiWitnessKit (checkedResult checkedResult_ok stepPost)
open Percolator.Verify.AbstractVaultWithdrawWitness
open Percolator.Verify.TypedVaultSpotAlignedSufficiency
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawFull
  Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawCpi MathSpecs in
/-- Actual settlement safety under the full account-layout and Core payment contracts.
    The payout is the non-wrapping SPL delta in the given execution's final state.
    Exposure comes from all eight input portfolio entries, including ADL-adjusted raw basis. -/
theorem handleWithdrawVault_payout_le_spot_equity {n : UInt64} {input : Ptr} {s t : SvmState}
    (a : Accs) (mkts : List AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (run : handleWithdrawVault input s = .ok () t)
    (safe : WithdrawSafety a mkts n s) (hdr : HdrN n input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (b1 : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (bh : BalHyps a)
    (ph : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (payment : 0 < (payoutOfFull a ix s).toNat → PayContractTrail a mkts (payoutOfFull a ix s) s) :
    WithdrawPostFull a ix s t (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
    let total := (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
    let burn := total - (t.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
    let nav := (capOf a s).toNat
    let live := burn * nav / total
    let delay := s.readU64 (a.vault.dataPtr + PvOff.withdrawDelaySlots)
    let payout := (splBalance t a.destTok).toNat - (splBalance s a.destTok).toNat
    burn = (s.readU64 (ix.ptr + 1)).toNat ∧
    payout = (payoutOfFull a ix s).toNat ∧
    payout = (expectedPayoutOf a ix (UInt64.ofNat live) s).toNat ∧
    (delay = 0 → payout = live) ∧ payout ≤ live ∧
    ∃ ctx slot cap freshNav pre navOut aligned countState k mc,
      loadFreshPvNav a.vault.dataPtr a.vaultPfl a.percProg ctx slot 0 pre = .ok (cap, freshNav) navOut ∧
      pvCheckDepositSpotAligned a.vault.dataPtr a.vaultPfl a.percProg ctx true navOut = .ok () aligned ∧
      SymFrame (fun p => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 p) s pre ∧
      SymFrame (fun p => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 p) s navOut ∧
      navOut.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) = s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) ∧
      pvDepositMktCount a.vault.dataPtr a.vaultPfl (n - 1) countState = .ok k countState ∧
      (if n > 11 then nextCursor a.percProg else pure 0) countState = .ok mc countState ∧
      navOut.readU64 ctx = mc ∧ navOut.readU64 (ctx + 16) = k ∧
      (s.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) ≠ 0 →
        ∃ amm feed clockSlot ts sM sF legs,
          pvSkipAccounts (navOut.readU64 ctx) (navOut.readU64 (ctx + 16)) navOut = .ok amm sM ∧
          nextCursor amm sM = .ok feed sM ∧
          OracleAdapter.getClockSlotAndTs sM = .ok (clockSlot, ts) sF ∧
          PortfolioSpotTrace s a.vaultPfl a.vault.dataPtr (dataPtr amm) a.percProg clockSlot ts
            (navOut.readU64 (ctx + 16)).toNat (navOut.readU64 ctx) feed sF legs ∧
          spotEquity nav legs = nav ∧ payout * total ≤ burn * spotEquity nav legs ∧
          (total - burn) * spotEquity nav legs ≤ total * (spotEquity nav legs - payout)) := by
  obtain ⟨v, hv, post⟩ := handleWithdrawVault_full_exists input a mkts ix progId s safe hdr room align
    lay nh fh b1 qh bh ph payment
  obtain rfl : t = v := SvmStep.ok.inj (run.symm.trans hv) |>.2
  have hb := b1.hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have le := UInt64.le_trans hb.1.1.2 hb.1.2
  have leN := UInt64.le_iff_toNat_le.mp le
  have totalPos := Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hb.1.1.1) leN
  have burnEq : (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat -
      (t.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat = (s.readU64 (ix.ptr + 1)).toNat := by
    rw [post.2.1, UInt64.toNat_sub_of_le _ _ le]
    omega
  have delta : (splBalance t a.destTok).toNat - (splBalance s a.destTok).toNat =
      (payoutOfFull a ix s).toNat := by
    have he := post.2.2.2.2.2.2.1
    omega
  have liveEq := payoutOf_toNat_full a ix s b1
  change (payoutOf a ix s).toNat = (s.readU64 (ix.ptr + 1)).toNat * (capOf a s).toNat /
    (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat at liveEq
  have bound := payoutOfFull_le_live a ix s
  obtain ⟨n', vault, ix', progId', receipt, owner, dest, dex, pfl, auth, mint, dv, tok, perc,
    ctx, slot, cap, nav, pre, navOut, aligned, hp, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10,
    hNav, hSpot, spec, hFramePre, hFrameNav, hRead, _, hInputOpen,
    countState, k, mc, _, hCount, hCursor, _, _, _, hMc, hK⟩ :=
      handleWithdrawVault_open_requires_spot_aligned run room.1
  cases hdr.hp.symm.trans hp
  cases hdr.c1.symm.trans hc1
  cases hdr.c2.symm.trans hc2
  cases hdr.c3.symm.trans hc3
  cases hdr.c4.symm.trans hc4
  cases hdr.c5.symm.trans hc5
  cases hdr.c6.symm.trans hc6
  cases hdr.c7.symm.trans hc7
  cases hdr.c8.symm.trans hc8
  cases hdr.c9.symm.trans hc9
  cases hdr.c10.symm.trans hc10
  have mIm := SlotFrameAuto.inAccMem_sub lay.toLay.mP (off := PflOff.totalIm) (len := 8) (by decide)
  have hIm := hRead _ (Nat.le_trans room.2 mIm.1) (Nat.le_of_lt mIm.2)
    (lay.toLay.dVP.elim
      (fun hd => SlotFrameAuto.av_disj_sub_symm lay.toLay.mV lay.toLay.mP hd (by decide) (by decide))
      (fun hd => SlotFrameAuto.av_disj_sub lay.toLay.mP lay.toLay.mV hd (by decide) (by decide)))
  refine ⟨post, ?_⟩
  dsimp only
  rw [burnEq, delta]
  refine ⟨rfl, rfl, ?_, ?_, ?_, ctx, slot, cap, nav, pre, navOut, aligned, countState, k, mc,
    hNav, hSpot, hFramePre, hFrameNav, hIm, hCount, hCursor, hMc, hK, ?_⟩
  · rw [← liveEq]
    simp only [payoutOfFull, livePayoutOf_eq_payoutOf, UInt64.ofNat_toNat]
  · intro hz
    rw [payoutOfFull_flat_eq a ix s hz, liveEq]
  · simpa only [liveEq] using bound
  · intro hopen
    obtain ⟨amm, feed, clk, ts, sM, sF, skip, _, _, _, _, cursor, clock, _, _, pairs⟩ := spec (by rwa [hIm])
    obtain ⟨legs, trace, ha⟩ := checked_portfolio_valuation s a.vaultPfl pairs
    have eq := spot_equity_eq_mark_nav (capOf a s).toNat legs ha
    refine ⟨amm, feed, clk, ts, sM, sF, legs, skip, cursor, clock, trace, eq, ?_⟩
    rw [eq]
    apply withdrawal_pool_bounds _ _ _ _ totalPos leN
    simpa only [liveEq] using bound
end Percolator.Verify.AbstractVaultWithdrawSpotSafety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawSpotSafety."
