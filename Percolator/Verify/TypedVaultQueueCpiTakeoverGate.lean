import Percolator.Verify.TypedVaultQueueCpiTakeoverTrail
import LeanSVM.Verify.Hygiene

/-!
Takeover gate certificate (`takeover_gate_cert_of_handler`) and `PortfolioHeader` data readback
helpers (`pflOf_readU64_of_data`, `pflOf_readPk_of_data`) for compiled `PercolatorVault` Op 4.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverGate

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultLpNavMath
open Percolator.Verify.AbstractVaultLpDelta

theorem tail_im_cap {vault pfl : AccountView} {postFee preFee : UInt64} {s3 t : SvmState}
    (h : (do
      if (← AccountView.isWritable vault) then
        let gained := if postFee > preFee then postFee - preFee else 0
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverCount) 1)
        storeU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees
          (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr vault) PvOff.totalTakeoverFees) gained)
      let postCap ← loadU64 (AccountView.dataPtr pfl) PflOff.capital
      let postLock ← loadU64 (AccountView.dataPtr pfl) PflOff.totalLockedMm
      let postIm ← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm
      let postEq ← checkedAdd64 postCap postLock
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t) :
    (t.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
      ((t.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
        (t.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat) / 10 := by
  have fin {u : SvmState}
      (hf : (do
        let postCap ← loadU64 (AccountView.dataPtr pfl) PflOff.capital
        let postLock ← loadU64 (AccountView.dataPtr pfl) PflOff.totalLockedMm
        let postIm ← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) u = .ok () t) :
      (t.readU64 (AccountView.dataPtr pfl + PflOff.totalIm)).toNat ≤
        ((t.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
          (t.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat) / 10 := by
    unfold loadU64 checkedAdd64 SolanaM.require at hf
    svm_symexec hf
    obtain ⟨_, sA, hA, hB⟩ := (bind_ok_iff ..).mp hf
    split at hA
    · cases hA
      obtain ⟨_, _, hC, hD⟩ := (bind_ok_iff ..).mp hB
      cases hC
      split at hD
      · rename_i hLe
        cases hD
        have hAdd : (t.readU64 (AccountView.dataPtr pfl + PflOff.capital) +
            t.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat =
            (t.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat +
              (t.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat := by
          rename_i hNoWrap
          have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hNoWrap)
          rw [UInt64.toNat_add] at hGe ⊢
          have := (t.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat_lt
          have := (t.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat_lt
          omega
        have hIm := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLe)
        rw [UInt64.toNat_div, hAdd] at hIm
        exact hIm
      · cases hD
    · cases hA
  obtain ⟨isW, _, _, rest⟩ := (bind_ok_iff ..).mp h
  cases isW
  · exact fin rest
  · iterate 4 obtain ⟨_, _, _, rest⟩ := (bind_ok_iff ..).mp rest
    exact fin rest

/-- Compiled `PercolatorVault` takeover fee/gate certificate (`ammCtx.paused = 1`, spot gap,
post-Core `pvCheckTakeoverFee` on `postCore`, and post-Core 10% IM entry cap on committed `after`). -/
inductive VaultTakeoverFeeGateCert (after : ChainAcct) : Prop where
  | mk (pvIn : Ptr) (sPv tPv postCore : SvmState)
      (vault ammCtx mkt pfl feed coreFee : AccountView) (coreVic : Ptr)
      (mid gap preFee preRaw postFee : UInt64) (sGap sFee : SvmState)
      (hRun : handleVaultTakeoverLiquidate pvIn sPv = .ok () tPv)
      (hPaused : sPv.readU8 (ammCtx.dataPtr + OracleAmmMatcher.AmmOff.paused) = 1)
      (hMatcherEq : readPubkey sPv ammCtx.keyPtr = readPubkey sPv (pfl.dataPtr + PflOff.matcherCtx))
      (hSpotGap : pvTakeoverSpotGap ammCtx.dataPtr mkt.dataPtr feed
        (sPv.readU64 (mkt.dataPtr + MktOff.marketId)) sPv = .ok gap sGap)
      (hPostFeeCore : pvCheckTakeoverFee coreFee coreVic mid gap preFee preRaw postCore = .ok postFee sFee)
      (hPostImCommitted : (pflOf after).totalIm.toNat ≤ VaultRealizedEquity after / 10)

/-- Extracts `VaultTakeoverFeeGateCert` (with unified `gap` between `pvTakeoverSpotGap` and
`pvCheckTakeoverFee`) directly from `handleVaultTakeoverLiquidate` and committed `postPfl`. -/
theorem takeover_gate_cert_of_handler {input : Ptr} {s t : SvmState} {after : ChainAcct}
    {pfl0 : AccountView}
    (hRun : handleVaultTakeoverLiquidate input s = .ok () t)
    (hPflAt : ∀ v0, (∃ n ix pid, Input.parseIxOnly input s = .ok (n, v0, ix, pid) s) →
      ∃ amm dex mkt vic fee mint dv tok,
        AccountView.nextCursor v0 s = .ok amm s ∧ AccountView.nextCursor amm s = .ok dex s ∧
        AccountView.nextCursor dex s = .ok mkt s ∧ AccountView.nextCursor mkt s = .ok vic s ∧
        AccountView.nextCursor vic s = .ok fee s ∧ AccountView.nextCursor fee s = .ok mint s ∧
        AccountView.nextCursor mint s = .ok dv s ∧ AccountView.nextCursor dv s = .ok tok s ∧
        AccountView.nextCursor tok s = .ok pfl0 s)
    (hImComm : (pflOf after).totalIm.toNat ≤ VaultRealizedEquity after / 10) :
    VaultTakeoverFeeGateCert after := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨Percolator.Verify.TypedVaultAmmRewards.pure_pvLegRawByMid d mid i⟩
  have hHand := hRun
  unfold handleVaultTakeoverLiquidate at hRun
  svm_symexec hRun using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg]
  obtain ⟨gap, sGap, gapRun, rest⟩ := (bind_ok_iff ..).mp hRun
  iterate 2 obtain ⟨_, _, _, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨preFee, _, _, rest⟩ := (bind_ok_iff ..).mp rest
  iterate 4 obtain ⟨_, _, _, rest⟩ := (bind_ok_iff ..).mp rest
  obtain ⟨preRaw, _, _, rest⟩ := (bind_ok_iff ..).mp rest
  iterate 10 obtain ⟨_, _, _, rest⟩ := (bind_ok_iff ..).mp rest
  have hFee : ∃ s1 postFee s2,
      pvCheckTakeoverFee vaultFeeTok (AccountView.dataPtr victimPfl)
        (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId)) gap preFee preRaw s1 = .ok postFee s2 := by
    split at rest
    all_goals
      obtain ⟨_, _, _, rest⟩ := (bind_ok_iff ..).mp rest
      obtain ⟨_, s1, _, rest⟩ := (bind_ok_iff ..).mp rest
      obtain ⟨postFee, s2, feeRun, _⟩ := (bind_ok_iff ..).mp rest
      exact ⟨s1, postFee, s2, feeRun⟩
  obtain ⟨s1, postFee, s2, feeRun⟩ := hFee
  obtain ⟨amm', dex', mkt', vic', fee', mint', dv', tok', c0, c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
    hPflAt vault ⟨_, _, _, hparse⟩
  have e0 : ammCtx = amm' := (SvmStep.ok.inj (hcursor.symm.trans c0)).1
  subst e0
  have e1 : dex = dex' := (SvmStep.ok.inj (hcursor_1.symm.trans c1)).1
  subst e1
  have e2 : mkt = mkt' := (SvmStep.ok.inj (hcursor_2.symm.trans c2)).1
  subst e2
  have e3 : victimPfl = vic' := (SvmStep.ok.inj (hcursor_3.symm.trans c3)).1
  subst e3
  have e4 : vaultFeeTok = fee' := (SvmStep.ok.inj (hcursor_4.symm.trans c4)).1
  subst e4
  have e5 : mint = mint' := (SvmStep.ok.inj (hcursor_5.symm.trans c5)).1
  subst e5
  have e6 : dexVault = dv' := (SvmStep.ok.inj (hcursor_6.symm.trans c6)).1
  subst e6
  have e7 : tokProg = tok' := (SvmStep.ok.inj (hcursor_7.symm.trans c7)).1
  subst e7
  have e8 : vaultPfl = pfl0 := (SvmStep.ok.inj (hcursor_8.symm.trans c8)).1
  subst e8
  exact .mk input s t s1 vault ammCtx mkt vaultPfl feedAcc vaultFeeTok
    (AccountView.dataPtr victimPfl) (s.readU64 (AccountView.dataPtr mkt + MktOff.marketId))
    gap preFee preRaw postFee sGap s2 hHand ‹_› ‹_› gapRun feeRun hImComm

theorem pflOf_readU64_of_data {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hData : a.data = readByteArray s p PflOff.size.toNat) (off : Ptr)
    (hFit : off.toNat + 8 ≤ PflOff.size.toNat) :
    byteArrayReadU64 a.data off.toNat = s.readU64 (p + off) := by
  have hb (k : Nat) (hk : k < 8) : byteArrayRead a.data (off.toNat + k) = s.mem (p + off + UInt64.ofNat k) := by
    rw [hData, byteArrayRead_readByteArray s p PflOff.size.toNat (off.toNat + k) (by omega),
      u64_add_assoc, show off + UInt64.ofNat k = UInt64.ofNat (off.toNat + k) by
        rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
  have h0 : byteArrayRead a.data off.toNat = s.mem (p + off) := by
    simpa only [Nat.add_zero, show UInt64.ofNat 0 = 0 from rfl, u64_add_0] using hb 0 (by decide)
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  have h5 : p + off + 4 + 1 = p + off + UInt64.ofNat 5 := by
    rw [u64_add_assoc]
    rfl
  have h6 : p + off + 4 + 2 = p + off + UInt64.ofNat 6 := by
    rw [u64_add_assoc]
    rfl
  have h7 : p + off + 4 + 3 = p + off + UInt64.ofNat 7 := by
    rw [u64_add_assoc]
    rfl
  rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide), h5, h6, h7,
    hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
  rfl

theorem pflOf_readPk_of_data {s : SvmState} {p : Ptr} {a : ChainAcct}
    (hData : a.data = readByteArray s p PflOff.size.toNat) (off : Ptr)
    (hFit : off.toNat + 32 ≤ PflOff.size.toNat) :
    byteArrayReadPubkey a.data off.toNat = readPubkey s (p + off) := by
  unfold byteArrayReadPubkey readPubkey
  have hS : PflOff.size.toNat = 976 := rfl
  have hW : (8 : UInt64).toNat = 8 ∧ (16 : UInt64).toNat = 16 ∧ (24 : UInt64).toNat = 24 :=
    ⟨rfl, rfl, rfl⟩
  have h8 : off.toNat + 8 = (off + 8).toNat := by
    rw [u64_add_toNat_noWrap (by omega), hW.1]
  have h16 : off.toNat + 16 = (off + 16).toNat := by
    rw [u64_add_toNat_noWrap (by omega), hW.2.1]
  have h24 : off.toNat + 24 = (off + 24).toNat := by
    rw [u64_add_toNat_noWrap (by omega), hW.2.2]
  rw [pflOf_readU64_of_data hData off (by omega),
    h8, pflOf_readU64_of_data hData (off + 8) (by omega),
    h16, pflOf_readU64_of_data hData (off + 16) (by omega),
    h24, pflOf_readU64_of_data hData (off + 24) (by omega)]
  simp only [u64_add_assoc]

end Percolator.Verify.TypedVaultQueueCpiTakeoverGate

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverGate."
