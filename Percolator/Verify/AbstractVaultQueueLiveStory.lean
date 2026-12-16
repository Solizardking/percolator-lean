import Percolator.Verify.AbstractVaultQueueLiveStepProof
import Percolator.Verify.AbstractVaultQueueLiveReqSnap
import Percolator.Verify.AbstractVaultOpenCompose
import LeanSVM.Verify.Hygiene

/-!
# Trace Invariants, Queued Payout Bound, and End-to-End Exit Story (Issue #152)

1. `compiledVaultLiveQueueTrace_preserves`: `VaultLiveBound`, LP A's protected receipt bytes, slot
   monotonicity, and `LossBoundedRatio` across any `CompiledVaultLiveQueueTrace`.
2. `compiled_vault_live_queue_payout_bound` / `_zero_loss`: queued payout lower bound.
3. `compiled_lp_a_end_to_end_queued_payout` / `compiled_lp_a_exit_liveness`: request (Op 5), any
   compiled live trace, then authentic delayed withdrawal (Op 3) pays at least the snapshotted
   exit cap reduced ONLY by realised trading losses.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueLiveStory

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open AbstractShareLedgerTrace TypedQueueNiMath AbstractVaultLpDelta AbstractVaultLpReceiptNi AbstractVaultQueueNiSteps
open AbstractVaultQueueLiveMath AbstractVaultQueueLiveStep AbstractVaultQueueLiveStepProof AbstractVaultQueueNiReadback
open AbstractVaultQueueLiveReqSnap AbstractVaultQueueLiveWithdraw AbstractVaultOpenPay AbstractVaultOpenCompose
open AbstractVaultWithdrawExists AbstractVaultWithdrawCpi AbstractVaultWithdrawFinal AbstractVaultWithdrawFull

/-- Multi-step invariant preservation and `LossBoundedRatio` across any
`CompiledVaultLiveQueueTrace`. -/

theorem compiledVaultLiveQueueTrace_preserves {cfg : VaultLpConfig} {rKey lpOwner : Pubkey} {c0 c1 : Chain}
    {L : LossBudget} {preRec : ChainAcct} (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0) (hRecLk0 : c0.accts rKey = some preRec)
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L) : VaultLiveBound cfg c1 ∧
    (∃ postRec, c1.accts rKey = some postRec ∧ postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
    ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c1) ∧ c0.slot.toNat ≤ c1.slot.toNat ∧
    LossBoundedRatio (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey) (vaultCapNav c1 cfg.lpPflKey)
    (vaultTotalShares c1 cfg.vaultKey) L := by
  induction tr with
  | refl =>
    exact ⟨hLive0, ⟨preRec, hRecLk0, rfl, rfl, hRec0⟩, Nat.le_refl _, lossBoundedRatio_refl _ _⟩
  | snoc _ step ih =>
    obtain ⟨hL1, ⟨midRec, hMidR, hOwn1, hData1, hRec1⟩, hSl1, hRat1⟩ := ih
    obtain ⟨hL2, ⟨postRec, hPostR, hOwn2, hData2, hRec2⟩, hSl2, hStep⟩ :=
      compiledVaultLiveQueueStep_preserves hL1 hRec1 hMidR step
    refine ⟨hL2, ⟨postRec, hPostR, hOwn2.trans hOwn1, hData2.trans hData1, hRec2⟩, Nat.le_trans hSl1 hSl2, ?_⟩
    rcases hStep with ⟨rfl, hNonDil⟩ | ⟨rfl, hSameSh, _⟩
    · rw [addStepOpt_zero]
      exact lossBoundedRatio_nonDilutive hL1.1.2.2 hRat1 hNonDil
    · rw [addStepOpt_pos _ _ _ hL1.1.2.2]
      exact lossBoundedRatio_sameShares hL1.1.2.2 hRat1 hSameSh

/-- **Deliverable 2 Payout Lower Bound (`compiled_vault_live_queue_payout_bound`):**
Across any `CompiledVaultLiveQueueTrace` (LP B's `AuthenticCpi` deposits/withdrawals, queue ops,
Vault Op 1 `SetMatcher`, Vault Op 4 `Takeover`, Core `OracleAmmMatcher` fills, Core refreshes /
liquidations, external txs, ticks), LP A's `proratedClaimPayout` is bounded below by its initial
value reduced ONLY by `ceilDiv (burn * L.num) L.den`. -/

theorem compiled_vault_live_queue_payout_bound {cfg : VaultLpConfig} {rKey lpOwner : Pubkey} {c0 c1 : Chain}
    {L : LossBudget} {preRec : ChainAcct} {burn exitCap pending : Nat} (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0) (hRecLk0 : c0.accts rKey = some preRec)
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L) : VaultLiveBound cfg c1 ∧
    (∃ postRec, c1.accts rKey = some postRec ∧ postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
    ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c1) ∧ c0.slot.toNat ≤ c1.slot.toNat ∧
    proratedClaimPayout burn (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey) exitCap pending - ceilDiv
    (burn * L.num) L.den ≤ proratedClaimPayout burn (vaultCapNav c1 cfg.lpPflKey) (vaultTotalShares c1 cfg.vaultKey)
    exitCap pending := by
  obtain ⟨hL1, hR1, hSl, hRat⟩ := compiledVaultLiveQueueTrace_preserves hLive0 hRec0 hRecLk0 tr
  exact ⟨hL1, hR1, hSl, proratedClaimPayout_loss_bound hLive0.1.2.2 hL1.1.2.2 hRat⟩

/-- Zero-loss specialization: when no AMM/Core/Takeover loss was realized (`L.num = 0`),
LP A's `proratedClaimPayout` NEVER shrinks across arbitrary LP B deposits/withdrawals and
non-loss Vault/Core/external operations. -/

theorem compiled_vault_live_queue_payout_zero_loss {cfg : VaultLpConfig} {rKey lpOwner : Pubkey} {c0 c1 : Chain}
    {L : LossBudget} {preRec : ChainAcct} {burn exitCap pending : Nat} (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0) (hRecLk0 : c0.accts rKey = some preRec)
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L) (hZero : L.num = 0) : proratedClaimPayout burn
    (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey) exitCap pending ≤ proratedClaimPayout burn
    (vaultCapNav c1 cfg.lpPflKey) (vaultTotalShares c1 cfg.vaultKey) exitCap pending := by
  obtain ⟨hL1, _, _, hRat⟩ := compiledVaultLiveQueueTrace_preserves hLive0 hRec0 hRecLk0 tr
  exact proratedClaimPayout_zero_loss hLive0.1.2.2 hL1.1.2.2 hRat hZero

set_option hygiene false in
/-- LP A's serialized Op 3 input on `c2` under the authentic linked-`Core.dispatch` CPI handler (pure notation,
expands in place so every statement below is the unabbreviated term). -/
local macro "wdS₂" : term => `(serializeTxWithLinkedCpi c2 wdMetas wdSg wdIx cfg.vaultProgId
  (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) wdLinked)

/-- **Headline Theorem (Issue #152 — End-to-End Compiled Queued Payout Bound):**
Over compiled `PercolatorVault.dispatch` + compiled `Core.dispatch` + derived `AuthenticCpi`
across all 3 phases (LP A Op 5 request → arbitrary live AMM/takeover/LP B trace → LP A Op 3
queued claim):
1. `VaultLiveBound cfg c3` holds after LP A claims, and `c0.slot.toNat ≤ c2.slot.toNat`.
2. LP A's actual realized payout debit `vaultCapNav c2 - vaultCapNav c3` is bounded below by
   `proratedClaimPayout burn nav0 sh0 exitCap req - ceilDiv (burn * L.num) L.den`.
3. On full claim (`burn = req`), LP A receives at least `exitCap - ceilDiv (req * L.num) L.den`
   — reduced ONLY by LP A's pro-rata share of actual AMM/Core/Takeover trading losses `L`.
4. When no trading/takeover loss occurred (`L.num = 0`), LP A receives at least `exitCap`
   (NEVER diluted by LP B's deposits/withdrawals or non-loss operations). -/

theorem compiled_lp_a_end_to_end_queued_payout {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c0 c2 : Chain} {L : LossBudget}
    {reqMetas : List TxAccMeta} {reqSg : List Pubkey} {reqIx : ByteArray}
    {reqCpi : VerifyCpiHandler} {postReq : SvmState}
    {wdMetas : List TxAccMeta} {wdSg : List Pubkey} {wdIx : ByteArray}
    {wdLinked : List (List UInt8)} {postWd : SvmState}
    (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0)
    (reqBounds : AgaveTxBounds c0 reqMetas reqSg reqIx)
    (hReqIx : 0 < reqIx.size) (hReqOp : byteArrayRead reqIx 0 = 5)
    (hReqK0 : (reqMetas[0]?).map TxAccMeta.key = some cfg.vaultKey)
    (hReqK1 : (reqMetas[1]?).map TxAccMeta.key = some rKey)
    (hReqRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c0 reqMetas reqSg reqIx cfg.vaultProgId reqCpi) = .ok () postReq)
    (hLiveTrace : CompiledVaultLiveQueueTrace cfg rKey lpOwner (commitTx c0 reqMetas reqSg postReq) c2 L)
    (wdBounds : AgaveTxBounds c2 wdMetas wdSg wdIx)
    (hWdIx : 0 < wdIx.size) (hWdOp : byteArrayRead wdIx 0 = 3)
    (hWdVaultMeta : ∀ m0, wdMetas.head? = some m0 → m0.key = cfg.vaultKey)
    (hWdRecMeta : ∃ m1, wdMetas[1]? = some m1 ∧ m1.key = rKey)
    (hDelay2 : 0 < (byteArrayReadU64 (c2.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat).toNat)
    (hWdRun : PercolatorVault.dispatch ACC_MEM_LO wdS₂ = .ok () postWd) :
    let c3 := commitTx c2 wdMetas wdSg postWd
    let req := byteArrayReadU64 reqIx 1
    let burn := byteArrayReadU64 wdIx 1
    let exitCap := req.toNat * vaultCapNav c0 cfg.lpPflKey / vaultTotalShares c0 cfg.vaultKey
    VaultLiveBound cfg c3 ∧
    c0.slot.toNat ≤ c2.slot.toNat ∧
    proratedClaimPayout burn.toNat (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey)
      exitCap req.toNat - ceilDiv (burn.toNat * L.num) L.den ≤
      vaultCapNav c2 cfg.lpPflKey - vaultCapNav c3 cfg.lpPflKey ∧
    (burn = req → exitCap - ceilDiv (req.toNat * L.num) L.den ≤
        vaultCapNav c2 cfg.lpPflKey - vaultCapNav c3 cfg.lpPflKey) ∧
    (L.num = 0 → burn = req →
      exitCap ≤ vaultCapNav c2 cfg.lpPflKey - vaultCapNav c3 cfg.lpPflKey) := by
  let c1 := commitTx c0 reqMetas reqSg postReq
  let req := byteArrayReadU64 reqIx 1
  let burn := byteArrayReadU64 wdIx 1
  let exitCap := req.toNat * vaultCapNav c0 cfg.lpPflKey / vaultTotalShares c0 cfg.vaultKey
  obtain ⟨hLive1, hSh1, hNav1, hSl1, hReqPos, rec1, hRec1Lk, hRec1Prot, hPend1, _, _, hCap1⟩ :=
    vault_request_withdraw_snapshot reqBounds hReqIx hReqOp hReqK0 hReqK1 hLive0 hRec0 hReqRun
  obtain ⟨hLive2, ⟨rec2, hRec2Lk, _, hRec2Data, _⟩, hSl12, hRat⟩ :=
    compiledVaultLiveQueueTrace_preserves hLive1 hRec1Prot hRec1Lk hLiveTrace
  obtain ⟨hLive3, hDebit⟩ :=
    vault_withdraw_lp_a_claim_authentic wdBounds hWdIx hWdOp hWdVaultMeta hWdRecMeta hDelay2 hLive2 hWdRun
  have hRec2Cap : (byteArrayReadU64 (c2.acctOrEmpty rKey).data
      PvRecOff.exitCapPayout.toNat).toNat = exitCap := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hRec2Lk, hRec2Data]
    exact hCap1
  have hRec2Pend : (byteArrayReadU64 (c2.acctOrEmpty rKey).data
      PvRecOff.pendingWithdrawShares.toNat).toNat = req.toNat := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hRec2Lk, hRec2Data, hPend1]
  have hRat0 : LossBoundedRatio (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey)
      (vaultCapNav c2 cfg.lpPflKey) (vaultTotalShares c2 cfg.vaultKey) L := by
    rwa [hNav1, hSh1] at hRat
  have hDebitEq : vaultCapNav c2 cfg.lpPflKey - vaultCapNav (commitTx c2 wdMetas wdSg postWd) cfg.lpPflKey =
      proratedClaimPayout burn.toNat (vaultCapNav c2 cfg.lpPflKey)
        (vaultTotalShares c2 cfg.vaultKey) exitCap req.toNat := by
    rw [hDebit, hRec2Cap, hRec2Pend]
  have hGenBound : proratedClaimPayout burn.toNat (vaultCapNav c0 cfg.lpPflKey)
      (vaultTotalShares c0 cfg.vaultKey) exitCap req.toNat - ceilDiv (burn.toNat * L.num) L.den ≤
      vaultCapNav c2 cfg.lpPflKey - vaultCapNav (commitTx c2 wdMetas wdSg postWd) cfg.lpPflKey := by
    rw [hDebitEq]
    exact proratedClaimPayout_loss_bound hLive0.1.2.2 hLive2.1.2.2 hRat0
  have hFullBound : burn = req → exitCap - ceilDiv (req.toNat * L.num) L.den ≤
        vaultCapNav c2 cfg.lpPflKey - vaultCapNav (commitTx c2 wdMetas wdSg postWd) cfg.lpPflKey := by
    intro hEq
    rw [hDebitEq, hEq]
    exact request_cap_loss_bound hReqPos hLive0.1.2.2 hLive2.1.2.2 hRat0
  have hZeroBound : L.num = 0 → burn = req →
      exitCap ≤ vaultCapNav c2 cfg.lpPflKey - vaultCapNav (commitTx c2 wdMetas wdSg postWd) cfg.lpPflKey := by
    intro hZ hEq
    have hB := hFullBound hEq
    rw [hZ, Nat.mul_zero, ceilDiv_zero L.den, Nat.sub_zero] at hB
    exact hB
  exact ⟨hLive3, hSl1 ▸ hSl12, hGenBound, hFullBound, hZeroBound⟩

/-- **Constructive Delayed-Withdrawal Exit Liveness (`compiled_lp_a_exit_liveness`):**
Directly from the post-delay chain state `c2` (following Phase 1 Op 5 request `c0 → c1` and Phase 2
`CompiledVaultLiveQueueTrace` `c1 → c2`) with strictly positive withdrawal delay (`0 < delay`) and
matured unlock slot (`unlockSlot ≤ c2.slot`), constructively executes compiled `PercolatorVault.dispatch`
Op 3 on `s := serializeTxWithLinkedCpi c2 wdMetas wdSg wdIx cfg.vaultProgId
(calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) wdLinked` (supporting
both flat and open portfolios via `AbstractVaultOpenCompose.vault_withdraw_delayed_of_core_op7`),
and composes the resulting `.ok () postWd` with `compiled_lp_a_end_to_end_queued_payout` to prove
`VaultLiveBound cfg c3` and the queued payout lower bounds on `c3 := commitTx c2 wdMetas wdSg postWd`. -/

theorem compiled_lp_a_exit_liveness {cfg : VaultLpConfig} {rKey lpOwner : Pubkey} {c0 c2 : Chain} {L : LossBudget}
    {reqMetas : List TxAccMeta} {reqSg : List Pubkey} {reqIx : ByteArray}
    {reqCpi : VerifyCpiHandler} {postReq : SvmState}
    {wdMetas : List TxAccMeta} {wdSg : List Pubkey} {wdIx : ByteArray}
    {wdLinked : List (List UInt8)}
    {nAccounts : UInt64} {a : AbstractVaultWithdrawExists.Accs} {mkts : List AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hLive0 : VaultLiveBound cfg c0)
    (hRec0 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c0)
    (reqBounds : AgaveTxBounds c0 reqMetas reqSg reqIx)
    (hReqIx : 0 < reqIx.size) (hReqOp : byteArrayRead reqIx 0 = 5)
    (hReqK0 : (reqMetas[0]?).map TxAccMeta.key = some cfg.vaultKey)
    (hReqK1 : (reqMetas[1]?).map TxAccMeta.key = some rKey)
    (hReqRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithCpi c0 reqMetas reqSg reqIx cfg.vaultProgId reqCpi) = .ok () postReq)
    (hLiveTrace : CompiledVaultLiveQueueTrace cfg rKey lpOwner (commitTx c0 reqMetas reqSg postReq) c2 L)
    (wdBounds : AgaveTxBounds c2 wdMetas wdSg wdIx)
    (hWdIx : 0 < wdIx.size) (hWdOp : byteArrayRead wdIx 0 = 3)
    (hWdVaultMeta : ∀ m0, wdMetas.head? = some m0 → m0.key = cfg.vaultKey)
    (hWdRecMeta : ∃ m1, wdMetas[1]? = some m1 ∧ m1.key = rKey)
    (hDelay2 : 0 < (byteArrayReadU64 (c2.acctOrEmpty cfg.vaultKey).data PvOff.withdrawDelaySlots.toNat).toNat)
    (hQ : let s := wdS₂
          s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0 ∧
          s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0 ∧
          s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) ∧
          s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot ∧
          s.readU8 ix.ptr = 3)
    (safe : WithdrawSafety a mkts nAccounts wdS₂)
    (hdr : HdrN nAccounts ACC_MEM_LO a ix progId wdS₂)
    (layT : LayTrail a ix mkts)
    (nh : NavHyp a ix c2.slot wdS₂)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts c2.slot 0 wdS₂)
    (h : B1HypFull a ix wdS₂)
    (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix wdS₂).toNat → PayHypsTrail a mkts wdS₂)
    (core : 0 < (payoutOfFull a ix wdS₂).toNat → StableCoreOp7TrailReadFacts wdS₂ a mkts (payoutOfFull a ix wdS₂)) :
    let s := wdS₂
    let req := byteArrayReadU64 reqIx 1
    let burn := byteArrayReadU64 wdIx 1
    let exitCap := req.toNat * vaultCapNav c0 cfg.lpPflKey / vaultTotalShares c0 cfg.vaultKey
    ∃ postWd, PercolatorVault.dispatch ACC_MEM_LO s = .ok () postWd ∧
      WithdrawPostFull a ix s postWd (fun x => Wall a x ∨ CpiFoot s (WViews a mkts) x) ∧
      let c3 := commitTx c2 wdMetas wdSg postWd
      VaultLiveBound cfg c3 ∧
      c0.slot.toNat ≤ c2.slot.toNat ∧
      proratedClaimPayout burn.toNat (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey)
        exitCap req.toNat - ceilDiv (burn.toNat * L.num) L.den ≤
        vaultCapNav c2 cfg.lpPflKey - vaultCapNav c3 cfg.lpPflKey ∧
      (burn = req → exitCap - ceilDiv (req.toNat * L.num) L.den ≤
          vaultCapNav c2 cfg.lpPflKey - vaultCapNav c3 cfg.lpPflKey) ∧
      (L.num = 0 → burn = req →
        exitCap ≤ vaultCapNav c2 cfg.lpPflKey - vaultCapNav c3 cfg.lpPflKey) := by
  let s := wdS₂
  have hRoom : LeanSVM.Verify.MathSpecs.StackRoom s 2000 := by
    change 2000 ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat
    decide
  have hAlign : s.stackSp.toNat % 8 = 0 := by
    change STACK_MEM_HI.toNat % 8 = 0
    decide
  obtain ⟨postWd, hWdRun, hPostFull, _, _⟩ :=
    vault_withdraw_delayed_of_core_op7 ACC_MEM_LO a mkts ix progId s hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1
      safe hdr hRoom hAlign layT nh fh h BH PH core hQ.2.2.2.2
  obtain ⟨hLive3, hSl, hGen, hFull, hZero⟩ :=
    compiled_lp_a_end_to_end_queued_payout hLive0 hRec0 reqBounds hReqIx hReqOp hReqK0 hReqK1
      hReqRun hLiveTrace wdBounds hWdIx hWdOp hWdVaultMeta hWdRecMeta hDelay2 hWdRun
  exact ⟨postWd, hWdRun, hPostFull, hLive3, hSl, hGen, hFull, hZero⟩

end Percolator.Verify.AbstractVaultQueueLiveStory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueLiveStory."
