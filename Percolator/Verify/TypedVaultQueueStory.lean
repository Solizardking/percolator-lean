import Percolator.Verify.TypedVaultQueueReqSnap
import Percolator.Verify.TypedVaultQueueLiveTrace
import Percolator.Verify.TypedVaultCpiDischarge
import LeanSVM.Verify.Hygiene

/-!
# End-to-End Compiled Queued-Withdrawal Payout Bound & Exit Liveness (Issue #152)

Closes Issue #152 end-to-end over compiled `PercolatorVault.dispatch` + compiled `Core.dispatch`
+ derived `AuthenticCpi` (ZERO assumed `VaultWithdrawCpiContract`, ZERO assumed
`VaultDepositCommitSpec`, ZERO circular premises):

1. **Phase 1 (`RequestWithdrawVault`, Op 5):** LP A queues `req > 0` shares on `c0 → c1`,
   snapshotting `exitCap = req * vaultCapNav c0 / vaultTotalShares c0` and `unlockSlot = c0.slot + delay`.
2. **Phase 2 (`CompiledVaultLiveQueueTrace`, `c1 → c2`):** During the withdraw delay, takers trade
   against the vault LP portfolio (`coreOracleAmmFill`, `coreDispatchNonOwner`), positions are
   refreshed/liquidated/taken over (`vaultTakeover` Op 4, `vaultSetMatcher` Op 1), LP B deposits
   (`vaultDepositAuth` Op 2) and withdraws (`vaultWithdrawAuth` Op 3) under derived `AuthenticCpi`,
   and queue/external/slot-tick steps run, accumulating ONLY actual LP portfolio trading/takeover
   losses into `L : LossBudget` (with ZERO increase from LP B's deposits/withdrawals or non-loss ops).
3. **Phase 3 (`WithdrawVault`, Op 3 under `AuthenticCpi`):** After the delay (`0 < delay`), LP A
   executes compiled `PercolatorVault.dispatch` Op 3 on `c2 → c3` burning `burn` shares.

Proves:
- `compiled_lp_a_end_to_end_queued_payout`: LP A's realized NAV debit `vaultCapNav c2 - vaultCapNav c3`
  is bounded below by `proratedClaimPayout burn nav0 sh0 exitCap req - ceilDiv (burn * L.num) L.den`
  (specializing to `exitCap - ceilDiv (req * L.num) L.den` on full claim `burn = req`, and
  `exitCap ≤ vaultCapNav c2 - vaultCapNav c3` with ZERO dilution when `L.num = 0`).
- `compiled_lp_a_exit_liveness`: composes `CompiledVaultLiveQueueTrace` with
  `TypedVaultCpiDischarge.vault_withdraw_dispatch_end_to_end` for constructive exit liveness.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueStory

open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedQueueNiMath
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultLpReceiptNi
open Percolator.Verify.TypedVaultQueueNiSteps Percolator.Verify.TypedVaultQueueNiReadback
open Percolator.Verify.TypedVaultQueueLiveMath Percolator.Verify.TypedVaultQueueLiveStep
open Percolator.Verify.TypedVaultQueueLiveTrace Percolator.Verify.TypedVaultQueueReqSnap
open Percolator.Verify.TypedVaultQueueCpiWithdraw Percolator.Verify.TypedVaultCpiDischarge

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
    (hDelay2 : 0 < (byteArrayReadU64 (c2.acctOrEmpty cfg.vaultKey).data
      PvOff.withdrawDelaySlots.toNat).toNat)
    (hWdRun : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c2 wdMetas wdSg wdIx cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) wdLinked) =
      .ok () postWd) :
    let c3 := commitTx c2 wdMetas wdSg postWd
    let req := byteArrayReadU64 reqIx 1
    let burn := byteArrayReadU64 wdIx 1
    let exitCap := req.toNat * vaultCapNav c0 cfg.lpPflKey / vaultTotalShares c0 cfg.vaultKey
    VaultLiveBound cfg c3 ∧
    c0.slot.toNat ≤ c2.slot.toNat ∧
    proratedClaimPayout burn.toNat (vaultCapNav c0 cfg.lpPflKey) (vaultTotalShares c0 cfg.vaultKey)
      exitCap req.toNat - ceilDiv (burn.toNat * L.num) L.den ≤
      vaultCapNav c2 cfg.lpPflKey - vaultCapNav c3 cfg.lpPflKey ∧
    (burn = req →
      exitCap - ceilDiv (req.toNat * L.num) L.den ≤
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
    vault_withdraw_lp_a_claim_authentic wdBounds hWdIx hWdOp hWdVaultMeta hWdRecMeta hDelay2
      hLive2 hWdRun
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
  have hFullBound : burn = req →
      exitCap - ceilDiv (req.toNat * L.num) L.den ≤
        vaultCapNav c2 cfg.lpPflKey - vaultCapNav (commitTx c2 wdMetas wdSg postWd) cfg.lpPflKey := by
    intro hEq
    rw [hDebitEq, hEq]
    exact request_cap_loss_bound hReqPos hLive0.1.2.2 hLive2.1.2.2 hRat0
  have hZeroBound : L.num = 0 → burn = req →
      exitCap ≤ vaultCapNav c2 cfg.lpPflKey - vaultCapNav (commitTx c2 wdMetas wdSg postWd) cfg.lpPflKey := by
    intro hZ hEq
    have hB := hFullBound hEq
    rw [hZ, Nat.mul_zero, ceilDiv_zero L.den L.denPos, Nat.sub_zero] at hB
    exact hB
  exact ⟨hLive3, hSl1 ▸ hSl12, hGenBound, hFullBound, hZeroBound⟩

/-- **Exit Liveness over `CompiledVaultLiveQueueTrace` (`compiled_lp_a_exit_liveness`):**
Across any live AMM/takeover/LP B trace `c1 → c2`, LP A's receipt data and `VaultLiveBound`
remain intact, `LossBoundedRatio` holds, and once the serialized Op 3 claim state satisfies
`EndToEndVaultHyps`, compiled `PercolatorVault.dispatch` Op 3 genuinely succeeds (`.ok () v`)
with `WithdrawPost` under discharged linked Core + SPL Token CPI. -/
theorem compiled_lp_a_exit_liveness {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c1 c2 : Chain} {L : LossBudget} {preRec : ChainAcct}
    {input : Ptr} {a : TypedVaultWithdrawExists.Accs} {ix : LeanSVM.ByteSlice}
    {progId : Ptr} {s : SvmState}
    (hLive1 : VaultLiveBound cfg c1)
    (hRec1 : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c1)
    (hRecLk1 : c1.accts rKey = some preRec)
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c1 c2 L)
    (H : EndToEndVaultHyps input a ix progId s) (hOp : s.readU8 ix.ptr = 3) :
    VaultLiveBound cfg c2 ∧
    (∃ postRec, c2.accts rKey = some postRec ∧
      postRec.owner = preRec.owner ∧ postRec.data = preRec.data ∧
      ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey rKey lpOwner c2) ∧
    c1.slot.toNat ≤ c2.slot.toNat ∧
    LossBoundedRatio (vaultCapNav c1 cfg.lpPflKey) (vaultTotalShares c1 cfg.vaultKey)
      (vaultCapNav c2 cfg.lpPflKey) (vaultTotalShares c2 cfg.vaultKey) L ∧
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      TypedVaultWithdrawFinal.WithdrawPost a ix s v
        (fun x => TypedVaultWithdrawExists.Wall a x ∨
          TypedVaultWithdrawCpi.CpiFoot s (TypedVaultWithdrawFinal.Seven a) x) := by
  obtain ⟨hL2, hR2, hSl, hRat⟩ := compiledVaultLiveQueueTrace_preserves hLive1 hRec1 hRecLk1 tr
  exact ⟨hL2, hR2, hSl, hRat, vault_withdraw_dispatch_end_to_end H hOp⟩

#print axioms compiled_lp_a_end_to_end_queued_payout
#print axioms compiled_lp_a_exit_liveness

end Percolator.Verify.TypedVaultQueueStory

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueStory."
