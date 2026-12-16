import Percolator.Verify.AbstractShareLedgerVaultWithdrawCommitB
import LeanSVM.Verify.Hygiene

/-!
# Staged split of vault Op 9 `SettleMaturedWithdrawVault` (Issue #198)

`handleSettleMaturedWithdrawVault` is cut at the same points as Op 3 (`AbstractVaultWithdrawExists.hwPre`,
`hwNav`, `hwB1`): the account-check prefix up to the clock read (`stPre`), the lockup, maturity and queue
decrement up to the spot check (`stNav`), and the burn bounds, payout and share burn (`stB1`). After `stB1`
the handler IS Op 3's `hwB2` (receipt update) followed by `hwCpi` (optional Core CPI and exit gate), so every
Op 3 lemma about `hwB2` and `hwCpi` applies to Op 9 unchanged.

`settle_entry` reads the checked prefix off a successful run as a `WithdrawEntry` with instruction-length
minimum `1` (Op 9 carries no burn argument), plus the receipt-owner and Core-program key pins.
-/

namespace Percolator.Verify.AbstractVaultSettleStage

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractVaultWithdrawExists (Accs hwB2)

/-- Op 9 from the burn bounds to the receipt update: the whole queued request `pend` is burned, the payout
    is the queue-capped live value, then Op 3's `hwB2`. -/
def stB1 (a : Accs) (pend curSlot cap mk nm : UInt64) : SolanaM Unit := do
  let curSh ← loadU64 (dataPtr a.receipt) PvRecOff.shares
  let totSh ← loadU64 (dataPtr a.vault) PvOff.totalShares
  SolanaM.require (pend <= curSh && curSh <= totSh && totSh - pend >= DEAD_PV_SHARES) PErr.insufficientFunds
  let livePayout ← if cap == 0 then pure 0 else LeanSVM.Math.mulDiv64 pend cap totSh
  let payout ← pvExitCapLimit (dataPtr a.receipt) pend livePayout curSlot
  accruePvReceipt (dataPtr a.receipt) curSlot
  storeU64 (dataPtr a.vault) PvOff.totalShares (totSh - pend)
  hwB2 a pend curSh payout mk nm

/-- Op 9 after the clock read: lockup, same-slot NAV guard, maturity, queue decrement, market context,
    live NAV and spot alignment, then `stB1`. -/
def stNav (a : Accs) (n curSlot : UInt64) : SolanaM Unit := do
  let vData := dataPtr a.vault
  let rData := dataPtr a.receipt
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
  let preIm ← loadU64 (dataPtr a.vaultPfl) PflOff.totalIm
  SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive
  let burnSh ← loadU64 rData PvRecOff.pendingWithdrawShares
  SolanaM.require (burnSh > 0) VErr.withdrawNotRequested
  SolanaM.require (curSlot >= (← loadU64 rData PvRecOff.withdrawUnlockSlot)) VErr.withdrawTimerActive
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend burnSh
  storeU64 vData PvOff.totalPendingShares newPend
  let nMkts ← pvDepositMktCount vData a.vaultPfl (n - 1)
  let mktStart ← if n > 11 then nextCursor a.percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (keyPtr a.percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then n - 11 else loadedCount
  SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
  let (cap, _) ← loadFreshPvNav vData a.vaultPfl a.percProg mCtx curSlot
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx true
  stB1 a burnSh curSlot cap mktStart nMkts

/-- Op 9 account-check prefix and clock read, then `stNav`. -/
def stPre (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 1) Err.invalidInstructionData
  let receipt      ← nextCursor vault
  let owner        ← nextCursor receipt
  let destTok      ← nextCursor owner
  let dex          ← nextCursor destTok
  let vaultPfl     ← nextCursor dex
  let vaultAuthPda ← nextCursor vaultPfl
  let mint         ← nextCursor vaultAuthPda
  let dexVault     ← nextCursor mint
  let tokProg      ← nextCursor dexVault
  let percProg     ← nextCursor tokProg
  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup receipt
  PercolatorVault.requireNonDup owner
  PercolatorVault.requireNonDup destTok
  PercolatorVault.requireNonDup dex
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup vaultAuthPda
  PercolatorVault.requireNonDup mint
  PercolatorVault.requireNonDup dexVault
  PercolatorVault.requireNonDup tokProg
  PercolatorVault.requireNonDup percProg
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (keyPtr receipt) (keyPtr owner))) PErr.aliasedAccounts
  checkPvVault vault progId
  let vData := dataPtr vault
  SolanaM.require (← pubkeyEq (keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
  checkSplTokenProg tokProg
  SolanaM.require (← pubkeyEq (ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (keyPtr owner)) PErr.ownerMismatch
  checkSplTokenOwnerPtr (ownerPtr destTok)
  SolanaM.require ((← AccountView.dataLen destTok) >= 165) VErr.feeTokBad
  let dtData := dataPtr destTok
  SolanaM.require ((← loadU8 dtData 108) == 1) VErr.feeTokBad
  SolanaM.require (← pubkeyEq (dtData + 32) (rData + PvRecOff.owner)) PErr.ownerMismatch
  SolanaM.require (← pubkeyEq dtData (dataPtr dex + DexOff.quoteMint)) PErr.mintMismatch
  let curSlot ← PercolatorVault.getClockSlot
  stNav ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩ n curSlot

/-- The compiled Op 9 handler is exactly the staged program. -/
theorem settle_split : handleSettleMaturedWithdrawVault = stPre := by
  funext input
  with_unfolding_all rfl

/-- **Op 9 checked prefix (Issue #198)**: a successful settle passes the same account checks as Op 3
    except the owner signature, with the receipt owner bound to account 2 and the Core program to account 10,
    then reads the clock and runs `stNav`. -/
theorem settle_entry {input : Ptr} {s t : SvmState}
    (run : handleSettleMaturedWithdrawVault input s = .ok () t) :
    ∃ (a : Accs) (entry : WithdrawEntry input s a 1) (slot : UInt64) (u : SvmState),
      readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = accKey s a.owner ∧
      accKey s a.percProg = readPubkey s (a.vault.dataPtr + PvOff.percProg) ∧
      PercolatorVault.getClockSlot s = .ok slot u ∧ stNav a entry.count slot u = .ok () t := by
  rw [settle_split] at run
  unfold stPre at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, checkSplTokenOwnerPtr]
  obtain ⟨slot, u, clock, tail⟩ := (bind_ok_iff ..).mp run
  let a : Accs := ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
  refine ⟨a, {
    count := n, slice := ix, program := progId, parsed := hparse, enough := hreq,
    cursor0 := hcursor, cursor1 := hcursor_1, cursor2 := hcursor_2, cursor3 := hcursor_3,
    cursor4 := hcursor_4, cursor5 := hcursor_5, cursor6 := hcursor_6, cursor7 := hcursor_7,
    cursor8 := hcursor_8, cursor9 := hcursor_9, markers := ?_,
    vaultWritable := by assumption, receiptWritable := by assumption,
    ownerWritable := by assumption, vaultOwner := by assumption, vaultSize := by assumption,
    vaultMagic := by assumption, receiptOwner := by assumption, receiptSize := by assumption,
    receiptMagic := by assumption, receiptVault := by assumption },
    slot, u, by assumption, by assumption, clock, tail⟩
  intro v member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals assumption

end Percolator.Verify.AbstractVaultSettleStage

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSettleStage."
