import Percolator.Verify.AbstractVaultWithdrawSpotSafetyB
namespace Percolator.Verify.AbstractVaultWithdrawSpotSafety
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.WireAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractExactVaultSpecFrame (nav_frame)
open Percolator.Verify.AbstractCpiWitnessKit (checkedResult checkedResult_ok stepPost)
open Percolator.Verify.AbstractVaultWithdrawWitness
open Percolator.Verify.TypedVaultSpotAlignedSufficiency
private theorem winddown_post_full (s t : SvmState)
    (hpay : Percolator.Verify.AbstractVaultWithdrawFull.payoutOfFull terminalWithdrawalAccs
      ⟨17180018216, 9⟩ s = 1)
    (hi : s.readU64 17180018217 = 1 ∧ s.readU64 17179869432 = 1001 ∧ s.readU64 17179869576 = 0 ∧
      s.readU64 17179879992 = 2 ∧ s.readU64 17179880008 = 0 ∧
      s.readU64 17179900808 = 0 ∧ s.readU64 17179953720 = 1000)
    (ht : t.readU64 17179869432 = 1000 ∧ t.readU64 17179869576 = 0 ∧
      t.readU64 17179879992 = 1 ∧ t.readU64 17179900808 = 1 ∧
      t.readU64 17179953720 = 999 ∧ t.readU64 17179921688 = 1 ∧
      t.readU64 17179921672 = 1001 ∧ t.readU64 17179921600 = 0) :
    Percolator.Verify.AbstractVaultWithdrawFull.WithdrawPostFull terminalWithdrawalAccs
      ⟨17180018216, 9⟩ s t (fun _ => True) := by
  refine ⟨fun _ h => False.elim (h (Or.inr trivial)), ?_⟩
  unfold Percolator.Verify.AbstractVaultWithdrawFull.RecQueueFacts
    Percolator.Verify.AbstractVaultWithdrawExists.RecFactsV
    Percolator.Verify.AbstractVaultWithdrawCpi.GateWords
    Percolator.Verify.AbstractVaultWithdrawFull.FiveImGateWords
  rw [hpay]
  simp only [terminalWithdrawalAccs, AccountView.dataPtr, splBalance, SPL_TOKEN_AMOUNT_OFF,
    PvOff.totalShares, PvOff.totalPendingShares, PvRecOff.shares, PvRecOff.pendingWithdrawShares,
    PvRecOff.magic, PvRecOff.withdrawRequestSlot, PvRecOff.withdrawUnlockSlot, PvRecOff.exitCapPayout,
    PflOff.totalIm, PflOff.capital, PflOff.totalLockedMm,
    PortfolioHeader.totalImOff, PortfolioHeader.capitalOff, PortfolioHeader.totalLockedMmOff,
    ABI.accLamportsOffset, ABI.accDataOffset, UInt64.reduceAdd]
  simp [hi, ht]
/-- Concrete open wind-down execution includes framed safety and exact positive settlement accounting. -/
theorem handleWithdrawVault_winddown_without_live_feed_exists :
    ∃ t, Percolator.Verify.AbstractVaultWithdrawFull.WithdrawSafety terminalWithdrawalAccs [17179984744] 14
        (terminalWithdrawalFixture STATUS_WINDDOWN) ∧
      handleWithdrawVault 17179869184 (terminalWithdrawalFixture STATUS_WINDDOWN) = .ok () t ∧
      Percolator.Verify.AbstractVaultWithdrawFull.WithdrawPostFull terminalWithdrawalAccs ⟨17180018216, 9⟩
        (terminalWithdrawalFixture STATUS_WINDDOWN) t (fun _ => True) ∧
      (Percolator.Verify.AbstractVaultWithdrawFull.payoutOfFull terminalWithdrawalAccs ⟨17180018216, 9⟩
        (terminalWithdrawalFixture STATUS_WINDDOWN)).toNat = 1 := by
  have hpay : Percolator.Verify.AbstractVaultWithdrawFull.payoutOfFull terminalWithdrawalAccs
      ⟨17180018216, 9⟩ (terminalWithdrawalFixture STATUS_WINDDOWN) = 1 := by decide +kernel
  exact ⟨terminalWithdrawalPost STATUS_WINDDOWN, withdrawSafety_winddown_dead_feed,
    terminal_handler_run _ (Or.inl rfl),
    winddown_post_full _ _ hpay (by decide +kernel) (terminal_ledger STATUS_WINDDOWN (Or.inl rfl)),
    congrArg UInt64.toNat hpay⟩
private theorem terminal_spl_deltas {status : UInt8}
    (ht : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    let s := terminalWithdrawalFixture status
    let t := terminalWithdrawalPost status
    t.readU64 17179900808 = s.readU64 17179900808 + 1 ∧
    t.readU64 17179953720 + 1 = s.readU64 17179953720 := by
  obtain ⟨_, _, _, htd, htv, _, _, _⟩ := terminal_ledger status ht
  have hs : (terminalWithdrawalFixture status).readU64 17179900808 = 0 ∧
      (terminalWithdrawalFixture status).readU64 17179953720 = 1000 := by
    rcases ht with rfl | rfl
    all_goals decide +kernel
  exact ⟨htd.trans (congrArg (· + 1) hs.1).symm, (congrArg (· + 1) htv).trans hs.2.symm⟩
/-- A dead oracle does not prevent a positive payment through the complete opcode-3 dispatcher. -/
theorem winddown_zero_feed_withdrawal_witness :
    let s := terminalWithdrawalFixture STATUS_WINDDOWN
    let t := terminalWithdrawalPost STATUS_WINDDOWN
    s.readU64 (17179921584 + PflOff.totalIm) = 1 ∧
    s.readU8 17180007824 = 0 ∧ s.readU64 17180007824 = 0 ∧
    handleWithdrawVault 17179869184 s = .ok () t ∧
    PercolatorVault.dispatch 17179869184 s = .ok () t ∧
    t.readU64 (17179869280 + PvOff.totalShares) = 1000 ∧
    t.readU64 17179900808 = s.readU64 17179900808 + 1 ∧
    t.readU64 17179953720 + 1 = s.readU64 17179953720 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    terminal_handler_run _ (Or.inl rfl), (terminal_checked _ (Or.inl rfl)).1,
    (terminal_ledger STATUS_WINDDOWN (Or.inl rfl)).1,
    (terminal_spl_deltas (Or.inl rfl)).1, (terminal_spl_deltas (Or.inl rfl)).2⟩
/-- The same complete withdrawal path also works after resolution, with zeroed oracle data. -/
theorem resolved_zero_feed_withdrawal_witness :
    let s := terminalWithdrawalFixture STATUS_RESOLVED
    let t := terminalWithdrawalPost STATUS_RESOLVED
    handleWithdrawVault 17179869184 s = .ok () t ∧
    PercolatorVault.dispatch 17179869184 s = .ok () t ∧
    t.readU64 17179900808 = s.readU64 17179900808 + 1 ∧
    t.readU64 17179953720 + 1 = s.readU64 17179953720 :=
  ⟨terminal_handler_run _ (Or.inr rfl), (terminal_checked _ (Or.inr rfl)).1,
    (terminal_spl_deltas (Or.inr rfl)).1, (terminal_spl_deltas (Or.inr rfl)).2⟩
/-- End-to-end exit availability with open inventory, a dead oracle, and a positive SPL payment. -/
theorem vault_stalled_oracle_winddown_exit_exists :
    ∃ s t : SvmState,
      s.readU64 (17179921584 + PflOff.totalIm) > 0 ∧
      s.readU8 (17179984832 + MktOff.status) = STATUS_WINDDOWN ∧
      s.readU64 17180007824 = 0 ∧
      PercolatorVault.dispatch 17179869184 s = .ok () t ∧
      (t.readU64 17179900808).toNat = (s.readU64 17179900808).toNat + 1 ∧
      (t.readU64 17179953720).toNat + 1 = (s.readU64 17179953720).toNat :=
  ⟨terminalWithdrawalFixture STATUS_WINDDOWN, terminalWithdrawalPost STATUS_WINDDOWN,
    by decide +kernel, by decide +kernel, by decide +kernel, (terminal_checked _ (Or.inl rfl)).1,
    by
      rw [(terminal_ledger _ (Or.inl rfl)).2.2.2.1]
      decide +kernel,
    by
      rw [(terminal_ledger _ (Or.inl rfl)).2.2.2.2.1]
      decide +kernel⟩
/-- NAV cannot change the open flag or the context's market start/count when they lie above its scratch. -/
theorem nav_preserves_open_inventory_and_market_list
    {vData ctx slot : Ptr} {pfl perc : AccountView} {s t : SvmState} {cap nav : UInt64}
    (room : 192 ≤ s.stackSp.toNat)
    (hp : s.stackSp.toNat ≤ (pfl.dataPtr + PflOff.totalIm).toNat)
    (hpEnd : (pfl.dataPtr + PflOff.totalIm).toNat + 8 ≤ 2 ^ 64)
    (hc : ∀ off ∈ [0, 8, 16], s.stackSp.toNat ≤ (ctx + off).toNat ∧ (ctx + off).toNat + 8 ≤ 2 ^ 64)
    (h : loadFreshPvNav vData pfl perc ctx slot 0 s = .ok (cap, nav) t) :
    t.readU64 (pfl.dataPtr + PflOff.totalIm) = s.readU64 (pfl.dataPtr + PflOff.totalIm) ∧
    ∀ off ∈ [0, 8, 16], t.readU64 (ctx + off) = s.readU64 (ctx + off) := by
  have hf := (nav_frame room h).1
  exact ⟨hf.readU64_preserved hp hpEnd (fun _ _ h => h),
    fun off ho => hf.readU64_preserved (hc off ho).1 (hc off ho).2 (fun _ _ h => h)⟩
/-- Any successful opcode-3 dispatch passes the same status-aware, authenticated spot guard. -/
theorem dispatch_open_requires_spot_aligned {input : Ptr} {s t : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3)
    (h : PercolatorVault.dispatch input s = .ok () t)
    (room : 2000 ≤ s.stackSp.toNat) :
    type_of% (handleWithdrawVault_open_requires_spot_aligned
      (dispatch_op3_is_handleWithdrawVault hp ho h) room) :=
  handleWithdrawVault_open_requires_spot_aligned (dispatch_op3_is_handleWithdrawVault hp ho h) room
/-- Error 509 propagates unchanged through any remainder of the compiled execution. -/
theorem spot_diverged_propagates {α β : Type} {m : SolanaM α} {k : α → SolanaM β} {s t : SvmState}
    (h : m s = .err VErr.spotDiverged t) : (m >>= k) s = .err VErr.spotDiverged t := by
  simp only [bind, SolanaM.bind, h]
/-- A divergent head pair rejects the entire market walk, including any later terminal markets. -/
theorem diverged_pair_rejects_market_walk
    {vData ammData : Ptr} {perc mkt feed : AccountView} {slot ts rem price : UInt64} {s u : SvmState}
    (positive : rem > 0)
    (ready : pairQuote vData ammData perc mkt feed slot ts true s = .ok (some price) u)
    (diverged : u.readU64 (mkt.dataPtr + MktOff.markPrice) ≠ price) :
    pvDepositPairsLoop vData ammData perc mkt feed rem slot ts true s = .err VErr.spotDiverged u := by
  rw [pvDepositPairsLoop]
  simp only [positive, ↓reduceDIte]
  exact spot_diverged_propagates (pvDepositPairAligned_diverged_active_leg_rejects ready diverged)
/-- Executable withdrawal prefix through NAV, carrying the unchanged payout continuation. -/
def withdrawSpotFront (input : Ptr) : SolanaM (Ptr × AccountView × AccountView × Ptr × SolanaM Unit) := do
  let (n, vault, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 11 && ix.len >= 9) Err.invalidInstructionData
  let receipt      ← AccountView.nextCursor vault
  let owner        ← AccountView.nextCursor receipt
  let destTok      ← AccountView.nextCursor owner
  let dex          ← AccountView.nextCursor destTok
  let vaultPfl     ← AccountView.nextCursor dex
  let vaultAuthPda ← AccountView.nextCursor vaultPfl
  let mint         ← AccountView.nextCursor vaultAuthPda
  let dexVault     ← AccountView.nextCursor mint
  let tokProg      ← AccountView.nextCursor dexVault
  let percProg     ← AccountView.nextCursor tokProg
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
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable vault) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable owner) Err.invalidAccountData
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr receipt) (AccountView.keyPtr owner))) PErr.aliasedAccounts
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (vData + PvOff.dex))      PErr.dexMismatch
  checkSplTokenProg tokProg
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
  let curSlot ← PercolatorVault.getClockSlot
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
  -- Issue #52 #1 (F12a): with an open position (`totalIm > 0`), forbid same-slot deposit -> withdraw NAV arbitrage.
  let preIm ← loadU64 (AccountView.dataPtr vaultPfl) PflOff.totalIm
  SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive
  let earlyBurn ← loadU64 ix.ptr 1
  let earlyPend ← loadU64 rData PvRecOff.pendingWithdrawShares
  let pendDec := if earlyBurn >= earlyPend then earlyPend else earlyBurn
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend pendDec
  storeU64 vData PvOff.totalPendingShares newPend
  let nMkts ← pvDepositMktCount vData vaultPfl (n - 1)
  let mktStart ← if n > 11 then AccountView.nextCursor percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then n - 11 else loadedCount
  SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
  let (cap, _) ← loadFreshPvNav vData vaultPfl percProg mCtx curSlot
  return (vData, vaultPfl, percProg, mCtx, AbstractVaultWithdrawExists.hwB1
    ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
    ix curSlot cap mktStart nMkts)
private theorem bind_if {α β : Type} (c : Prop) [Decidable c]
    (m n : SolanaM α) (k : α → SolanaM β) :
    ((if c then m else n) >>= k) = (if c then m >>= k else n >>= k) :=
  apply_ite (· >>= k) c m n
private theorem withdraw_front_factor (input : Ptr) : handleWithdrawVault input = (do
    let (vData, pfl, perc, ctx, tail) ← withdrawSpotFront input
    pvCheckDepositSpotAligned vData pfl perc ctx true
    tail) := by
  rw [AbstractVaultWithdrawExists.handle_split]
  unfold AbstractVaultWithdrawExists.hwPre AbstractVaultWithdrawExists.hwNav AbstractVaultWithdrawExists.hwN2
    withdrawSpotFront
  simp only [bind_assoc, pure_bind, bind_if]
/-- Guard authentication and clock prefix, returning the market walk to be executed. -/
def spotCheckFront (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) : SolanaM (SolanaM Unit) := do
  if (← loadU64 (AccountView.dataPtr pfl) PflOff.totalIm) != 0 then
    let fData := AccountView.dataPtr pfl
    let mktStart ← loadU64 ctx 0
    let nMkts ← loadU64 ctx 16
    let amctx ← pvSkipAccounts mktStart nMkts
    PercolatorVault.requireNonDup amctx
    SolanaM.require (← pubkeyEq (AccountView.keyPtr amctx) (fData + PflOff.matcherCtx)) VErr.matcherNotAllowed
    SolanaM.require (← pubkeyEq (AccountView.ownerPtr amctx) (vData + PvOff.allowedMatcherProg))
      VErr.matcherNotAllowed
    SolanaM.require ((← AccountView.dataLen amctx) == OracleAmmMatcher.AmmOff.size) VErr.matcherNotAllowed
    let ammData := AccountView.dataPtr amctx
    SolanaM.require ((← loadU32 ammData 0) == MAGIC_MRET) VErr.matcherNotAllowed
    let feedStart ← AccountView.nextCursor amctx
    let (curSlot, curTs) ← OracleAdapter.getClockSlotAndTs
    return pvDepositPairsLoop vData ammData perc mktStart feedStart nMkts curSlot curTs true
  else
    return pure ()
theorem check_front_factor (vData : Ptr) (pfl perc : AccountView) (ctx : Ptr) :
    pvCheckDepositSpotAligned vData pfl perc ctx true = (do
      let walk ← spotCheckFront vData pfl perc ctx
      walk) := by
  unfold pvCheckDepositSpotAligned spotCheckFront
  simp only [bind_assoc, pure_bind, bind_if]
/-- A reached guard error is an error of the entire compiled withdrawal, before any payout continuation. -/
theorem withdraw_guard_error {input vData ctx : Ptr} {pfl perc : AccountView}
    {tail : SolanaM Unit} {s navOut t : SvmState}
    (front : withdrawSpotFront input s = .ok (vData, pfl, perc, ctx, tail) navOut)
    (bad : pvCheckDepositSpotAligned vData pfl perc ctx true navOut = .err VErr.spotDiverged t) :
    handleWithdrawVault input s = .err VErr.spotDiverged t := by
  rw [withdraw_front_factor, mbind_ok front]
  exact spot_diverged_propagates bad
/-- Authenticated divergent market anywhere after the guard prefix rejects the guard with 509. -/
theorem check_guard_error {vData ctx : Ptr} {pfl perc : AccountView} {walk : SolanaM Unit}
    {s u t : SvmState}
    (front : spotCheckFront vData pfl perc ctx s = .ok walk u)
    (bad : walk u = .err VErr.spotDiverged t) :
    pvCheckDepositSpotAligned vData pfl perc ctx true s = .err VErr.spotDiverged t := by
  rwa [check_front_factor, mbind_ok front]
/-- A valid execution prefix ending at any divergent active pair in the finite market walk. -/
inductive DivergentWalk (vData ammData : Ptr) (perc : AccountView) (slot ts : UInt64) :
    Ptr → Ptr → UInt64 → SvmState → SvmState → Prop
  | here {mc fc rem : UInt64} {s u : SvmState} {price : UInt64}
      (positive : rem > 0)
      (ready : pairQuote vData ammData perc mc fc slot ts true s = .ok (some price) u)
      (diverged : u.readU64 (dataPtr mc + MktOff.markPrice) ≠ price) :
      DivergentWalk vData ammData perc slot ts mc fc rem s u
  | next {mc fc mn fn rem : UInt64} {s s1 s2 s3 u : SvmState}
      (positive : rem > 0)
      (pair : pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1)
      (market : nextCursor mc s1 = .ok mn s2)
      (feed : nextCursor fc s2 = .ok fn s3)
      (rest : DivergentWalk vData ammData perc slot ts mn fn (rem - 1) s3 u) :
      DivergentWalk vData ammData perc slot ts mc fc rem s u
end Percolator.Verify.AbstractVaultWithdrawSpotSafety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawSpotSafety."
