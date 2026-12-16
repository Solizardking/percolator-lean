import Percolator.Verify.AbstractVaultWithdrawSpotSafetyA
namespace Percolator.Verify.AbstractVaultWithdrawSpotSafety
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.WireAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractExactVaultSpecFrame (nav_frame)
open Percolator.Verify.AbstractCpiWitnessKit (checkedResult checkedResult_ok stepPost)
open Percolator.Verify.AbstractVaultWithdrawWitness
open Percolator.Verify.TypedVaultSpotAlignedSufficiency
theorem payoutOfFull_le_spot_equity
    (a : Percolator.Verify.AbstractVaultWithdrawExists.Accs) (ix : LeanSVM.ByteSlice) (s : SvmState)
    (h : Percolator.Verify.AbstractVaultWithdrawFull.B1HypFull a ix s)
    (legs : List SpotLeg) (ha : ∀ l ∈ legs, l.aligned)
    (ht : 0 < (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat) :
    let total := (s.readU64 (a.vault.dataPtr + PvOff.totalShares)).toNat
    let burn := (s.readU64 (ix.ptr + 1)).toNat
    let equity := spotEquity (Percolator.Verify.AbstractVaultWithdrawExists.capOf a s).toNat legs
    let payout := (Percolator.Verify.AbstractVaultWithdrawFull.payoutOfFull a ix s).toNat
    equity = (Percolator.Verify.AbstractVaultWithdrawExists.capOf a s).toNat ∧
    payout * total ≤ burn * equity ∧ (total - burn) * equity ≤ total * (equity - payout) := by
  dsimp only
  rw [spot_equity_eq_mark_nav _ _ ha]
  have hb := h.hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  rw [Percolator.Verify.AbstractVaultWithdrawFull.quote_eq]
  exact ⟨rfl, AbstractVaultWithdrawPricing.Quote.bounds _ ht (UInt64.le_trans hb.1.1.2 hb.1.2)⟩
/-- The compiled pair validation prefix, stopping before the final mark comparison. -/
def pairQuote (vData ammData : Ptr) (percProg mkt feed : AccountView)
    (curSlot curTs : UInt64) (isWithdraw : Bool := false) : SolanaM (Option UInt64) := do
  PercolatorVault.requireNonDup mkt
  if !isWithdraw then PercolatorVault.requireNonDup feed
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen mkt) == MktOff.size) Err.invalidAccountData
  let mData := AccountView.dataPtr mkt
  SolanaM.require ((← loadU32 mData MktOff.magic) == MAGIC_MARKET) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (mData + MktOff.dex) (vData + PvOff.dex)) PErr.dexMismatch
  if isWithdraw then
    let status ← loadU8 mData MktOff.status
    if status == STATUS_WINDDOWN || status == STATUS_RESOLVED then return none
    SolanaM.require (status == STATUS_ACTIVE) PErr.invalidStatus
    PercolatorVault.requireNonDup feed
  else
    SolanaM.require ((← loadU64 mData MktOff.lastOracleSlot) == curSlot) PErr.oracleStale
  let mid ← loadU64 mData MktOff.marketId
  let nAllowed := (← loadU8 ammData OracleAmmMatcher.AmmOff.allowedCount).toUInt64
  SolanaM.require (nAllowed >= 1 && nAllowed <= MAX_LEGS) VErr.marketNotAllowed
  let mSlot ← OracleAmmMatcher.findAmmMarketSlotLoop ammData mid 0 nAllowed
  SolanaM.require (mSlot < nAllowed) VErr.marketNotAllowed
  let sPtr := ammData + OracleAmmMatcher.AmmOff.slotsBase + mSlot * OracleAmmMatcher.AmmOff.slotStride
  let feedType   ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.feedType
  let flags      ← loadU8  sPtr OracleAmmMatcher.AmmSlotOff.flags
  let maxFeedAge ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxFeedAge
  let maxConfBps ← loadU64 sPtr OracleAmmMatcher.AmmSlotOff.maxConfBps
  SolanaM.require (feedType != OracleAdapter.FEED_CUSTOM) VErr.matcherNotAllowed
  let (feedP, feedC) ← OracleAdapter.parseOracleFeed feed
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedAccount)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedOwner)
    (sPtr + OracleAmmMatcher.AmmSlotOff.feedId)
    feedType ((flags &&& 1) != 0) false maxFeedAge curSlot curTs
  let maxC ← Math.mulDiv64 feedP maxConfBps BPS_DEN
  SolanaM.require (feedC <= maxC) OracleAdapter.OErr.feedWideConf
  return some feedP
private theorem bind_congr {α β : Type} {m : SolanaM α} {f g : α → SolanaM β}
    (h : ∀ x, f x = g x) : (m >>= f) = (m >>= g) := by
  congr 1
  exact funext h
private theorem pair_quote_factor (vData ammData : Ptr) (perc mkt feed : AccountView) (slot ts : UInt64) :
    pvDepositPairAligned vData ammData perc mkt feed slot ts true = (do
      let q ← pairQuote vData ammData perc mkt feed slot ts true
      match q with
      | none => pure ()
      | some p => SolanaM.require ((← loadU64 mkt.dataPtr MktOff.markPrice) == p) VErr.spotDiverged) := by
  unfold pvDepositPairAligned pairQuote
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind_assoc]
  iterate 10
    apply bind_congr
    intro _
  split
  · simp only [pure_bind]
  · simp only [bind_assoc, pure_bind]
/-- A valid active feed with a diverged mark fails with 509 at the comparison, at every queue delay. -/
theorem pvDepositPairAligned_diverged_active_leg_rejects
    {vData ammData : Ptr} {perc mkt feed : AccountView} {slot ts price : UInt64} {s u : SvmState}
    (ready : pairQuote vData ammData perc mkt feed slot ts true s = .ok (some price) u)
    (diverged : u.readU64 (mkt.dataPtr + MktOff.markPrice) ≠ price) :
    pvDepositPairAligned vData ammData perc mkt feed slot ts true s = .err VErr.spotDiverged u := by
  rw [pair_quote_factor, mbind_ok ready]
  change SolanaM.require (u.readU64 (mkt.dataPtr + MktOff.markPrice) == price) VErr.spotDiverged u = _
  simp [SolanaM.require, diverged, SolanaM.fail]
/-- A terminal market authenticates its market account and never reads the supplied feed. -/
theorem terminal_pair_without_live_feed
    {vData ammData : Ptr} {perc mkt : AccountView} {slot ts : UInt64} {s : SvmState}
    (nd : s.readU8 mkt = ABI.nonDupMarker)
    (owner : readPubkey s mkt.ownerPtr = readPubkey s perc.keyPtr)
    (size : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size)
    (magic : s.readU32 (mkt.dataPtr + MktOff.magic) = MAGIC_MARKET)
    (dex : readPubkey s (mkt.dataPtr + MktOff.dex) = readPubkey s (vData + PvOff.dex))
    (status : s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_WINDDOWN ∨
      s.readU8 (mkt.dataPtr + MktOff.status) = STATUS_RESOLVED) :
    ∀ feed, pvDepositPairAligned vData ammData perc mkt feed slot ts true s = .ok () s :=
  fun _ => TypedVaultSpotAlignedSufficiency.pvDepositPairAligned_exists_of_terminal
    ⟨⟨nd, owner, size, magic, dex⟩, status⟩
private inductive KVTree (α : Type) where
  | e
  | l (k : UInt64) (v : α)
  | n (k : UInt64) (v : α) (lo hi : KVTree α)
private def KVTree.get {α : Type} (d : α) (p : UInt64) : KVTree α → α
  | .e => d
  | .l k v => if p == k then v else d
  | .n k v lo hi => if p < k then lo.get d p else if p == k then v else hi.get d p
private def taTree : KVTree UInt64 :=
  (.n 17179932816 7 (.n 17179900664 4 (.n 17179879832 65791 (.n 17179869280 1414288976 (.n 17179869200 1 (.n
  17179869192 65791 (.l 17179869184 14) .e) (.l 17179869272 304)) (.n 17179869352 6 (.n 17179869320 5 (.l
  17179869288 11) .e) (.l 17179869432 1001))) (.n 17179879960 3 (.n 17179879920 1380734544 (.n 17179879912 152 (.l
  17179879840 2) .e) (.l 17179879928 1)) (.n 17179890328 3 (.n 17179890320 66047 (.l 17179879992 2) .e) (.l
  17179900656 255)))) (.n 17179921584 5625366096 (.n 17179911168 5 (.n 17179911000 5 (.n 17179910992 255 (.l
  17179900736 165) .e) (.l 17179911160 255)) (.n 17179921536 11 (.n 17179921504 6 (.l 17179921496 255) .e) (.l
  17179921576 976))) (.n 17179921744 12 (.n 17179921696 13 (.n 17179921688 1 (.l 17179921672 1001) .e) (.l
  17179921728 513)) (.n 17179921816 1 (.n 17179921808 1 (.l 17179921776 1) .e) (.l 17179932808 255))))) (.n
  17179974408 255 (.n 17179963904 255 (.n 17179953488 9 (.n 17179943224 82 (.n 17179943152 8 (.l 17179943144 255)
  .e) (.l 17179953480 255)) (.n 17179953648 165 (.n 17179953576 9 (.l 17179953568 255) .e) (.l 17179953720 1000)))
  (.n 17179964072 255 (.n 17179963928 10463932726783620124 (.n 17179963920 12428223917890587609 (.l 17179963912
  10637895772709248262) .e) (.l 17179963936 12178014311288245306)) (.n 17179964096 10463932726783620124 (.n
  17179964088 12428223917890587609 (.l 17179964080 10637895772709248262) .e) (.l 17179964104
  12178014311288245306)))) (.n 17179995624 1856 (.n 17179984824 464 (.n 17179984752 12 (.n 17179984744 255 (.l
  17179974416 11) .e) (.l 17179984784 11)) (.n 17179995544 255 (.n 17179984912 900000 (.l 17179984848 5) .e) (.l
  17179995552 13))) (.n 17180007736 255 (.n 17179996016 1 (.n 17179995800 256 (.l 17179995632 1413829197) .e) (.l
  17179996056 14)) (.n 17180018208 9 (.n 17180007816 133 (.l 17180007744 14) .e) (.l 17180018216 259))))))
/-- Serialized terminal fixture with allocated SPL token accounts and a zeroed oracle payload. -/
private def terminalAccountWord (status : UInt8) (p : Ptr) : UInt64 :=
  if p == 17179984832 then ((1347701581 : UInt64) ||| (status.toUInt64 <<< 32))
  else taTree.get 0 p
private def terminalAccountMem (status : UInt8) (p : Ptr) : UInt8 :=
  (terminalAccountWord status (p &&& 18446744073709551608) >>> ((p &&& 7) * 8)).toUInt8
/-- Core payment semantics with committed nested SPL writeback and explicit caller privileges. -/
def terminalWithdrawalFixture (status : UInt8) : SvmState :=
  { mem := terminalAccountMem status, stackSp := 4096, slot := 1
    linkedCalleeProgs := [memReadBytes (terminalAccountMem status) (keyPtr 17179974408) 32]
    callerSlotPrivileges := fun _ => some (true, true)
    cpiHandler := fun mem inv =>
      let amount := memReadU64 mem (inv.dataPtr + 1)
      let dest := 17179900656 + 152
      let source := 17179953568 + 152
      (0, memWriteU64 (memWriteU64 mem dest (memReadU64 mem dest + amount))
        source (memReadU64 mem source - amount)) }
def terminalWithdrawalAccs : Percolator.Verify.AbstractVaultWithdrawExists.Accs :=
  ⟨17179869192, 17179879832, 17179890320, 17179900656, 17179911160, 17179921496,
    17179932808, 17179943144, 17179953568, 17179964072, 17179974408⟩
def terminalWithdrawalPost (status : UInt8) : SvmState :=
  stepPost (PercolatorVault.dispatch 17179869184 (terminalWithdrawalFixture status))
private abbrev terminalInitial := terminalWithdrawalFixture STATUS_WINDDOWN
private abbrev TerminalFrame := Pending 17179869576 terminalInitial
private theorem winddownHeader {w : SvmState} (f : TerminalFrame w) :
    OpenHeader 17179869280 17179921496 17179995544 w := by
  have hi : w.readU64 17179921688 ≠ 0 := by
    rw [r64 f 17179921688 1]
    decide
  exact ⟨hi, r8 f 17179995544 255, key f 17179995552 17179921696, key f 17179995584 17179869448,
    r64 f 17179995624 1856, r32 f 17179995632 MAGIC_MRET⟩
private theorem winddownPair {w : SvmState} (f : TerminalFrame w) :
    Terminal 17179869280 17179974408 17179984744 w :=
  ⟨⟨r8 f 17179984744 255, key f 17179984784 17179974416, r64 f 17179984824 464,
    r32 f 17179984832 MAGIC_MARKET, key f 17179984848 17179869320⟩, Or.inl (r8 f 17179984836 STATUS_WINDDOWN)⟩
/-- A terminal account needs a valid cursor, regardless of the contents of its feed. -/
theorem withdrawSafety_winddown_dead_feed :
    Percolator.Verify.AbstractVaultWithdrawFull.WithdrawSafety terminalWithdrawalAccs [17179984744] 14
      terminalInitial := by
  refine oneMarket 17179995544 17180007736 17180018208 (by decide) (by decide) ?_
    fun _ f => Or.inr ⟨rfl, winddownPair f⟩
  intro w f
  change TerminalFrame w at f
  exact ⟨winddownHeader f, key f 17179921504 17179869352, r64 f 17179921576 976,
    cursor f 17179984744 464 17179995544, cursor f 17179995544 1856 17180007736,
    cursor f 17180007736 133 17180018208⟩
private def terminalLedgerCheck (t : SvmState) : Bool :=
  t.readU64 17179869432 == 1000 && t.readU64 17179869576 == 0 &&
  t.readU64 17179879992 == 1 && t.readU64 17179900808 == 1 &&
  t.readU64 17179953720 == 999 && t.readU64 17179921688 == 1 &&
  t.readU64 17179921672 == 1001 && t.readU64 17179921600 == 0
private def terminalExecutionCheck (status : UInt8) : Bool :=
  checkedResult (PercolatorVault.dispatch 17179869184 (terminalWithdrawalFixture status))
    fun t => terminalLedgerCheck t = true
private theorem terminal_winddown_ok : terminalExecutionCheck STATUS_WINDDOWN = true := by
  decide +kernel
private theorem terminal_resolved_ok : terminalExecutionCheck STATUS_RESOLVED = true := by
  decide +kernel
theorem terminal_checked (status : UInt8)
    (terminal : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    PercolatorVault.dispatch 17179869184 (terminalWithdrawalFixture status) =
      .ok () (terminalWithdrawalPost status) ∧ terminalLedgerCheck (terminalWithdrawalPost status) = true := by
  have h : terminalExecutionCheck status = true := by
    rcases terminal with rfl | rfl
    · exact terminal_winddown_ok
    · exact terminal_resolved_ok
  obtain ⟨u, hd, hl⟩ := checkedResult_ok h
  have eq : terminalWithdrawalPost status = u := by
    unfold terminalWithdrawalPost stepPost
    rw [hd]
  exact ⟨eq ▸ hd, eq ▸ hl⟩
theorem terminal_ledger (status : UInt8)
    (terminal : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    let t := terminalWithdrawalPost status
    t.readU64 17179869432 = 1000 ∧ t.readU64 17179869576 = 0 ∧
    t.readU64 17179879992 = 1 ∧ t.readU64 17179900808 = 1 ∧
    t.readU64 17179953720 = 999 ∧ t.readU64 17179921688 = 1 ∧
    t.readU64 17179921672 = 1001 ∧ t.readU64 17179921600 = 0 := by
  simpa only [terminalLedgerCheck, Bool.and_eq_true, beq_iff_eq, and_assoc] using
    (terminal_checked status terminal).2
private theorem parse_result_eq {input : Ptr} {s : SvmState} {n vault ixPtr ixLen prog : UInt64}
    (good : WitnessAuto.stepOkPred (Input.parseIxOnly input s) (fun v _ =>
      decide (v.1 = n ∧ v.2.1 = vault ∧ v.2.2.1.ptr = ixPtr ∧ v.2.2.1.len = ixLen ∧ v.2.2.2 = prog)) = true) :
    Input.parseIxOnly input s = .ok (n, vault, ⟨ixPtr, ixLen⟩, prog) s := by
  obtain ⟨⟨n', vault', ⟨ptr, len⟩, prog'⟩, t, hp, he⟩ := WitnessAuto.of_stepOkPred good
  obtain rfl := (parseIxOnly_ok_elim input s t _ hp).1
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := of_decide_eq_true he
  exact hp
private def wfTree : KVTree UInt8 :=
  (.n 17179963660 215 (.n 17179910992 255 (.n 17179879834 1 (.n 17179869282 76 (.n 17179869272 48 (.n 17179869194 1
  (.n 17179869192 255 (.l 17179869184 14) .e) (.l 17179869200 1)) (.n 17179869280 80 (.l 17179869273 1) (.l
  17179869281 86))) (.n 17179869352 6 (.n 17179869288 11 (.l 17179869283 84) (.l 17179869320 5)) (.n 17179869433 3
  (.l 17179869432 233) (.l 17179879832 255)))) (.n 17179879960 3 (.n 17179879921 86 (.n 17179879912 152 (.l
  17179879840 2) (.l 17179879920 80)) (.n 17179879923 82 (.l 17179879922 76) (.l 17179879928 1))) (.n 17179890322 1
  (.n 17179890320 255 (.l 17179879992 2) (.l 17179890321 1)) (.n 17179900656 255 (.l 17179890328 3) (.l 17179900664
  4))))) (.n 17179921561 2 (.n 17179921418 76 (.n 17179921408 208 (.n 17179921336 6 (.n 17179921328 255 (.l
  17179911000 5) .e) (.l 17179921368 11)) (.n 17179921416 80 (.l 17179921409 3) (.l 17179921417 70))) (.n
  17179921505 3 (.n 17179921420 1 (.l 17179921419 79) (.l 17179921504 233)) (.n 17179921528 13 (.l 17179921520 1)
  (.l 17179921560 1)))) (.n 17179942984 8 (.n 17179921648 1 (.n 17179921608 1 (.l 17179921576 12) (.l 17179921640
  1)) (.n 17179932648 7 (.l 17179932640 255) (.l 17179942976 255))) (.n 17179963656 6 (.n 17179953320 9 (.l
  17179953312 255) (.l 17179963648 255)) (.n 17179963658 246 (.l 17179963657 221) (.l 17179963659 225)))))) (.n
  17179984401 1 (.n 17179963677 91 (.n 17179963669 235 (.n 17179963665 203 (.n 17179963663 147 (.n 17179963662 161
  (.l 17179963661 101) .e) (.l 17179963664 217)) (.n 17179963667 70 (.l 17179963666 225) (.l 17179963668 206))) (.n
  17179963673 180 (.n 17179963671 172 (.l 17179963670 121) (.l 17179963672 28)) (.n 17179963675 237 (.l 17179963674
  133) (.l 17179963676 95)))) (.n 17179963685 255 (.n 17179963681 140 (.n 17179963679 145 (.l 17179963678 55) (.l
  17179963680 58)) (.n 17179963683 133 (.l 17179963682 245) (.l 17179963684 126))) (.n 17179984320 255 (.n
  17179973984 255 (.l 17179963687 169) (.l 17179973992 11)) (.n 17179984360 11 (.l 17179984328 12) (.l 17179984400
  208))))) (.n 17180007312 255 (.n 17179995201 7 (.n 17179984424 5 (.n 17179984410 84 (.n 17179984409 75 (.l
  17179984408 77) .e) (.l 17179984411 80)) (.n 17179995128 13 (.l 17179995120 255) (.l 17179995200 64))) (.n
  17179995211 84 (.n 17179995209 82 (.l 17179995208 77) (.l 17179995210 69)) (.n 17179995592 1 (.l 17179995377 1)
  (.l 17179995632 14)))) (.n 17180007405 126 (.n 17180007401 241 (.n 17180007392 133 (.l 17180007320 14) (.l
  17180007400 34)) (.n 17180007403 99 (.l 17180007402 35) (.l 17180007404 157))) (.n 17180007473 1 (.n 17180007407
  205 (.l 17180007406 244) (.l 17180007440 1)) (.n 17180017792 3 (.l 17180017784 9) (.l 17180017793 1)))))))
/-- Serialized 14-account withdrawal: one refreshed open short, slot 1, feed price 1,000,000. -/
private def withdrawalFixtureMem (status : UInt8) (mark : UInt64) (dead : Bool) (p : Ptr) : UInt8 :=
  if p == 17179984412 then status else
  if p >= 17179984488 && p < 17179984496 then
    (mark >>> ((p - 17179984488) * 8)).toUInt8 else
  if dead && p >= 17180007400 && p < 17180007533 then 0 else
  wfTree.get 0 p
def withdrawalFixture (status : UInt8) (mark : UInt64) (dead : Bool) : SvmState :=
  { mem := withdrawalFixtureMem status mark dead, stackSp := 4096, slot := 1 }
private def fixtureFeedPrice (s : SvmState) : Option (UInt64 × UInt64) :=
  match OracleAdapter.parseOracleFeed 17180007312 17179995632 17179995664 17179995696
      OracleAdapter.FEED_PYTH_V2 false false 0 1 0 s with
  | .ok prices _ => some prices
  | .err _ _ => none
/-- Mid-ramp stale mark: the complete open-vault withdrawal rejects with error 509. -/
theorem mid_ramp_withdrawal_rejection_witness :
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU64 (17179921416 + PflOff.totalIm) = 1 ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU64 (17179921416 + PflOff.capital) = 1001 ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU8 (17179921560 + LegOff.side) = SIDE_SHORT ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU8 (17179984408 + MktOff.status) = STATUS_ACTIVE ∧
    (withdrawalFixture STATUS_ACTIVE 900000 false).readU64 (17179984408 + MktOff.markPrice) = 900000 ∧
    fixtureFeedPrice (withdrawalFixture STATUS_ACTIVE 900000 false) = some (1000000, 0) ∧
    (SolanaM.runEntry (handleWithdrawVault 17179869184)
      (withdrawalFixture STATUS_ACTIVE 900000 false)).1 = VErr.spotDiverged := by
  decide +kernel
theorem terminal_handler_run (status : UInt8)
    (terminal : status = STATUS_WINDDOWN ∨ status = STATUS_RESOLVED) :
    handleWithdrawVault 17179869184 (terminalWithdrawalFixture status) =
      .ok () (terminalWithdrawalPost status) := by
  apply dispatch_op3_is_handleWithdrawVault (n := 14) (vault := 17179869192)
    (ix := ⟨17180018216, 9⟩) (progId := 17180018225)
  · apply parse_result_eq
    rcases terminal with rfl | rfl
    all_goals decide +kernel
  · rcases terminal with rfl | rfl
    all_goals decide +kernel
  · exact (terminal_checked status terminal).1
end Percolator.Verify.AbstractVaultWithdrawSpotSafety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawSpotSafety."
