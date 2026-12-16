import Percolator.Verify.AbstractRewardSettleAndTraceA
namespace Percolator.Verify.AbstractRewardSettleAndTrace
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.RewardModule
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail
open LeanSVM.Verify.ConstructiveAuto
/-- The handler remainder of `handleSettleEpoch` from the active-quote guard onward,
exactly as compiled, including the in-branch sink guards of the `burnMode != 0` arm. -/
def settleTail (n : UInt64) (cfg ep esc tm tp au : AccountView) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr ep
  SolanaM.require ((← loadU64 cData RewOff.activeQuote) > 0) RErr.epochClosed
  SolanaM.require (← pubkeyEq (AccountView.keyPtr ep) (cData + RewOff.activeEpochAcc))
    RErr.epochMismatch
  SolanaM.require ((← loadU8 eData EpochOff.settled) == 0) RErr.epochClosed
  let curSlot ← getSlot
  let endSlot ← loadU64 eData EpochOff.endSlot
  SolanaM.require (curSlot >= endSlot) RErr.epochNotEnded
  SolanaM.require (← pubkeyEq (AccountView.keyPtr esc) (cData + RewOff.targetEscrow))
    RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tm) (cData + RewOff.targetMint))
    RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tp) (cData + RewOff.targetTokProg))
    Err.incorrectProgramId
  let qPot ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids ← loadU64 eData EpochOff.totalBids
  let epId ← loadU64 eData EpochOff.epochId
  let bump ← loadU8 cData RewOff.pdaBump
  let burnMode ← loadU8 cData RewOff.burnMode
  let mut quotePaid : UInt64 := 0
  if totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    quotePaid ← LeanSVM.Math.mulDiv64 qPot totBids denom
    if burnMode == 0 then
      tokenBurnSigned tp esc tm au totBids (AccountView.keyPtr cfg) bump
    else
      SolanaM.require (n >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor tp
      RewardModule.requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok))
        RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
        PErr.aliasedAccounts
      let tDec ← loadU8 cData RewOff.targetDecimals
      CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au totBids tDec TAG_REW_AUTH
        (AccountView.keyPtr cfg) bump
  let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
  let prevRate ← loadU64 cData RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
  storeU8 eData EpochOff.settled 1
  storeU64 eData EpochOff.quotePaid quotePaid
  storeU64 cData RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
  let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
  let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
  storeU64 cData RewOff.rolloverQuote newRoll
  storeU64 cData RewOff.pendingClaims newPend
  storeU64 cData RewOff.totalQuoteSpent newTotQ
  storeU64 cData RewOff.totalTargetBurned newTotB
  storeU64 cData RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate
/-- The remainder of `settleTail` from the escrow-key guard onward. -/
def settleMid (n : UInt64) (cfg ep esc tm tp au : AccountView) : SolanaM Unit := do
  let cData := AccountView.dataPtr cfg
  let eData := AccountView.dataPtr ep
  SolanaM.require (← pubkeyEq (AccountView.keyPtr esc) (cData + RewOff.targetEscrow))
    RErr.vaultMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tm) (cData + RewOff.targetMint))
    RErr.mintMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr tp) (cData + RewOff.targetTokProg))
    Err.incorrectProgramId
  let qPot ← loadU64 eData EpochOff.quotePot
  let virtBids ← loadU64 eData EpochOff.virtBids
  let totBids ← loadU64 eData EpochOff.totalBids
  let epId ← loadU64 eData EpochOff.epochId
  let bump ← loadU8 cData RewOff.pdaBump
  let burnMode ← loadU8 cData RewOff.burnMode
  let mut quotePaid : UInt64 := 0
  if totBids > 0 then
    let denom ← checkedAdd64 totBids virtBids
    quotePaid ← LeanSVM.Math.mulDiv64 qPot totBids denom
    if burnMode == 0 then
      tokenBurnSigned tp esc tm au totBids (AccountView.keyPtr cfg) bump
    else
      SolanaM.require (n >= 7) Err.notEnoughAccountKeys
      let burnSinkTok ← AccountView.nextCursor tp
      RewardModule.requireNonDup burnSinkTok
      SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cData + RewOff.burnSinkTok))
        RErr.sinkMismatch
      SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
        PErr.aliasedAccounts
      let tDec ← loadU8 cData RewOff.targetDecimals
      CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au totBids tDec TAG_REW_AUTH
        (AccountView.keyPtr cfg) bump
  let rollover ← checkedSub64 qPot quotePaid Err.arithmeticOverflow
  let prevRate ← loadU64 cData RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot totBids virtBids
  storeU8 eData EpochOff.settled 1
  storeU64 eData EpochOff.quotePaid quotePaid
  storeU64 cData RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cData RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cData RewOff.pendingClaims) quotePaid
  let newTotQ := RewardModule.satAdd64 (← loadU64 cData RewOff.totalQuoteSpent) quotePaid
  let newTotB := RewardModule.satAdd64 (← loadU64 cData RewOff.totalTargetBurned) totBids
  storeU64 cData RewOff.rolloverQuote newRoll
  storeU64 cData RewOff.pendingClaims newPend
  storeU64 cData RewOff.totalQuoteSpent newTotQ
  storeU64 cData RewOff.totalTargetBurned newTotB
  storeU64 cData RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId quotePaid totBids nextRate
/-- Exact post-state of a successful settle tail: exact settled epoch, rollover, pending-claim,
total and reserve-rate words, untouched claim counters, memory changes only inside `Wsettle`. -/
def SettlePost (cfg ep esc tm sink : AccountView) (t u : SvmState) : Prop :=
  u.readU8 (ep.dataPtr + EpochOff.settled) = 1 ∧
  (u.readU64 (ep.dataPtr + EpochOff.quotePaid)).toNat =
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat = 0 ∧
  (u.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
      ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
        epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
          (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat =
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)).toNat +
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat =
    min (2 ^ 64 - 1) ((t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)).toNat +
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) ∧
  (u.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat =
    nextReserveRateNat (t.readU64 (cfg.dataPtr + RewOff.reserveRateE6)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedQuote) = t.readU64 (ep.dataPtr + EpochOff.claimedQuote) ∧
  u.readU64 (ep.dataPtr + EpochOff.claimedBids) = t.readU64 (ep.dataPtr + EpochOff.claimedBids) ∧
  (∀ x, ¬ Wsettle cfg ep esc tm sink x → u.mem x = t.mem x)
/-- Appending log lines does not disturb any settle post-condition. -/
theorem SettlePost.logs {cfg ep esc tm sink : AccountView} {t u : SvmState} {l : List String}
    (h : SettlePost cfg ep esc tm sink t u) :
    SettlePost cfg ep esc tm sink t { u with logs := l } :=
  h
/-- Inputs of the sink-transfer arm, at the tail entry state. The final field is the
post-CPI stack-room fact the generic CPI certificate does not export. -/
structure SinkIn (t : SvmState) (cfg esc tm tp au sink : AccountView) (tot : UInt64) : Prop where
  base : t.cpiBaselineMem = none
  linked : t.linkedCalleeProgs = []
  callerLen : t.callerProgramId.length = 32
  spl : TransferInputsGeneral t tp esc tm sink au tot
    (t.readU8 (cfg.dataPtr + RewOff.targetDecimals))
  pda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey t cfg.keyPtr)
      (t.readU8 (cfg.dataPtr + RewOff.pdaBump))) t.callerProgramId = pubkeyToBytes (accKey t au)
  off : ConcreteIsOffCurvePda (accKey t au)
  sinkCursor : AccountView.nextCursor tp t = .ok sink t
  sinkNonDup : (t.readU8 sink == ABI.nonDupMarker) = true
  sinkKey : decide (readPubkey t sink.keyPtr = readPubkey t (cfg.dataPtr + RewOff.burnSinkTok)) =
    true
  escNeSink : (!decide (readPubkey t esc.keyPtr = readPubkey t sink.keyPtr)) = true
  roomAfter : ∀ z w : SvmState, StackRoom z 457 →
    (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
    CPI.tokenTransferCheckedSigned tp esc tm sink au tot
        (t.readU8 (cfg.dataPtr + RewOff.targetDecimals)) TAG_REW_AUTH (cfg.keyPtr)
        (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w →
    StackRoom w 8
/-- Inputs of the settle tail at its entry state. The burn arm is quantified over
framed states because no generic burn-CPI certificate exists, the sink arm is the
`SinkIn` contract above. -/
structure SettleIn (t : SvmState) (n : UInt64) (cfg ep esc tm tp au sink : AccountView) : Prop where
  activePos : 0 < (t.readU64 (cfg.dataPtr + RewOff.activeQuote)).toNat
  epKey : decide (readPubkey t ep.keyPtr =
      readPubkey t (cfg.dataPtr + RewOff.activeEpochAcc)) = true
  settled0 : t.readU8 (ep.dataPtr + EpochOff.settled) = 0
  slotGe : (t.readU64 (ep.dataPtr + EpochOff.endSlot)).toNat ≤ t.slot.toNat
  escKey : decide (readPubkey t esc.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetEscrow)) =
    true
  tmKey : decide (readPubkey t tm.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetMint)) = true
  tpKey : decide (readPubkey t tp.keyPtr = readPubkey t (cfg.dataPtr + RewOff.targetTokProg)) =
    true
  room : StackRoom t 520
  align : t.stackSp.toNat % 8 = 0
  virt3 : (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat + 3 < 2 ^ 64
  denomFit : (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat +
    (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  rollFit : (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote)).toNat +
    ((t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat -
      epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
        (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat) < 2 ^ 64
  pendFit : (t.readU64 (cfg.dataPtr + RewOff.pendingClaims)).toNat +
    epochQuotePaidNat (t.readU64 (ep.dataPtr + EpochOff.quotePot)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat
      (t.readU64 (ep.dataPtr + EpochOff.virtBids)).toNat < 2 ^ 64
  burn : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) = 0 →
    ∀ z : SvmState, StackRoom z 457 →
      (∀ x, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = t.mem x) → TailMeta t z →
      ∃ w, tokenBurnSigned tp esc tm au (t.readU64 (ep.dataPtr + EpochOff.totalBids)) cfg.keyPtr
            (t.readU8 (cfg.dataPtr + RewOff.pdaBump)) z = .ok () w ∧
          StackRoom w 8 ∧ TailMeta z w ∧
          (∀ x, ¬ (x.toNat < STACK_MEM_HI.toNat ∨
            Sp (esc.dataPtr + SPL_TOKEN_AMOUNT_OFF) 8 x ∨ Sp (tm.dataPtr + 36) 8 x) → w.mem x = z.mem x)
  sink : (0 < (t.readU64 (ep.dataPtr + EpochOff.totalBids)).toNat) →
    t.readU8 (cfg.dataPtr + RewOff.burnMode) ≠ 0 →
    SinkIn t cfg esc tm tp au sink (t.readU64 (ep.dataPtr + EpochOff.totalBids)) ∧ n ≥ 7
/-- The second half of the settle tail: rollover subtraction, reserve-rate update, the
settled-flag and counter stores, and the settle log, exactly as compiled. -/
def settleTail2 (cfg ep : AccountView) (epId qPot tot virt qp : UInt64) : SolanaM Unit := do
  let rollover ← checkedSub64 qPot qp Err.arithmeticOverflow
  let prevRate ← loadU64 cfg.dataPtr RewOff.reserveRateE6
  let nextRate ← nextReserveRateU64 prevRate qPot tot virt
  storeU8 ep.dataPtr EpochOff.settled 1
  storeU64 ep.dataPtr EpochOff.quotePaid qp
  storeU64 cfg.dataPtr RewOff.activeQuote 0
  let newRoll ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.rolloverQuote) rollover
  let newPend ← checkedAdd64 (← loadU64 cfg.dataPtr RewOff.pendingClaims) qp
  let newTotQ := RewardModule.satAdd64 (← loadU64 cfg.dataPtr RewOff.totalQuoteSpent) qp
  let newTotB := RewardModule.satAdd64 (← loadU64 cfg.dataPtr RewOff.totalTargetBurned) tot
  storeU64 cfg.dataPtr RewOff.rolloverQuote newRoll
  storeU64 cfg.dataPtr RewOff.pendingClaims newPend
  storeU64 cfg.dataPtr RewOff.totalQuoteSpent newTotQ
  storeU64 cfg.dataPtr RewOff.totalTargetBurned newTotB
  storeU64 cfg.dataPtr RewOff.reserveRateE6 nextRate
  log64 EVT_SETTLE_EPOCH epId qp tot nextRate
/-- The sink-burn remainder of the settle midsection plus the second half:
the permissionless sink guards, the checked transfer, then the exact stores. -/
def settleSinkProg (n : UInt64) (cfg ep esc tm tp au _sink : AccountView)
    (epId qPot tot virt qp : UInt64) (bump : UInt8) : SolanaM Unit := do
  SolanaM.require (n >= 7) Err.notEnoughAccountKeys
  let burnSinkTok ← AccountView.nextCursor tp
  RewardModule.requireNonDup burnSinkTok
  SolanaM.require (← pubkeyEq (AccountView.keyPtr burnSinkTok) (cfg.dataPtr + RewOff.burnSinkTok))
    RErr.sinkMismatch
  SolanaM.require (!(← pubkeyEq (AccountView.keyPtr esc) (AccountView.keyPtr burnSinkTok)))
    PErr.aliasedAccounts
  let tDec ← loadU8 cfg.dataPtr RewOff.targetDecimals
  CPI.tokenTransferCheckedSigned tp esc tm burnSinkTok au tot tDec TAG_REW_AUTH
    (AccountView.keyPtr cfg) bump
  settleTail2 cfg ep epId qPot tot virt qp
/-- The exact nested store sequence of the settle tail's second half. -/
def settleWrites (cfg ep : AccountView) (t z1 : SvmState) (qPot qp tot r : UInt64) : SvmState :=
  (((((((z1.writeU8 (ep.dataPtr + EpochOff.settled) 1).writeU64
    (ep.dataPtr + EpochOff.quotePaid) qp).writeU64
    (cfg.dataPtr + RewOff.activeQuote) 0).writeU64
    (cfg.dataPtr + RewOff.rolloverQuote)
    (t.readU64 (cfg.dataPtr + RewOff.rolloverQuote) + (qPot - qp))).writeU64
    (cfg.dataPtr + RewOff.pendingClaims)
    (t.readU64 (cfg.dataPtr + RewOff.pendingClaims) + qp)).writeU64
    (cfg.dataPtr + RewOff.totalQuoteSpent)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalQuoteSpent)) qp)).writeU64
    (cfg.dataPtr + RewOff.totalTargetBurned)
    (RewardModule.satAdd64 (t.readU64 (cfg.dataPtr + RewOff.totalTargetBurned)) tot)).writeU64
    (cfg.dataPtr + RewOff.reserveRateE6) r
end Percolator.Verify.AbstractRewardSettleAndTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSettleAndTrace."
