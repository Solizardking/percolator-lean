import Percolator.Verify.AbstractShareLedgerInsE
import Percolator.Verify.TypedInsCpiForward
/-! Pre-CPI field and decoded-CPI commit building blocks for insurance deposits. -/
namespace Percolator.Verify.AbstractShareLedgerInsDeposit
open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerIns
open Percolator.Verify.TypedModuleMathAndIns
structure DepositLayout (a : InsLiquidityAccounts) : Prop where
  poolSpan : SpanValid a.pool.dataPtr InsPoolOff.size
  receiptSpan : SpanValid a.receipt.dataPtr InsRecOff.size
  separate : spansDisjoint a.pool.dataPtr InsPoolOff.size a.receipt.dataPtr InsRecOff.size
  poolKey : SpanValid a.pool.keyPtr 32
  ownerKey : SpanValid a.owner.keyPtr 32
  poolKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.pool.keyPtr 32
  ownerKeySeparate : spansDisjoint a.receipt.dataPtr InsRecOff.size a.owner.keyPtr 32
theorem deposit_bundle_layout {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : InsLiquidityAccounts} (pool : a.pool = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.owner = b.slotPtr 2) (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) : DepositLayout a := by
  have p := FrameAuto.slot_data_span (b := b) (i := 0) (w := InsPoolOff.size) (nd 0)
    (Nat.le_trans poolSize (Nat.le_add_right _ _))
  have r := FrameAuto.slot_data_span (b := b) (i := 1) (w := InsRecOff.size) (nd 1)
    (Nat.le_trans recSize (Nat.le_add_right _ _))
  have key (i : Fin 10) :
      FrameAuto.WithinSlot b i (AccountView.keyPtr (b.slotPtr i.val)) 32 :=
    FrameAuto.slot_subspan (off := ABI.accKeyOffset) (nd i) (by
      change 8 + 32 ≤ 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  constructor
  · rw [pool]
    exact FrameAuto.slot_spanValid p (nd 0)
  · rw [rec]
    exact FrameAuto.slot_spanValid r (nd 1)
  · rw [pool, rec]
    exact FrameAuto.slots_disjoint p r (by decide) (nd 0) (nd 1)
  · rw [pool]
    exact FrameAuto.slot_spanValid (key 0) (nd 0)
  · rw [owner]
    exact FrameAuto.slot_spanValid (key 2) (nd 2)
  · rw [rec, pool]
    exact FrameAuto.slots_disjoint r (key 0) (by decide) (nd 1) (nd 0)
  · rw [rec, owner]
    exact FrameAuto.slots_disjoint r (key 2) (by decide) (nd 1) (nd 2)
def DepositInit (a : InsLiquidityAccounts) (priced initialized : SvmState) : Prop :=
  (if priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then do
    SolanaM.require (← AccountView.isSigner a.receipt) Err.missingRequiredSignature
    CPI.zeroWords a.receipt.dataPtr 0 (InsRecOff.size >>> 3)
    storeU32 a.receipt.dataPtr InsRecOff.magic MAGIC_INS_RECPT
    pubkeyCopy (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr
    pubkeyCopy (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr
  else do
    SolanaM.require (priced.readU32 (a.receipt.dataPtr + InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.pool) a.pool.keyPtr) IErr.poolMismatch
    SolanaM.require (← pubkeyEq (a.receipt.dataPtr + InsRecOff.owner) a.owner.keyPtr) PErr.ownerMismatch)
    priced = .ok () initialized
def DepositWrites (a : InsLiquidityAccounts) (initialized written : SvmState)
    (minted newTotal : UInt64) (accs : Ptr) : Prop :=
  (do
    let oldShares ← loadU64 a.receipt.dataPtr InsRecOff.shares
    let oldMin ← loadU64 a.receipt.dataPtr InsRecOff.minShares
    let newShares ← checkedAdd64 oldShares minted
    let slot ← InsuranceModule.getClockSlot
    storeU64 a.pool.dataPtr InsPoolOff.totalShares newTotal
    storeU64 a.receipt.dataPtr InsRecOff.shares newShares
    storeU32 a.receipt.dataPtr InsRecOff.lastDepositBucket ((slot >>> 4) &&& 0xFFFFFFFF).toUInt32
    storeU64 a.receipt.dataPtr InsRecOff.lastDepositSlot slot
    storeU64 a.receipt.dataPtr InsRecOff.startSlot slot
    storeU64 a.receipt.dataPtr InsRecOff.minShares
      (if oldShares == 0 then newShares else if oldMin ≤ newShares then oldMin else newShares)
    let accs ← stackAlloc 56
    storeU64 accs 0 a.dex
    storeU64 accs 8 a.market
    storeU64 accs 16 a.owner
    storeU64 accs 24 a.token
    storeU64 accs 32 a.mint
    storeU64 accs 40 a.vault
    storeU64 accs 48 a.tokenProgram
    pure accs) initialized = .ok accs written
structure DepositFields (a : InsLiquidityAccounts) (initial written : SvmState)
    (minted newTotal : UInt64) : Prop where
  frame : MemStackOr initial written (fun x => inSpan a.pool.dataPtr InsPoolOff.size x ∨
    inSpan a.receipt.dataPtr InsRecOff.size x)
  total : written.readU64 (a.pool.dataPtr + InsPoolOff.totalShares) = newTotal
  shares : (written.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat =
    (if initial.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
      else (initial.readU64 (a.receipt.dataPtr + InsRecOff.shares)).toNat) + minted.toNat
  pending : written.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares) =
    (if initial.readU32 (a.receipt.dataPtr + InsRecOff.magic) == 0 then 0
      else initial.readU64 (a.receipt.dataPtr + InsRecOff.pendingWithdrawShares))
  magic : written.readU32 (a.receipt.dataPtr + InsRecOff.magic) = MAGIC_INS_RECPT
  binding : readPubkey written (a.receipt.dataPtr + InsRecOff.pool) = accKey initial a.pool
  step : MathSpecs.StackStep initial written 112
  handler : written.cpiHandler = initial.cpiHandler
  delay : written.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots) =
    initial.readU64 (a.pool.dataPtr + InsPoolOff.withdrawDelaySlots)
def DepositPricingRun (amount total nav minted newTotal : UInt64) (s t : SvmState) : Prop :=
  (if total == 0 then do
    SolanaM.require (decide (amount > DEAD_INS_SHARES)) PErr.invalidParams
    let next ← checkedAdd64 nav amount
    pure (amount - DEAD_INS_SHARES, next)
  else do
    SolanaM.require (decide (nav > 0)) IErr.poolWipedOut
    let minted ← Math.mulDiv64 amount total nav
    SolanaM.require (decide (minted > 0)) PErr.invalidParams
    let next ← checkedAdd64 total minted
    pure (minted, next)) s = .ok (minted, newTotal) t
def DepositPriceEquation (amount total nav minted newTotal : UInt64) : Prop :=
  (total.toNat = 0 ∧ DEAD_INS_SHARES.toNat < amount.toNat ∧
    minted.toNat = amount.toNat - DEAD_INS_SHARES.toNat ∧ newTotal.toNat = nav.toNat + amount.toNat) ∨
  (0 < total.toNat ∧ newTotal.toNat = total.toNat + minted.toNat)
theorem deposit_pre_cpi_fields {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (nd : ∀ i, b.nonDup i = true)
    {a : InsLiquidityAccounts} (pool : a.pool = b.slotPtr 0) (rec : a.receipt = b.slotPtr 1)
    (owner : a.owner = b.slotPtr 2) (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size)
    (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) {initial navState priced initialized written : SvmState}
    {kind : UInt8} {amount nav minted newTotal : UInt64} {accs : Ptr} (room : MathSpecs.StackRoom initial 113)
    (navRun : depositNav kind a.market.dataPtr initial = .ok nav navState)
    (pricing : DepositPricingRun amount (navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares))
      nav minted newTotal navState priced) (init : DepositInit a priced initialized)
    (writes : DepositWrites a initialized written minted newTotal accs) :
    DepositFields a initial written minted newTotal ∧
      DepositPriceEquation amount (navState.readU64 (a.pool.dataPtr + InsPoolOff.totalShares)) nav minted newTotal := by
  have layout := deposit_bundle_layout b nd pool rec owner poolSize recSize
  obtain ⟨navStep, navFrame, navHandler⟩ := ins_deposit_nav_frame (room.mono (by decide)) navRun
  have navRoom : MathSpecs.StackRoom navState 8 := by
    have lower := navStep.1
    have enough := room.1
    exact ⟨by omega, Nat.le_trans navStep.2 room.2⟩
  obtain ⟨priceStep, priceFrame, priceHandler, priceEquation⟩ := ins_deposit_pricing navRoom pricing
  have before := navFrame.trans_false_left priceFrame
  have pricedRoom : 97 ≤ priced.stackSp.toNat := by
    have lowerNav := navStep.1
    have lowerPrice := priceStep.1
    have enough := room.1
    omega
  have pricedHi := Nat.le_trans priceStep.2 (Nat.le_trans navStep.2 room.2)
  obtain ⟨frame, writeStep, total, shares, pending, magic, binding, delay, _, _, writeHandler⟩ :=
    ins_deposit_init_writes_frame pricedRoom pricedHi layout.poolSpan layout.receiptSpan layout.separate
      layout.poolKey layout.ownerKey layout.poolKeySeparate layout.ownerKeySeparate init writes
  have clean {p size : Ptr} (valid : SpanValid p size) : AccMemUnchanged initial priced p size :=
    before.accMemUnchanged (Nat.le_trans room.2 valid.1) (fun _ _ hit => hit)
  have oldMagic := (clean layout.receiptSpan).readU32 (off := InsRecOff.magic) layout.receiptSpan (by decide)
  have oldShares := (clean layout.receiptSpan).readU64 (off := InsRecOff.shares) layout.receiptSpan (by decide)
  have oldPending := (clean layout.receiptSpan).readU64 (off := InsRecOff.pendingWithdrawShares)
    layout.receiptSpan (by decide)
  have oldDelay := (clean layout.poolSpan).readU64 (off := InsPoolOff.withdrawDelaySlots) layout.poolSpan (by decide)
  have oldKey := (clean layout.poolKey).readPubkey (off := 0) layout.poolKey (by decide)
  simp only [u64_add_0] at oldKey
  refine ⟨⟨(before.to_memStackOr room.2).stack_then frame, total, ?_, ?_, magic, ?_,
    (navStep.trans priceStep).trans writeStep, writeHandler.trans (priceHandler.trans navHandler), ?_⟩, priceEquation⟩
  · simpa only [← oldMagic, ← oldShares] using shares
  · simpa only [← oldMagic, ← oldPending] using pending
  · exact binding.trans oldKey.symm
  · exact delay.trans oldDelay.symm
def DepositReadback {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (s t : SvmState) : Prop :=
  let post := commitTx c metas signers t
  insTotalShares post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.totalShares)).toNat ∧
    insSharesOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.shares)).toNat ∧
    insPendingOf post (b.key 1) = (s.readU64 (b.dataPtr 1 + InsRecOff.pendingWithdrawShares)).toNat ∧
    byteArrayReadU32 (post.acctOrEmpty (b.key 1)).data InsRecOff.magic.toNat =
      s.readU32 (b.dataPtr 1 + InsRecOff.magic) ∧
    byteArrayReadPubkey (post.acctOrEmpty (b.key 1)).data InsRecOff.pool.toNat =
      readPubkey s (b.dataPtr 1 + InsRecOff.pool) ∧
    insDelayOf post (b.key 0) = (s.readU64 (b.dataPtr 0 + InsPoolOff.withdrawDelaySlots)).toNat
def DepositCpiFrame {progId : Pubkey} {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) (pool : Pubkey) (call : CpiCallArgs) (s u t : SvmState) : Prop :=
  (∀ j, TxCommitFrame.WritableSlot b j → (b.acct j).owner = progId → TxCommitFrame.SlotReadback b t j ∧
      AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) ∧
  (∀ j (info : CpiAccountInfo), b.nonDup j = true → info ∈ (call.inv u).infos →
    cpiMetaAllowsWrite u.mem (call.inv u) info = true → memEq32 u.mem info.ownerPtr (call.inv u).progKeyPtr = true →
    info.ownerPtr = AccountView.ownerPtr (b.slotPtr j.val) →
    info.lamportsPtr = b.slotPtr j.val + ABI.accLamportsOffset →
    info.dataPtr = b.dataPtr j.val → info.dataLen = UInt64.ofNat (b.acct j).data.size → (b.acct j).owner ≠ progId →
    ¬ InsRecBound progId pool (commitTx c metas signers t) (b.key j))
theorem ins_liquidity_post_cpi_readback {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    (b : TxSlotBundle c metas signers ix progId 10) {s u t : SvmState} {call : CpiCallArgs}
    (facts : DepositCpiFrame b pool call s u t)
    (poolWritable : TxCommitFrame.WritableSlot b 0) (recWritable : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size) (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) :
    DepositReadback b s t ∧ DepositCpiFrame b pool call s u t := by
  have owned := facts.1
  obtain ⟨poolRead, poolFrame⟩ := owned 0 poolWritable poolOwner
  obtain ⟨recRead, recFrame⟩ := owned 1 recWritable recOwner
  have narrow (j : Fin 10) (nd : b.nonDup j = true) {size : UInt64}
      (fit : size.toNat ≤ (b.acct j).data.size)
      (same : AccMemUnchanged s t (b.dataPtr j.val) (UInt64.ofNat (b.acct j).data.size)) :
      AccMemUnchanged s t (b.dataPtr j.val) size := by
    have bound := (b.slot_info nd).2.1
    have sizeEq : (UInt64.ofNat (b.acct j).data.size).toNat = (b.acct j).data.size :=
      UInt64.toNat_ofNat_of_lt' (by
        change (b.acct j).data.size < 2 ^ 64
        omega)
    have fit' : size.toNat ≤ (UInt64.ofNat (b.acct j).data.size).toNat := by
      rw [sizeEq]
      exact fit
    intro x hit
    apply same x
    exact ⟨hit.1, Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left fit' _)⟩
  exact ⟨ins_liquidity_commit_readback poolRead recRead poolSize recSize
    (narrow 0 poolWritable.1 poolSize poolFrame) (narrow 1 recWritable.1 recSize recFrame), facts⟩
theorem deposit_post_cpi_commit {progId pool : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} (b : TxSlotBundle c metas signers ix progId 10)
    {s u t : SvmState} {call : CpiCallArgs} {program : AccountView} {data : LeanSVM.ByteSlice}
    {entries : List CpiInvokeAuto.MetaEntry} {views : List AccountView} {k : Nat}
    (wire : CpiInvokeAuto.CpiInvokeSpec s u call program data entries views)
    (frame : AccountFrameAuto.StepFrame (CpiInvokeAuto.writableByte call u) k s t)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (headers : ∀ i, b.nonDup i = true → AccMemUnchanged b.sPre s (b.slotPtr i.val) 88)
    (mapped : ∀ a ∈ views, ∃ i : Fin 10, b.nonDup i = true ∧ a = b.slotPtr i.val)
    (programWindow : CpiInvokeAuto.AccWindow program) (direct : cpiModeOf u (call.inv u) = .direct)
    (env : CpiAgaveStrict progId u.cpiHandler) (ok : CpiInvokeAuto.SignedCpiCallSpec call u t)
    (length : (call.inv u).dataLen = 9) (opcode : u.mem (call.inv u).dataPtr = 8 ∨ u.mem (call.inv u).dataPtr = 24)
    (mintNot82 : ∀ src mnt rest',
      resolveDefaultCpiInfos u.mem (call.inv u) = some (src :: mnt :: rest') → mnt.dataLen ≠ 82)
    (poolWritable : TxCommitFrame.WritableSlot b 0) (recWritable : TxCommitFrame.WritableSlot b 1)
    (poolOwner : (b.acct 0).owner = progId) (recOwner : (b.acct 1).owner = progId)
    (poolSize : InsPoolOff.size.toNat ≤ (b.acct 0).data.size) (recSize : InsRecOff.size.toNat ≤ (b.acct 1).data.size) :
    DepositReadback b s t ∧ DepositCpiFrame b pool call s u t :=
  ins_liquidity_post_cpi_readback b
    (ins_deposit_cpi_commit_frame (pool := pool) b wire frame hi headers mapped
      programWindow direct env ok length opcode mintNot82)
    poolWritable recWritable poolOwner recOwner poolSize recSize
open CpiInvokeAuto
open Percolator.Verify.TypedInsCpiForward
open WireAuto.CpiBufAuto (inAccMem)
end Percolator.Verify.AbstractShareLedgerInsDeposit
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerInsDeposit."
