import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.AbstractInsuranceSpecs
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.DispatchFrameTactic
/-! `handleWithdrawK` stage split (`wdGuard` / `wdGate` / `wdCap` /
    `wdPost` / `wdIns` / `wdPay`) and guard runs. -/

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.DoStep Percolator.Verify.TypedInsCpiForward LeanSVM.Verify.CpiInvokeAuto TxBuilderAuto
open LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
namespace Percolator.Verify.AbstractInsWithdrawExists

/-- Runtime configuration fields untouched by memory and stack-pointer writes. -/
structure SameCfg (s t : SvmState) : Prop where
  base : t.cpiBaselineMem = s.cpiBaselineMem
  slots : t.cpiBaselineSlots = s.cpiBaselineSlots
  linked : t.linkedCalleeProgs = s.linkedCalleeProgs
  priv : t.callerSlotPrivileges = s.callerSlotPrivileges
  alloc : t.txDataAllocated = s.txDataAllocated
  handler : t.cpiHandler = s.cpiHandler
  caller : t.callerProgramId = s.callerProgramId
  slot : t.slot = s.slot

theorem SameCfg.refl (s : SvmState) : SameCfg s s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem SameCfg.trans {s u t : SvmState} (h : SameCfg u t) (g : SameCfg s u) : SameCfg s t :=
  ⟨h.1.trans g.1, h.2.trans g.2, h.3.trans g.3, h.4.trans g.4, h.5.trans g.5, h.6.trans g.6, h.7.trans g.7,
    h.8.trans g.8⟩
theorem SameCfg.write (s : SvmState) (p : Ptr) (v : UInt64) : SameCfg s (s.writeU64 p v) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sysGetClock_cfg {p : UInt64} {rc : UInt64} {s t : SvmState} (h : sysGetClock p s = .ok rc t) :
    SameCfg s t := by
  unfold sysGetClock at h
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stackAlloc_cfg {n : UInt64} {a : Ptr} {s t : SvmState} (h : stackAlloc n s = .ok a t) : SameCfg s t :=
  ((stackAlloc_ok_iff ..).mp h).2 ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem getClockSlot_cfg {r : UInt64} {s t : SvmState} (h : InsuranceModule.getClockSlot s = .ok r t) :
    SameCfg s t := by
  obtain ⟨buf, s1, h1, rc, s2, h2, u, s3, ⟨-, rfl⟩, -, rfl⟩ := by
    simpa only [InsuranceModule.getClockSlot, bind_ok_iff, require_ok_iff, rawLoadU64_ok_iff] using h
  exact (sysGetClock_cfg h2).trans (stackAlloc_cfg h1)

/-- Stage G/H: guarded Core CPI (when `payout > 0`) and the final log. -/
def wdPay (kind : UInt8) (pool dex mkt destTok mint vaultPda tokProg percProg : AccountView) (pData : Ptr)
    (burnShares payout newTotSh ins : UInt64) : SolanaM Unit := do
  if payout > 0 then
    SolanaM.require (← AccountView.isWritable dex) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable mkt) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable destTok) Err.invalidAccountData
    SolanaM.require (← AccountView.isWritable vaultPda) Err.invalidAccountData
    LeanSVM.Token2022.checkTokenOr2022ProgWithErr tokProg PErr.invalidTokenProg
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  dex
    storeU64 accs7 8  mkt
    storeU64 accs7 16 pool
    storeU64 accs7 24 destTok
    storeU64 accs7 32 mint
    storeU64 accs7 40 vaultPda
    storeU64 accs7 48 tokProg
    let bump ← loadU8 pData InsPoolOff.bump
    cpiWithdrawInsurance percProg accs7 payout (AccountView.keyPtr mkt) (pData + InsPoolOff.cooldownSlots)
      (pData + InsPoolOff.withdrawDelaySlots) bump
      (poolWithdrawOp kind) (poolTag kind)
  log64 EVT_INS_WITHDRAW burnShares payout newTotSh ins

/-- Stage D: the live matching market's cash bucket, or `0` for a closed or mismatched-id market. -/
def wdIns (kind : UInt8) (percProg mkt : AccountView) (pData : Ptr) : SolanaM UInt64 := do
  if (← pubkeyEq (AccountView.ownerPtr mkt) (AccountView.keyPtr percProg)) &&
     (← AccountView.dataLen mkt) >= MktOff.size &&
     (← loadU32 (AccountView.dataPtr mkt) MktOff.magic) == MAGIC_MARKET &&
     (← loadU64 (AccountView.dataPtr mkt) MktOff.marketId) ==
       (← loadU64 pData InsPoolOff.marketId) then
    loadU64 (AccountView.dataPtr mkt) (poolCashOff kind)
  else pure 0

/-- Stage E-F: market cash read, payout, effects. -/
def wdPost (kind : UInt8) (pool _receipt dex mkt destTok mint vaultPda tokProg percProg : AccountView)
    (pData rData : Ptr) (burnShares curSh totSh delay capLimit minPayout : UInt64) : SolanaM Unit := do
  let ins ← wdIns kind percProg mkt pData
  let livePayout ← mulDiv64 burnShares ins totSh
  let payout := if livePayout <= capLimit then livePayout else capLimit
  SolanaM.require (payout >= minPayout) IErr.minPayoutNotMet
  let newRecSh := curSh - burnShares
  let newTotSh := totSh - burnShares
  storeU64 rData InsRecOff.shares newRecSh
  let oldMin ← loadU64 rData InsRecOff.minShares
  let newMin := if newRecSh == 0 then 0 else if oldMin <= newRecSh then oldMin else newRecSh
  storeU64 rData InsRecOff.minShares newMin
  storeU64 pData InsPoolOff.totalShares newTotSh
  commitExitQueue rData delay burnShares capLimit
  wdPay kind pool dex mkt destTok mint vaultPda tokProg percProg pData burnShares payout newTotSh ins

/-- Stage C: delay read, exit cap and everything after. -/
def wdCap (kind : UInt8) (pool receipt dex mkt destTok mint vaultPda tokProg percProg : AccountView)
    (pData rData : Ptr) (burnShares curSh totSh minPayout : UInt64) : SolanaM Unit := do
  let delay ← loadU64 pData InsPoolOff.withdrawDelaySlots
  let capLimit ← exitCapLimit rData delay burnShares
  wdPost kind pool receipt dex mkt destTok mint vaultPda tokProg percProg pData rData burnShares curSh totSh
    delay capLimit minPayout

/-- Stage B: cooldown gate. -/
def wdGate (kind : UInt8) (pool receipt dex mkt destTok mint vaultPda tokProg percProg : AccountView)
    (pData rData : Ptr) (burnShares curSh totSh minPayout : UInt64) : SolanaM Unit := do
  let cd ← loadU64 pData InsPoolOff.cooldownSlots
  if cd > 0 then
    let curSlot ← getClockSlot
    let depSlot ← loadU64 rData InsRecOff.lastDepositSlot
    let unlockSlot ← checkedAdd64 depSlot cd
    SolanaM.require (curSlot >= unlockSlot) IErr.cooldownActive
  wdCap kind pool receipt dex mkt destTok mint vaultPda tokProg percProg pData rData burnShares curSh totSh minPayout

/-- Receipt ownership, size, magic and pool/owner binding checks of `handleWithdrawK`. -/
def checkInsReceipt (pool receipt owner : AccountView) (progId : Ptr) : SolanaM Unit := do
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == InsRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData InsRecOff.magic) == MAGIC_INS_RECPT) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + InsRecOff.pool)  (AccountView.keyPtr pool))  IErr.poolMismatch
  SolanaM.require (← pubkeyEq (rData + InsRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch

/-- Stage A: guards. -/
def wdGuard (kind : UInt8) (pool receipt owner dex mkt destTok mint vaultPda tokProg percProg : AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) : SolanaM Unit := do
  requireNonDup pool
  requireNonDup receipt
  requireNonDup owner
  requireNonDup dex
  requireNonDup mkt
  requireNonDup destTok
  requireNonDup mint
  requireNonDup vaultPda
  requireNonDup tokProg
  requireNonDup percProg
  SolanaM.require (← AccountView.isWritable pool) Err.invalidAccountData
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  checkInsPool pool progId
  let pData := AccountView.dataPtr pool
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (pData + InsPoolOff.percolatorProg)) IErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr dex)      (pData + InsPoolOff.dex))            IErr.dexMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mkt)      (pData + InsPoolOff.market))         IErr.mktMismatch
  SolanaM.require (← pubkeyEq (AccountView.keyPtr mint)     (pData + InsPoolOff.quoteMint))      IErr.mintMismatch
  checkInsReceipt pool receipt owner progId
  let rData := AccountView.dataPtr receipt
  let burnShares ← loadU64 ix.ptr 1
  let minPayout ← if ix.len == 17 then loadU64 ix.ptr 9 else pure 0
  SolanaM.require (burnShares > 0) PErr.invalidParams
  let curSh ← loadU64 rData InsRecOff.shares
  let totSh ← loadU64 pData InsPoolOff.totalShares
  SolanaM.require (curSh <= totSh) PErr.nonzeroState
  SolanaM.require (burnShares <= curSh) PErr.insufficientFunds
  SolanaM.require (totSh > 0) PErr.nonzeroState
  wdGate kind pool receipt dex mkt destTok mint vaultPda tokProg percProg pData rData burnShares curSh totSh minPayout

theorem ite_bind' {α β : Type} (c : Prop) [Decidable c] (a b : SolanaM α) (k : α → SolanaM β) :
    ((if c then a else b) >>= k) = if c then a >>= k else b >>= k :=
  apply_ite (· >>= k) c a b

theorem handler_eq (kind : UInt8) (input : Ptr) :
    handleWithdrawK kind input = (Input.parseIxOnly input >>= fun r =>
      match r with
      | (n, pool, ix, progId) =>
        SolanaM.require (n >= 10 && ix.len >= 9) Err.invalidInstructionData >>= fun _ =>
        AccountView.nextCursor pool >>= fun receipt =>
        AccountView.nextCursor receipt >>= fun owner =>
        AccountView.nextCursor owner >>= fun dex =>
        AccountView.nextCursor dex >>= fun mkt =>
        AccountView.nextCursor mkt >>= fun destTok =>
        AccountView.nextCursor destTok >>= fun mint =>
        AccountView.nextCursor mint >>= fun vaultPda =>
        AccountView.nextCursor vaultPda >>= fun tokProg =>
        AccountView.nextCursor tokProg >>= fun percProg =>
        wdGuard kind pool receipt owner dex mkt destTok mint vaultPda tokProg percProg ix progId) := by
  unfold handleWithdrawK wdGuard checkInsReceipt wdGate wdCap wdPost wdIns wdPay
  simp only [bind_assoc, ite_bind']

theorem bind_step {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t u : SvmState} {a : α} {b : β}
    (first : f s = .ok a t) (next : k a t = .ok b u) : (f >>= k) s = .ok b u :=
  (bind_ok_iff ..).mpr ⟨a, t, first, next⟩

theorem bind_same {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s : SvmState} {a : α}
    (h : f s = .ok a s) : (f >>= k) s = k a s := by
  simp [bind, SolanaM.bind, h]

theorem guard {p : Bool} {err : UInt64} {s : SvmState} (h : p = true) : SolanaM.require p err s = .ok () s :=
  (require_ok_iff ..).mpr ⟨h, rfl⟩

theorem bind_pk {α : Type} {p1 p2 : Ptr} {err : UInt64} {k : Unit → SolanaM α} {s : SvmState}
    (h : readPubkey s p1 = readPubkey s p2) :
    (pubkeyEq p1 p2 >>= fun ok => SolanaM.require ok err >>= k) s = k () s := by
  rw [bind_same (fwd_pubkeyEq_true _ _ s h).run, bind_same (guard rfl)]

theorem bind_wr {α : Type} {a : AccountView} {err : UInt64} {k : Unit → SolanaM α} {s : SvmState}
    (h : (s.readU8 (a + ABI.accIsWritableOffset) != 0) = true) :
    (AccountView.isWritable a >>= fun ok => SolanaM.require ok err >>= k) s = k () s := by
  rw [bind_same (fwd_isWritable a s).run, bind_same (guard h)]

theorem sp_sub {s : SvmState} (n : UInt64) (m : Nat) (hm : n.toNat = m) (h : StackRoom s m) :
    (s.stackSp - n).toNat = s.stackSp.toNat - m :=
  hm ▸ u64_sub_toNat_noWrap (hm ▸ h.1)

theorem checkInsPool_run {s : SvmState} {pool : AccountView} {progId : Ptr}
    (own : readPubkey s (AccountView.ownerPtr pool) = readPubkey s progId)
    (len : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset))
    (mag : s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL) :
    checkInsPool pool progId s = .ok () s := by
  unfold checkInsPool
  rw [bind_pk own, bind_same (fwd_dataLen pool s).run, bind_same (guard (by simpa using len)),
    bind_same (fwd_loadU32 _ _ s).run, guard (by simpa using mag)]

theorem checkInsReceipt_run {s : SvmState} {pool receipt owner : AccountView} {progId : Ptr}
    (own : readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId)
    (len : s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size)
    (mag : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT)
    (pl : readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = readPubkey s (AccountView.keyPtr pool))
    (ow : readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = readPubkey s (AccountView.keyPtr owner)) :
    checkInsReceipt pool receipt owner progId s = .ok () s := by
  unfold checkInsReceipt
  rw [bind_pk own, bind_same (fwd_dataLen receipt s).run, bind_same (guard (by simpa using len)),
    bind_same (fwd_loadU32 _ _ s).run, bind_same (guard (by simpa using mag)), bind_pk pl,
    bind_same (fwd_pubkeyEq_true _ _ s ow).run, guard rfl]

/-! ### Frames -/

/-- A successful run with config preservation, a memory footprint and a bounded stack drop. -/
def Run {α : Type} (W : Ptr → Prop) (k : Nat) (m : SolanaM α) (s : SvmState) (P : α → SvmState → Prop) : Prop :=
  ∃ r t, m s = .ok r t ∧ SameCfg s t ∧ MemStackOr s t W ∧ StackStep s t k ∧ P r t

theorem Run.bind {α β : Type} {W V : Ptr → Prop} {k l : Nat} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    {P : α → SvmState → Prop} {Q : β → SvmState → Prop} (h : Run W k m s P)
    (g : ∀ r t, SameCfg s t → MemStackOr s t W → StackStep s t k → P r t → Run V l (f r) t Q) :
    Run (fun p => W p ∨ V p) (k + l) (m >>= f) s Q := by
  obtain ⟨r, t, run, c, mem, stk, post⟩ := h
  obtain ⟨r', u, run', c', mem', stk', post'⟩ := g r t c mem stk post
  exact ⟨r', u, bind_step run run', c'.trans c, mem.trans_union mem', stk.trans stk', post'⟩

/-- A state-preserving prefix step. -/
theorem Run.bind_eq {α β : Type} {W : Ptr → Prop} {k : Nat} {m : SolanaM α} {f : α → SolanaM β} {s : SvmState}
    {r : α} {Q : β → SvmState → Prop} (h : m s = .ok r s) (g : Run W k (f r) s Q) : Run W k (m >>= f) s Q :=
  let ⟨r', u, run', rest⟩ := g
  ⟨r', u, bind_step h run', rest⟩

end Percolator.Verify.AbstractInsWithdrawExists

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsWithdrawExists."
