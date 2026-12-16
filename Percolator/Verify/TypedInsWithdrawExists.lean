import Percolator.Verify.TypedInsCpiForward
import Percolator.Verify.AbstractInsuranceSpecs
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.Token2022Specs
import LeanSVM.Verify.StructFrameAuto
import LeanSVM.Verify.DispatchFrameTactic
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.InsuranceModule
open LeanSVM.Verify.DoStep Percolator.Verify.TypedInsCpiForward LeanSVM.Verify.CpiInvokeAuto TxBuilderAuto
open LeanSVM.Verify.StructFrameAuto LeanSVM.Verify.DispatchFrameTactic
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
namespace Percolator.Verify.TypedInsWithdrawExists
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
  split at h
  · cases h
    exact SameCfg.refl _
  split at h
  · cases h
  · cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem stackAlloc_cfg {n : UInt64} {a : Ptr} {s t : SvmState} (h : stackAlloc n s = .ok a t) : SameCfg s t := by
  obtain ⟨-, rfl⟩ := (stackAlloc_ok_iff ..).mp h
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem getClockSlot_cfg {r : UInt64} {s t : SvmState} (h : InsuranceModule.getClockSlot s = .ok r t) :
    SameCfg s t := by
  obtain ⟨buf, s1, h1, rc, s2, h2, u, s3, h3, h4⟩ := by
    simpa only [InsuranceModule.getClockSlot, bind_ok_iff] using h
  obtain ⟨-, rfl⟩ := (require_ok_iff ..).mp h3
  obtain ⟨-, rfl⟩ := (rawLoadU64_ok_iff ..).mp h4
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
    ((if c then a else b) >>= k) = if c then a >>= k else b >>= k := by
  split
  · rfl
  · rfl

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

private theorem bind_pk {α : Type} {p1 p2 : Ptr} {err : UInt64} {k : Unit → SolanaM α} {s : SvmState}
    (h : readPubkey s p1 = readPubkey s p2) :
    (pubkeyEq p1 p2 >>= fun ok => SolanaM.require ok err >>= k) s = k () s := by
  rw [bind_same (fwd_pubkeyEq_true _ _ s h).run, bind_same (guard rfl)]

private theorem bind_wr {α : Type} {a : AccountView} {err : UInt64} {k : Unit → SolanaM α} {s : SvmState}
    (h : (s.readU8 (a + ABI.accIsWritableOffset) != 0) = true) :
    (AccountView.isWritable a >>= fun ok => SolanaM.require ok err >>= k) s = k () s := by
  rw [bind_same (fwd_isWritable a s).run, bind_same (guard h)]

private theorem sp_sub {s : SvmState} (n : UInt64) (m : Nat) (hm : n.toNat = m) (h : StackRoom s m) :
    (s.stackSp - n).toNat = s.stackSp.toNat - m := by
  have := h.1
  rw [u64_sub_toNat_noWrap (by omega), hm]

theorem checkInsPool_run {s : SvmState} {pool : AccountView} {progId : Ptr}
    (own : readPubkey s (AccountView.ownerPtr pool) = readPubkey s progId)
    (len : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset))
    (mag : s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL) :
    checkInsPool pool progId s = .ok () s := by
  unfold checkInsPool
  rw [bind_pk own, bind_same (fwd_dataLen pool s).run, bind_same (guard (by simpa using len)),
    bind_same (fwd_loadU32 _ _ s).run]
  exact guard (by simpa using mag)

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
    bind_same (fwd_pubkeyEq_true _ _ s ow).run]
  exact guard rfl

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
    {r : α} {Q : β → SvmState → Prop} (h : m s = .ok r s) (g : Run W k (f r) s Q) : Run W k (m >>= f) s Q := by
  obtain ⟨r', u, run', c', mem', stk', post'⟩ := g
  exact ⟨r', u, bind_step h run', c', mem', stk', post'⟩

/-- A memory span lying above the stack and outside the write footprint `W`. -/
def Clear (W : Ptr → Prop) (p : Ptr) (n : Nat) : Prop := inAccMem p n ∧ ∀ x, inSpanNat p n x → ¬ W x

theorem Clear.notStack {W : Ptr → Prop} {p : Ptr} {n : Nat} (c : Clear W p n) {x : Ptr} (hx : inSpanNat p n x)
    (hR : x.toNat < STACK_MEM_HI.toNat ∨ W x) : False :=
  hR.elim (fun lt => absurd (Nat.le_trans c.1.1 hx.1) (Nat.not_le.mpr lt)) (c.2 x hx)

theorem rd64 {s t : SvmState} {W : Ptr → Prop} {p : Ptr} (h : MemStackOr s t W) (c : Clear W p 8) :
    t.readU64 p = s.readU64 p :=
  readU64_eq_of_mem_eq_outside (Nat.le_of_lt c.1.2) h fun _ hx hR => c.notStack hx hR

theorem rd8 {s t : SvmState} {W : Ptr → Prop} {p : Ptr} (h : MemStackOr s t W) (c : Clear W p 1) :
    t.readU8 p = s.readU8 p :=
  readU8_eq_of_mem_eq_outside h fun hR => c.notStack ⟨Nat.le_refl _, Nat.lt_add_one _⟩ hR

theorem rdPk {s t : SvmState} {W : Ptr → Prop} {p : Ptr} (h : MemStackOr s t W) (c : Clear W p 32) :
    readPubkey t p = readPubkey s p :=
  readPubkey_eq_of_mem_eq_outside (Nat.le_of_lt c.1.2) h fun _ hx hR => c.notStack hx hR

theorem Run.eq {α : Type} {m : SolanaM α} {s : SvmState} {r : α} {P : α → SvmState → Prop} (h : m s = .ok r s)
    (p : P r s) : Run (fun _ => False) 0 m s P :=
  ⟨r, s, h, SameCfg.refl s, MemStackOr.refl s _, StackStep.refl s 0, p⟩

theorem Run.mono {α : Type} {W V : Ptr → Prop} {k l : Nat} {m : SolanaM α} {s : SvmState}
    {P Q : α → SvmState → Prop} (h : Run W k m s P) (hw : ∀ x, W x → V x) (hk : k ≤ l)
    (hp : ∀ r t, P r t → Q r t) : Run V l m s Q := by
  obtain ⟨r, t, run, c, mem, stk, post⟩ := h
  have hs := stk.1
  exact ⟨r, t, run, c, mem.weaken hw, ⟨by omega, stk.2⟩, hp r t post⟩

theorem Run.mulDiv {s : SvmState} {a b d : UInt64} (hd : d ≠ 0) (hq : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (room : StackRoom s 8) :
    Run (fun _ => False) 8 (Math.mulDiv64 a b d) s (fun q _ => q.toNat = floorMulDiv a.toNat b.toNat d.toNat) := by
  obtain ⟨q, t, cert, val, sp⟩ := fwd_mulDiv64 a b d s hd hq room
  refine ⟨q, t, cert.run, ?_, cert.mem, StackStep.of_mulDiv room sp, val⟩
  · rcases mulDiv64_state_eq a b d q s t cert.run with rfl | rfl
    · exact SameCfg.refl _
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem clr {p : Ptr} {n : Nat} (h : inAccMem p n) : Clear (fun _ => False) p n :=
  ⟨h, fun _ _ h => h⟩

private theorem insClock_of_lean {r : UInt64} {s t : SvmState} (h : LeanSVM.getClockSlot s = .ok r t) :
    InsuranceModule.getClockSlot s = .ok r t := by
  unfold LeanSVM.getClockSlot LeanSVM.getClock at h
  unfold InsuranceModule.getClockSlot
  simp only [bind_ok_iff, require_ok_iff, loadU64_ok_iff, rawLoadU64_ok_iff, u64_add_0] at h ⊢
  exact h

theorem Run.clock {s : SvmState} (room : StackRoom s 41) (al : s.stackSp.toNat % 8 = 0) :
    Run (fun _ => False) 40 InsuranceModule.getClockSlot s (fun r t => r = s.slot ∧ t.stackSp = s.stackSp - 40) := by
  obtain ⟨r, t, cert, rfl, sp⟩ := fwd_getClockSlot s room al
  have run := insClock_of_lean cert.run
  have hn := sp_sub 40 40 rfl (room.mono (by omega))
  exact ⟨_, t, run, getClockSlot_cfg run, cert.mem,
    by unfold StackStep
       rw [sp, hn]
       exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩, rfl, sp⟩

theorem exitCap_run {s : SvmState} {rData : Ptr} {delay burn : UInt64} (room : StackRoom s 49)
    (al : s.stackSp.toNat % 8 = 0)
    (pos : delay > 0 → 0 < s.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      burn ≤ s.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      s.readU64 (rData + InsRecOff.withdrawUnlockSlot) ≤ s.slot ∧
      inAccMem (rData + InsRecOff.exitCapPayout) 8 ∧
      floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat < 2 ^ 64) :
    Run (fun _ => False) 48 (exitCapLimit rData delay burn) s (fun cap _ =>
      (delay > 0 → cap.toNat = floorMulDiv burn.toNat (s.readU64 (rData + InsRecOff.exitCapPayout)).toNat
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧
      (¬ delay > 0 → cap = 0xFFFFFFFFFFFFFFFF)) := by
  unfold exitCapLimit
  split
  next hd =>
    obtain ⟨hp, hb, hu, hm, hq⟩ := pos hd
    refine Run.bind_eq (fwd_loadU64 _ _ s).run (Run.bind_eq (fwd_loadU64 _ _ s).run
      (Run.bind_eq (guard (decide_eq_true hp)) (Run.bind_eq (guard (decide_eq_true hb)) ?_)))
    refine ((Run.clock (room.mono (by omega)) al).bind (l := 8) fun cur t c mem stk hc => ?_).mono
      (fun _ h => h.elim id id) (by omega) fun _ _ h => h
    rcases hc with ⟨rfl, -⟩
    refine Run.bind_eq (guard (decide_eq_true hu)) (Run.bind_eq (fwd_loadU64 _ _ t).run ?_)
    rw [rd64 mem (clr hm)]
    exact (Run.mulDiv (UInt64.pos_iff_ne_zero.mp hp) hq (stk.room_after (need := 8) (room.mono (by omega)))).mono
      (fun _ h => h) (by omega) fun _ _ h => ⟨fun _ => h, fun h' => absurd hd h'⟩
  next hd =>
    exact (Run.eq (m := (pure 0xFFFFFFFFFFFFFFFF : SolanaM UInt64)) rfl ⟨fun h' => absurd h' hd, fun _ => rfl⟩).mono
      (fun _ h => h) (by omega) fun _ _ h => h

/-! ### `commitExitQueue` -/

/-- Exact state after `commitExitQueue`. -/
def commitState (s : SvmState) (rData : Ptr) (delay burn capLimit : UInt64) : SvmState :=
  if delay > 0 then
    if s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn == 0 then
      (((s.writeU64 (rData + InsRecOff.pendingWithdrawShares)
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn)).writeU64
        (rData + InsRecOff.withdrawRequestSlot) 0).writeU64 (rData + InsRecOff.withdrawUnlockSlot) 0).writeU64
        (rData + InsRecOff.exitCapPayout) 0
    else
      let t := s.writeU64 (rData + InsRecOff.pendingWithdrawShares)
        (s.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn)
      t.writeU64 (rData + InsRecOff.exitCapPayout) (t.readU64 (rData + InsRecOff.exitCapPayout) - capLimit)
  else s

theorem sub136 {r : Ptr} {off : UInt64} {x : Ptr} (h : inAccMem r 136) (ho : off.toNat + 8 ≤ 136)
    (hx : inSpan (r + off) 8 x) : inSpanNat r 136 x := by
  have hh := h.2
  have := u64_add_toNat_noWrap (a := r) (b := off) (by omega)
  unfold inSpan at hx
  unfold inSpanNat
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

theorem rdW {s : SvmState} {p q : Ptr} {v : UInt64} (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat) : (s.writeU64 q v).readU64 p = s.readU64 p := by
  svm_raw_read

theorem bind_store {α : Type} {p off v : UInt64} {k : Unit → SolanaM α} {s : SvmState} :
    (storeU64 p off v >>= k) s = k () (s.writeU64 (p + off) v) := rfl

theorem store_run {p off v : UInt64} {s : SvmState} :
    storeU64 p off v s = .ok () (s.writeU64 (p + off) v) := rfl

theorem commit_eq (s : SvmState) (rData : Ptr) (delay burn capLimit : UInt64) :
    commitExitQueue rData delay burn capLimit s = .ok () (commitState s rData delay burn capLimit) := by
  unfold commitExitQueue commitState
  split
  · rw [bind_same (fwd_loadU64 _ _ s).run, bind_store]
    split
    · rw [bind_store, bind_store, store_run]
    · rw [bind_same (fwd_loadU64 _ _ _).run, store_run]
  · rfl

private theorem wr136 {rData : Ptr} (h : inAccMem rData 136) (t : SvmState) (off v : UInt64)
    (ho : off.toNat + 8 ≤ 136) : MemStackOr t (t.writeU64 (rData + off) v) (inSpanNat rData 136) :=
  have := h.2
  have := u64_add_toNat_noWrap (a := rData) (b := off) (by omega)
  (WireAuto.CpiBufAuto.memStackOr_writeU64 v (by omega)).weaken fun _ hx => sub136 h ho hx

theorem commitState_frame {s : SvmState} {rData : Ptr} {delay burn capLimit : UInt64} (h : inAccMem rData 136) :
    SameCfg s (commitState s rData delay burn capLimit) ∧
      MemStackOr s (commitState s rData delay burn capLimit) (inSpanNat rData 136) := by
  unfold commitState
  split
  · split
    · exact ⟨(SameCfg.write ..).trans ((SameCfg.write ..).trans ((SameCfg.write ..).trans (SameCfg.write ..))),
        ((wr136 h _ _ _ (by decide)).trans_same (wr136 h _ _ _ (by decide))).trans_same
          ((wr136 h _ _ _ (by decide)).trans_same (wr136 h _ _ _ (by decide)))⟩
    · exact ⟨(SameCfg.write ..).trans (SameCfg.write ..),
        (wr136 h _ _ _ (by decide)).trans_same (wr136 h _ _ _ (by decide))⟩
  · exact ⟨SameCfg.refl _, MemStackOr.refl _ _⟩

theorem commitState_sp (s : SvmState) (rData : Ptr) (delay burn capLimit : UInt64) :
    (commitState s rData delay burn capLimit).stackSp = s.stackSp := by
  unfold commitState
  split
  · split
    all_goals rfl
  · rfl

theorem commitExitQueue_run {s : SvmState} {rData : Ptr} {delay burn capLimit : UInt64} (h : inAccMem rData 136) :
    Run (inSpanNat rData 136) 0 (commitExitQueue rData delay burn capLimit) s
      (fun _ t => t = commitState s rData delay burn capLimit) := by
  obtain ⟨c, m⟩ := commitState_frame (s := s) (delay := delay) (burn := burn) (capLimit := capLimit) h
  exact ⟨(), _, commit_eq .., c, m,
    by unfold StackStep
       rw [commitState_sp]
       exact ⟨Nat.sub_le _ _, Nat.le_refl _⟩, rfl⟩

/-! ### Core withdraw CPI stage -/

theorem bind_run {α β : Type} {f : SolanaM α} {k : α → SolanaM β} {s t : SvmState} {a : α}
    (h : f s = .ok a t) : (f >>= k) s = k a t := by
  simp [bind, SolanaM.bind, h]

theorem Clear.sub {W : Ptr → Prop} {p : Ptr} {n : Nat} (c : Clear W p n) (off : UInt64) (m : Nat)
    (h : off.toNat + m ≤ n) : Clear W (p + off) m := by
  have hh := c.1.2
  have hn : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have h1 := c.1.1
  have h2 := c.1.2
  refine ⟨⟨by omega, by omega⟩, fun x hx => c.2 x ?_⟩
  unfold inSpanNat at hx ⊢
  omega

/-- Account-memory and configuration premises of the PDA-signed Core withdraw CPI that do not depend on the
    stack pointer, the stack-dependent ones (`room`, `bufNz`, `callee`) are taken at the marshalling state. -/
structure CpiStatic (s : SvmState) (dex mkt pool destTok mint vault tokProg : AccountView) (mk cd dl : Ptr)
    (bump : UInt8) (tag : UInt64) : Prop where
  mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88
  callerSlots : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], CallerAccount s a
  nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup
  wDex : SplTokenSpecs.accCallerWritable s dex = true
  wMkt : SplTokenSpecs.accCallerWritable s mkt = true
  wDest : SplTokenSpecs.accCallerWritable s destTok = true
  wVault : SplTokenSpecs.accCallerWritable s vault = true
  hMk : inAccMem mk 32
  hCd : inAccMem cd 8
  hDl : inAccMem dl 8
  callerLen : s.callerProgramId.length = 32
  pda : pdaDerive (insSeedBytes tag (readPubkey s mk) (s.readU64 cd) (s.readU64 dl) bump) s.callerProgramId =
    pubkeyToBytes (accKey s pool)
  offCurve : ConcreteIsOffCurvePda (accKey s pool)
  noBase : s.cpiBaselineMem = none

/-- Transport of `CpiStatic` along a configuration-preserving step that avoids the premises' memory. -/
theorem CpiStatic.mono {s t : SvmState} {W : Ptr → Prop} {dex mkt pool destTok mint vault tokProg : AccountView}
    {mk cd dl : Ptr} {bump : UInt8} {tag : UInt64} (c : CpiStatic s dex mkt pool destTok mint vault tokProg mk cd dl
      bump tag) (cfg : SameCfg s t) (m : MemStackOr s t W)
    (hv : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], Clear W a 88)
    (hmk : Clear W mk 32) (hcd : Clear W cd 8) (hdl : Clear W dl 8) :
    CpiStatic t dex mkt pool destTok mint vault tokProg mk cd dl bump tag := by
  have key : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], accKey t a = accKey s a := fun a ha =>
    rdPk m ((hv a ha).sub ABI.accKeyOffset 32 (by decide))
  have wr : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      SplTokenSpecs.accCallerWritable t a = SplTokenSpecs.accCallerWritable s a := fun a ha => by
    unfold SplTokenSpecs.accCallerWritable
    rw [cfg.priv]
    have := rd8 m ((hv a ha).sub ABI.accIsWritableOffset 1 (by decide))
    change t.mem _ = s.mem _ at this
    rw [this]
  refine ⟨c.mems, fun a ha => ?_, List.map_congr_left key ▸ c.nodup, wr dex (by simp) ▸ c.wDex,
    wr mkt (by simp) ▸ c.wMkt, wr destTok (by simp) ▸ c.wDest, wr vault (by simp) ▸ c.wVault, c.hMk, c.hCd, c.hDl,
    cfg.caller ▸ c.callerLen, ?_, key pool (by simp) ▸ c.offCurve, cfg.base.trans c.noBase⟩
  · have := c.callerSlots a ha
    unfold CallerAccount at this ⊢
    rwa [cfg.priv]
  · rw [cfg.caller, key _ (by simp), rdPk m hmk, rd64 m hcd, rd64 m hdl]
    exact c.pda

/-- The callee-side contract of the marshalled withdraw CPI at caller state `s`. -/
def CalleeOk (s : SvmState) (percProg dex mkt pool destTok mint vault tokProg : AccountView) (op : UInt8)
    (amount : UInt64) : Prop :=
  ∀ u, u.txDataAllocated = s.txDataAllocated →
    CpiInvokeSpec s u (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call
      percProg ⟨s.stackSp - 736 + 544, 9⟩ (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).entries
      (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).views →
    memReadBytes u.mem ((withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call.inv u).dataPtr 9 =
      [op] ++ u64ToLeBytes amount →
    let inv := (withdrawLayout s.stackSp dex mkt pool destTok mint vault tokProg).call.inv u
    cpiPrivilegesValid u.mem inv = true →
      ∃ prop, cpiDataLensValid u.mem prop inv inv.infos = true ∧ s.cpiHandler u.mem inv = (0, prop) ∧
        (cpiModeOf u inv == .committed → cpiCommittedWritebackOk u.mem prop inv = true) ∧
        s.txDataAllocated ≤ s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos ∧
        s.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos ≤ MAX_TX_DATA_ALLOC

/-- The caller state right before the CPI: a 56-byte account table on the stack. -/
def payPre (s : SvmState) (dex mkt pool destTok mint vault tokProg : Ptr) : SvmState :=
  (((((((({ s with stackSp := s.stackSp - 56 }.writeU64 (s.stackSp - 56 + 0) dex).writeU64
    (s.stackSp - 56 + 8) mkt).writeU64 (s.stackSp - 56 + 16) pool).writeU64
    (s.stackSp - 56 + 24) destTok).writeU64 (s.stackSp - 56 + 32) mint).writeU64
    (s.stackSp - 56 + 40) vault).writeU64 (s.stackSp - 56 + 48) tokProg))

theorem log_run (a b c d e : UInt64) (s : SvmState) :
    ∃ t, log64 a b c d e s = .ok () t ∧ t.mem = s.mem ∧ t.stackSp = s.stackSp := ⟨_, rfl, rfl, rfl⟩

theorem wdPay_zero {kind : UInt8} {pool dex mkt destTok mint vault tokProg percProg : AccountView} {pData : Ptr}
    {s : SvmState} {burn newTot ins : UInt64} :
    ∃ t, wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn 0 newTot ins s = .ok () t ∧
      t.mem = s.mem ∧ t.stackSp = s.stackSp := by
  unfold wdPay
  obtain ⟨t, h, hm, hs⟩ := log_run EVT_INS_WITHDRAW burn 0 newTot ins s
  refine ⟨t, ?_, hm, hs⟩
  split
  next hp => exact absurd hp (by decide)
  next => exact h

theorem readOtherWord {st : SvmState} {b k j v : UInt64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64)
    (hk : k.toNat + 8 ≤ n) (hj : j.toNat + 8 ≤ n) (hd : k.toNat + 8 ≤ j.toNat ∨ j.toNat + 8 ≤ k.toNat) :
    (st.writeU64 (b + k) v).readU64 (b + j) = st.readU64 (b + j) := by
  have ek : (b + k).toNat = b.toNat + k.toNat := u64_add_toNat_noWrap (by omega)
  have ej : (b + j).toNat = b.toNat + j.toNat := u64_add_toNat_noWrap (by omega)
  refine readU64_writeU64_disjoint_span st _ _ v (by omega) (by omega) ?_
  unfold spansDisjoint
  rw [ek, ej, show (8 : UInt64).toNat = 8 from rfl]
  omega

theorem payPre_table (s : SvmState) (dex mkt pool destTok mint vault tokProg : Ptr)
    (hb : (s.stackSp - 56).toNat + 56 ≤ 2 ^ 64) :
    (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 0) = dex ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 8) = mkt ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 16) = pool ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 24) = destTok ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 32) = mint ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 40) = vault ∧
      (payPre s dex mkt pool destTok mint vault tokProg).readU64 (s.stackSp - 56 + 48) = tokProg := by
  unfold payPre
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals svm_raw_read

theorem payPre_frame (s : SvmState) (dex mkt pool destTok mint vault tokProg : Ptr) (room : StackRoom s 56) :
    SameCfg s (payPre s dex mkt pool destTok mint vault tokProg) ∧
      MemStackOr s (payPre s dex mkt pool destTok mint vault tokProg) (fun _ => False) := by
  have hn := sp_sub 56 56 rfl room
  have w : ∀ (off : UInt64) (t : SvmState) (v : UInt64), off.toNat + 8 ≤ 56 →
      MemStackOr t (t.writeU64 (s.stackSp - 56 + off) v) (fun _ => False) := fun off t v ho => by
    have := room.1
    have := room.2
    have := STACK_MEM_HI.toNat_lt
    have := u64_add_toNat_noWrap (a := s.stackSp - 56) (b := off) (by omega)
    exact WireAuto.CpiBufAuto.stackOnly_writeU64 v (by omega)
  have b : SameCfg s { s with stackSp := s.stackSp - 56 } := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold payPre
  refine ⟨(SameCfg.write ..).trans ((SameCfg.write ..).trans ((SameCfg.write ..).trans ((SameCfg.write ..).trans
    ((SameCfg.write ..).trans ((SameCfg.write ..).trans ((SameCfg.write ..).trans b)))))), ?_⟩
  refine MemStackOr.trans_same (s2 := { s with stackSp := s.stackSp - 56 }) (fun x _ => rfl) ?_
  exact (w 0 _ _ (by decide)).trans_same ((w 8 _ _ (by decide)).trans_same ((w 16 _ _ (by decide)).trans_same
    ((w 24 _ _ (by decide)).trans_same ((w 32 _ _ (by decide)).trans_same ((w 40 _ _ (by decide)).trans_same
    (w 48 _ _ (by decide)))))))

/-- Guarded PDA-signed Core withdraw (`payout > 0`): the exact CPI is forwarded, then the event is logged. -/
theorem wdPay_pos {kind : UInt8} {pool dex mkt destTok mint vault tokProg percProg : AccountView} {pData : Ptr}
    {s : SvmState} {burn payout newTot ins : UInt64} (pos : payout > 0)
    (wDx : (s.readU8 (dex + ABI.accIsWritableOffset) != 0) = true)
    (wMk : (s.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true)
    (wDt : (s.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true)
    (wVl : (s.readU8 (vault + ABI.accIsWritableOffset) != 0) = true)
    (tok : readPubkey s (AccountView.keyPtr tokProg) =
      ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩)
    (room : StackRoom s (56 + 736 + 1)) (hBump : inAccMem (pData + InsPoolOff.bump) 1)
    (st : CpiStatic s dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
      (pData + InsPoolOff.cooldownSlots) (pData + InsPoolOff.withdrawDelaySlots)
      (s.readU8 (pData + InsPoolOff.bump)) (poolTag kind))
    (callee : CalleeOk (payPre s dex mkt pool destTok mint vault tokProg) percProg dex mkt pool destTok mint vault
      tokProg (poolWithdrawOp kind) payout) :
    ∃ u t sP, wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn payout newTot ins s =
        .ok () sP ∧ sP.mem = t.mem ∧
      CpiForwardSpec (payPre s dex mkt pool destTok mint vault tokProg) u t
        (withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
          tokProg).call percProg ⟨(payPre s dex mkt pool destTok mint vault tokProg).stackSp - 736 + 544, 9⟩
        (withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
          tokProg).entries
        (withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
          tokProg).views 736 ∧
      memReadBytes u.mem ((withdrawLayout (payPre s dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool
        destTok mint vault tokProg).call.inv u).dataPtr 9 = [poolWithdrawOp kind] ++ u64ToLeBytes payout ∧
      u.linkedCalleeProgs = s.linkedCalleeProgs := by
  have r56 : StackRoom s 56 := room.mono (by omega)
  obtain ⟨cfg, mem⟩ := payPre_frame s dex mkt pool destTok mint vault tokProg r56
  have hn := sp_sub 56 56 rfl r56
  have st' := st.mono cfg mem (fun a ha => clr (st.mems a ha)) (clr st.hMk) (clr st.hCd) (clr st.hDl)
  have bmp : (payPre s dex mkt pool destTok mint vault tokProg).readU8 (pData + InsPoolOff.bump) =
      s.readU8 (pData + InsPoolOff.bump) := rd8 mem (clr hBump)
  have sp : (payPre s dex mkt pool destTok mint vault tokProg).stackSp = s.stackSp - 56 := rfl
  have := room.1
  have := room.2
  have := STACK_MEM_HI.toNat_lt
  have room' : StackRoom (payPre s dex mkt pool destTok mint vault tokProg) 736 := by
    rw [StackRoom, sp, hn]
    exact ⟨by omega, by omega⟩
  have nz : (736 : UInt64) < (payPre s dex mkt pool destTok mint vault tokProg).stackSp := by
    rw [sp, UInt64.lt_iff_toNat_lt, hn]
    change 736 < _
    omega
  obtain ⟨u, t, run, spec, bytes, lk⟩ := cpiWithdrawInsurance_exists (percProg := percProg)
    (accs7 := s.stackSp - 56) (amount := payout) (bump := s.readU8 (pData + InsPoolOff.bump))
    (op := poolWithdrawOp kind) (tag := poolTag kind)
    (by have := payPre_table s dex mkt pool destTok mint vault tokProg (by omega)
        simpa only [sp] using this)
    room' nz st'.mems st'.callerSlots st'.nodup st'.wDex st'.wMkt st'.wDest st'.wVault st'.hMk st'.hCd st'.hDl
    st'.callerLen st'.pda st'.offCurve st'.noBase callee
  obtain ⟨sL, hL, hm, -⟩ := log_run EVT_INS_WITHDRAW burn payout newTot ins t
  refine ⟨u, t, sL, ?_, hm, spec, bytes, lk.trans cfg.linked⟩
  have h56 : ((56 : UInt64) + 7) &&& 0xFFFFFFFFFFFFFFF8 = 56 := by decide
  have alloc := (fwd_stackAlloc 56 s (h56 ▸ r56)).run
  rw [h56] at alloc
  unfold payPre at bmp run
  unfold wdPay
  split
  next =>
    rw [bind_wr wDx, bind_wr wMk, bind_wr wDt, bind_wr wVl,
      bind_same ((LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff
        tokProg PErr.invalidTokenProg s s).mpr ⟨rfl, Or.inl tok⟩), bind_run alloc]
    simp only [bind_store]
    rw [bind_same (fwd_loadU8 _ _ _).run, bmp, bind_run run]
    exact hL
  next hp => exact absurd pos hp

/-! ### Effects stage -/

theorem addn {r : Ptr} (h : inAccMem r 136) (off : UInt64) (ho : off.toNat ≤ 136) :
    (r + off).toNat = r.toNat + off.toNat := by
  have hh := h.2
  exact u64_add_toNat_noWrap (by omega)

theorem commitState_other {s : SvmState} {rData : Ptr} {delay burn capLimit : UInt64} {p : Ptr}
    (h : inAccMem rData 136) (hp : p.toNat + 8 ≤ 2 ^ 64)
    (hd : p.toNat + 8 ≤ rData.toNat + 88 ∨ rData.toNat + 128 ≤ p.toNat) :
    (commitState s rData delay burn capLimit).readU64 p = s.readU64 p := by
  have hr := h.2
  unfold commitState
  split
  · split
    all_goals
      simp only [InsRecOff.pendingWithdrawShares, InsRecOff.withdrawUnlockSlot, InsRecOff.withdrawRequestSlot,
        InsRecOff.exitCapPayout] at *
      svm_raw_read
  · rfl

/-- The explicit state after the three field stores. -/
def effPre (tM : SvmState) (rData pData : Ptr) (burn curSh totSh : UInt64) : SvmState :=
  let t1 := tM.writeU64 (rData + InsRecOff.shares) (curSh - burn)
  let newMin := if curSh - burn == 0 then 0 else if t1.readU64 (rData + InsRecOff.minShares) ≤ curSh - burn then
    t1.readU64 (rData + InsRecOff.minShares) else curSh - burn
  (t1.writeU64 (rData + InsRecOff.minShares) newMin).writeU64 (pData + InsPoolOff.totalShares) (totSh - burn)

/-- The explicit state after the three field stores and the exit-queue commit. -/
def effState (tM : SvmState) (rData pData : Ptr) (burn curSh totSh delay capLimit : UInt64) : SvmState :=
  commitState (effPre tM rData pData burn curSh totSh) rData delay burn capLimit

/-- Write footprint of the effects: the receipt data and the pool's `totalShares`. -/
def Wfoot (rData pData : Ptr) (x : Ptr) : Prop := inSpanNat rData 136 x ∨ inSpan (pData + InsPoolOff.totalShares) 8 x

/-- Configuration kept, memory changed only on the stack and in `W`, bounded stack drop. -/
def WdKept (W : Ptr → Prop) (k : Nat) (s t : SvmState) : Prop := SameCfg s t ∧ MemStackOr s t W ∧ StackStep s t k

theorem effState_frame {tM : SvmState} {rData pData : Ptr} {burn curSh totSh delay capLimit : UInt64}
    (hr : inAccMem rData 136) (hp : inAccMem (pData + InsPoolOff.totalShares) 8) :
    SameCfg tM (effState tM rData pData burn curSh totSh delay capLimit) ∧
      MemStackOr tM (effState tM rData pData burn curSh totSh delay capLimit) (Wfoot rData pData) ∧
      (effState tM rData pData burn curSh totSh delay capLimit).stackSp = tM.stackSp := by
  obtain ⟨c, m⟩ := commitState_frame (s := effPre tM rData pData burn curSh totSh)
    (delay := delay) (burn := burn) (capLimit := capLimit) hr
  have w : ∀ (t : SvmState) (off v : UInt64), off.toNat + 8 ≤ 136 →
      MemStackOr t (t.writeU64 (rData + off) v) (Wfoot rData pData) := fun t off v ho =>
    (wr136 hr t off v ho).weaken fun _ hx => Or.inl hx
  have wp : ∀ (t : SvmState) (v : UInt64), MemStackOr t (t.writeU64 (pData + InsPoolOff.totalShares) v)
      (Wfoot rData pData) := fun t v =>
    (WireAuto.CpiBufAuto.memStackOr_writeU64 v (Nat.le_of_lt hp.2)).weaken fun _ hx => Or.inr hx
  have pre : SameCfg tM (effPre tM rData pData burn curSh totSh) ∧
      MemStackOr tM (effPre tM rData pData burn curSh totSh) (Wfoot rData pData) := by
    unfold effPre
    exact ⟨(SameCfg.write ..).trans ((SameCfg.write ..).trans (SameCfg.write ..)),
      ((w _ _ _ (by decide)).trans_same (w _ _ _ (by decide))).trans_same (wp _ _)⟩
  exact ⟨c.trans pre.1, pre.2.trans_same (m.weaken fun _ hx => Or.inl hx), commitState_sp _ _ _ _ _⟩

theorem mulDiv_bound {burn ins totSh : UInt64} (hle : burn ≤ totSh) :
    floorMulDiv burn.toNat ins.toNat totSh.toNat < 2 ^ 64 := by
  have h1 : burn.toNat ≤ totSh.toNat := UInt64.le_iff_toNat_le.mp hle
  have h2 : burn.toNat * ins.toNat / totSh.toNat ≤ ins.toNat :=
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ h1)
  have := ins.toNat_lt
  exact Nat.lt_of_le_of_lt h2 this

/-- Market read, payout, the three field stores and the exit-queue commit: the stage equals the pay stage at the
    explicit effect state. -/
theorem wdPost_run {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn curSh totSh delay capLimit ins minPayout : UInt64} {t : SvmState}
    (hIns : wdIns kind percProg mkt pData t = .ok ins t) (room : StackRoom t 8) (hr : inAccMem rData 136)
    (hp : inAccMem (pData + InsPoolOff.totalShares) 8) (hTot : totSh ≠ 0) (hle : burn ≤ totSh) :
    ∃ q tM, Math.mulDiv64 burn ins totSh t = .ok q tM ∧
      q.toNat = floorMulDiv burn.toNat ins.toNat totSh.toNat ∧
      wdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh delay
        capLimit minPayout t = (if minPayout ≤ (if q ≤ capLimit then q else capLimit) then
          wdPay kind pool dex mkt destTok mint vault tokProg percProg pData burn
          (if q ≤ capLimit then q else capLimit) (totSh - burn) ins
          (effState tM rData pData burn curSh totSh delay capLimit)
          else .err IErr.minPayoutNotMet tM) ∧
      WdKept (Wfoot rData pData) 8 t (effState tM rData pData burn curSh totSh delay capLimit) ∧
      MemStackOr t tM (fun _ => False) := by
  obtain ⟨q, tM, run, cfg, mem, stk, val⟩ := Run.mulDiv (s := t) (a := burn) (b := ins) (d := totSh) hTot
    (mulDiv_bound hle) room
  obtain ⟨c2, m2, sp2⟩ := effState_frame (tM := tM) (rData := rData) (pData := pData) (burn := burn)
    (curSh := curSh) (totSh := totSh) (delay := delay) (capLimit := capLimit) hr hp
  refine ⟨q, tM, run, val, ?_, ⟨c2.trans cfg, (mem.weaken fun _ h => h.elim).trans_same m2,
    PeelFrameAuto.StackStep.trans_sp_eq stk sp2⟩, mem⟩
  unfold wdPost
  rw [bind_same hIns, bind_run run]
  by_cases hmin : minPayout ≤ (if q ≤ capLimit then q else capLimit)
  · rw [ite_eq_left hmin, bind_same (guard (decide_eq_true hmin)), bind_store,
      bind_same (fwd_loadU64 _ _ _).run, bind_store, bind_store, bind_run (commit_eq _ _ _ _ _)]
    rfl
  · rw [ite_eq_right hmin]
    simp only [bind, SolanaM.bind, SolanaM.require, SolanaM.fail, decide_eq_false hmin,
      Bool.false_eq_true, ↓reduceIte]

theorem commitState_pc {T : SvmState} {r : Ptr} {d b c : UInt64} (h : inAccMem r 136) :
    (commitState T r d b c).readU64 (r + InsRecOff.pendingWithdrawShares) =
      (if d > 0 then T.readU64 (r + InsRecOff.pendingWithdrawShares) - b
        else T.readU64 (r + InsRecOff.pendingWithdrawShares)) ∧
    (commitState T r d b c).readU64 (r + InsRecOff.exitCapPayout) =
      (if d > 0 then (if T.readU64 (r + InsRecOff.pendingWithdrawShares) - b == 0 then 0
        else T.readU64 (r + InsRecOff.exitCapPayout) - c) else T.readU64 (r + InsRecOff.exitCapPayout)) := by
  have hr := h.2
  unfold commitState
  split
  · split
    · simp only [InsRecOff.pendingWithdrawShares, InsRecOff.withdrawUnlockSlot, InsRecOff.withdrawRequestSlot,
        InsRecOff.exitCapPayout] at *
      refine ⟨?_, ?_⟩
      all_goals svm_raw_read
    · simp only [InsRecOff.pendingWithdrawShares, InsRecOff.exitCapPayout] at *
      refine ⟨?_, ?_⟩
      · svm_raw_read
      · rw [SvmState.readU64_writeU64_same]
        exact congrArg (· - c) (by svm_raw_read)
  · exact ⟨rfl, rfl⟩

theorem eff_pc {tM : SvmState} {rData pData : Ptr} {burn curSh totSh delay capLimit : UInt64}
    (hr : inAccMem rData 136) (hp : inAccMem (pData + InsPoolOff.totalShares) 8)
    (hd : (pData + InsPoolOff.totalShares).toNat + 8 ≤ rData.toNat ∨
      rData.toNat + 136 ≤ (pData + InsPoolOff.totalShares).toNat) :
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (rData + InsRecOff.pendingWithdrawShares) =
      (if delay > 0 then tM.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn
        else tM.readU64 (rData + InsRecOff.pendingWithdrawShares)) ∧
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (rData + InsRecOff.exitCapPayout) =
      (if delay > 0 then (if tM.readU64 (rData + InsRecOff.pendingWithdrawShares) - burn == 0 then 0
        else tM.readU64 (rData + InsRecOff.exitCapPayout) - capLimit)
        else tM.readU64 (rData + InsRecOff.exitCapPayout)) := by
  have hr2 := hr.2
  have hp2 := hp.2
  have pRd : ∀ off : UInt64, off.toNat = 88 ∨ off.toNat = 120 →
      (effPre tM rData pData burn curSh totSh).readU64 (rData + off) = tM.readU64 (rData + off) := by
    intro off ho
    unfold effPre
    simp only [InsRecOff.shares, InsRecOff.minShares] at *
    svm_raw_read
  unfold effState
  rw [(commitState_pc hr).1, (commitState_pc hr).2, pRd _ (Or.inl rfl), pRd _ (Or.inr rfl)]
  exact ⟨rfl, rfl⟩

/-- Delay read and exit cap, then the post stage at the resulting stack-only state. -/
theorem wdCap_run {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn curSh totSh minPayout : UInt64} {t : SvmState} {m : Nat} (room : StackRoom t (49 + m))
    (al : t.stackSp.toNat % 8 = 0)
    (pos : t.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 →
      0 < t.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      burn ≤ t.readU64 (rData + InsRecOff.pendingWithdrawShares) ∧
      t.readU64 (rData + InsRecOff.withdrawUnlockSlot) ≤ t.slot ∧ inAccMem (rData + InsRecOff.exitCapPayout) 8 ∧
      floorMulDiv burn.toNat (t.readU64 (rData + InsRecOff.exitCapPayout)).toNat
        (t.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat < 2 ^ 64) :
    ∃ capLimit tC,
      wdCap kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh minPayout t =
        wdPost kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh
          (t.readU64 (pData + InsPoolOff.withdrawDelaySlots)) capLimit minPayout tC ∧
      WdKept (fun _ => False) 48 t tC ∧ StackRoom tC (1 + m) ∧
      (t.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 →
        capLimit.toNat = floorMulDiv burn.toNat (t.readU64 (rData + InsRecOff.exitCapPayout)).toNat
          (t.readU64 (rData + InsRecOff.pendingWithdrawShares)).toNat) ∧
      (¬ t.readU64 (pData + InsPoolOff.withdrawDelaySlots) > 0 → capLimit = 0xFFFFFFFFFFFFFFFF) := by
  obtain ⟨cap, tC, run, cfg, mem, stk, post⟩ := exitCap_run (s := t) (rData := rData)
    (delay := t.readU64 (pData + InsPoolOff.withdrawDelaySlots)) (burn := burn) (room.mono (by omega)) al pos
  refine ⟨cap, tC, ?_, ⟨cfg, mem, stk⟩, stk.room_after (need := 1 + m) (room.mono (by omega)), post⟩
  unfold wdCap
  rw [bind_same (fwd_loadU64 _ _ _).run, bind_run run]

/-- The cooldown gate: an optional clock read, then the stack-only state handed to the exit-cap stage. -/
theorem wdGate_run {kind : UInt8} {pool receipt dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {burn curSh totSh minPayout : UInt64} {s : SvmState} {m : Nat} (room : StackRoom s (89 + m))
    (al : s.stackSp.toNat % 8 = 0)
    (cool : s.readU64 (pData + InsPoolOff.cooldownSlots) > 0 → inAccMem (rData + InsRecOff.lastDepositSlot) 8 ∧
      (s.readU64 (rData + InsRecOff.lastDepositSlot)).toNat + (s.readU64 (pData + InsPoolOff.cooldownSlots)).toNat
        < 2 ^ 64 ∧ s.readU64 (rData + InsRecOff.lastDepositSlot) + s.readU64 (pData + InsPoolOff.cooldownSlots) ≤
          s.slot) :
    ∃ t, wdGate kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh minPayout s =
        wdCap kind pool receipt dex mkt destTok mint vault tokProg percProg pData rData burn curSh totSh minPayout t ∧
      WdKept (fun _ => False) 40 s t ∧ t.stackSp.toNat % 8 = 0 ∧ StackRoom t (49 + m) := by
  unfold wdGate
  rw [bind_same (fwd_loadU64 _ _ s).run]
  split
  next hc =>
    obtain ⟨hm, hov, hle⟩ := cool hc
    obtain ⟨cur, t, run, cfg, mem, stk, hcur, hsp⟩ := Run.clock (s := s) (room.mono (by omega)) al
    have hn := sp_sub 40 40 rfl (room.mono (by omega))
    refine ⟨t, ?_, ⟨cfg, mem, stk⟩, ?_, stk.room_after (need := 49 + m) (room.mono (by omega))⟩
    · rw [bind_run run, bind_same (fwd_loadU64 _ _ t).run, rd64 mem (clr hm),
        bind_same (fwd_checkedAdd64 _ _ t hov).run, bind_same (guard (hcur ▸ decide_eq_true hle))]
    · rw [hsp, hn]
      omega
  next hc =>
    exact ⟨s, rfl, ⟨SameCfg.refl _, MemStackOr.refl _ _, StackStep.refl _ _⟩, al, room.mono (by omega)⟩

/-- The 10-account guards and field conditions of `handleWithdrawK`, read at the entry state. -/
structure WdGuards (s : SvmState) (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) : Prop where
  nd : ∀ a ∈ [pool, receipt, owner, dex, mkt, destTok, mint, vault, tokProg, percProg], requireNonDup a s = .ok () s
  poolW : (s.readU8 (pool + ABI.accIsWritableOffset) != 0) = true
  recW : (s.readU8 (receipt + ABI.accIsWritableOffset) != 0) = true
  ownerS : (s.readU8 (owner + ABI.accIsSignerOffset) != 0) = true
  poolOwn : readPubkey s (AccountView.ownerPtr pool) = readPubkey s progId
  poolLen : InsPoolOff.size ≤ s.readU64 (pool + ABI.accDataLenOffset)
  poolMag : s.readU32 (AccountView.dataPtr pool + InsPoolOff.magic) = MAGIC_INS_POOL
  percKey : readPubkey s (AccountView.keyPtr percProg) =
    readPubkey s (AccountView.dataPtr pool + InsPoolOff.percolatorProg)
  dexKey : readPubkey s (AccountView.keyPtr dex) = readPubkey s (AccountView.dataPtr pool + InsPoolOff.dex)
  mktKey : readPubkey s (AccountView.keyPtr mkt) = readPubkey s (AccountView.dataPtr pool + InsPoolOff.market)
  mintKey : readPubkey s (AccountView.keyPtr mint) = readPubkey s (AccountView.dataPtr pool + InsPoolOff.quoteMint)
  recOwn : readPubkey s (AccountView.ownerPtr receipt) = readPubkey s progId
  recLen : s.readU64 (receipt + ABI.accDataLenOffset) = InsRecOff.size
  recMag : s.readU32 (AccountView.dataPtr receipt + InsRecOff.magic) = MAGIC_INS_RECPT
  recPool : readPubkey s (AccountView.dataPtr receipt + InsRecOff.pool) = readPubkey s (AccountView.keyPtr pool)
  recOwner : readPubkey s (AccountView.dataPtr receipt + InsRecOff.owner) = readPubkey s (AccountView.keyPtr owner)
  burnPos : 0 < s.readU64 (ix.ptr + 1)
  curLeTot : s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) ≤
    s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)
  burnLeCur : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares)
  totPos : 0 < s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares)

theorem wdGuard_run {kind : UInt8} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {s : SvmState}
    (g : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix) :
    wdGuard kind pool receipt owner dex mkt destTok mint vault tokProg percProg ix progId s =
      wdGate kind pool receipt dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
        (AccountView.dataPtr receipt) (s.readU64 (ix.ptr + 1))
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares))
        (s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares))
        (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) s := by
  unfold wdGuard
  iterate 10 rw [bind_same (g.nd _ (by simp))]
  rw [bind_wr g.poolW, bind_wr g.recW, bind_same (fwd_isSigner owner s).run, bind_same (guard g.ownerS),
    bind_same (checkInsPool_run g.poolOwn g.poolLen g.poolMag), bind_pk g.percKey, bind_pk g.dexKey,
    bind_pk g.mktKey, bind_pk g.mintKey,
    bind_same (checkInsReceipt_run g.recOwn g.recLen g.recMag g.recPool g.recOwner),
    bind_same (fwd_loadU64 _ _ s).run]
  have dec : (if ix.len == 17 then loadU64 ix.ptr 9 else pure 0) s =
      .ok (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0) s := by
    by_cases h : ix.len = 17
    · simp only [beq_iff_eq, h, ↓reduceIte]
      exact (fwd_loadU64 _ _ s).run
    · simp only [beq_iff_eq, h, ↓reduceIte]
      rfl
  rw [← ite_bind', bind_same dec]
  dsimp only
  rw [bind_same (guard (decide_eq_true g.burnPos)), bind_same (fwd_loadU64 _ _ s).run,
    bind_same (fwd_loadU64 _ _ s).run, bind_same (guard (decide_eq_true g.curLeTot)),
    bind_same (guard (decide_eq_true g.burnLeCur)), bind_same (guard (decide_eq_true g.totPos))]

/-- The ten-account parse and cursor chain at the entry state. -/
structure Parsed10 (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView)
    (progId : Ptr) (ix : LeanSVM.ByteSlice) : Prop where
  parse : Input.parseIxOnly input s = .ok (n, pool, ix, progId) s
  ok : (decide (n ≥ 10) && decide (ix.len ≥ 9)) = true
  c1 : AccountView.nextCursor pool s = .ok receipt s
  c2 : AccountView.nextCursor receipt s = .ok owner s
  c3 : AccountView.nextCursor owner s = .ok dex s
  c4 : AccountView.nextCursor dex s = .ok mkt s
  c5 : AccountView.nextCursor mkt s = .ok destTok s
  c6 : AccountView.nextCursor destTok s = .ok mint s
  c7 : AccountView.nextCursor mint s = .ok vault s
  c8 : AccountView.nextCursor vault s = .ok tokProg s
  c9 : AccountView.nextCursor tokProg s = .ok percProg s

/-- Everything the pay stage reads at the effect state (flags, token program, stack room, CPI contract). -/
structure PayPre (t : SvmState) (kind : UInt8) (pool dex mkt destTok mint vault tokProg percProg : AccountView)
    (pData rData : Ptr) (payNat : Nat) : Prop where
  wDx : (t.readU8 (dex + ABI.accIsWritableOffset) != 0) = true
  wMk : (t.readU8 (mkt + ABI.accIsWritableOffset) != 0) = true
  wDt : (t.readU8 (destTok + ABI.accIsWritableOffset) != 0) = true
  wVl : (t.readU8 (vault + ABI.accIsWritableOffset) != 0) = true
  tok : readPubkey t (AccountView.keyPtr tokProg) =
    ⟨CPI.TOKEN_PROG_W0, CPI.TOKEN_PROG_W1, CPI.TOKEN_PROG_W2, CPI.TOKEN_PROG_W3⟩
  room : StackRoom t (56 + 736 + 1)
  bump : inAccMem (pData + InsPoolOff.bump) 1
  static : CpiStatic t dex mkt pool destTok mint vault tokProg (AccountView.keyPtr mkt)
    (pData + InsPoolOff.cooldownSlots) (pData + InsPoolOff.withdrawDelaySlots) (t.readU8 (pData + InsPoolOff.bump))
    (poolTag kind)
  recOut : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
    SplTokenSpecs.accCallerWritable (payPre t dex mkt pool destTok mint vault tokProg) a = false ∨
    (a.dataPtr.toNat + ((payPre t dex mkt pool destTok mint vault tokProg).readU64 (a + ABI.accDataLenOffset)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (rData.toNat + 136 ≤ a.toNat ∨
        a.dataPtr.toNat +
          ((payPre t dex mkt pool destTok mint vault tokProg).readU64 (a + ABI.accDataLenOffset)).toNat +
          MAX_PERMITTED_DATA_INCREASE.toNat ≤ rData.toNat))
  callee : ∀ payout : UInt64, payout.toNat = payNat →
    CalleeOk (payPre t dex mkt pool destTok mint vault tokProg) percProg dex mkt pool destTok mint vault tokProg
      (poolWithdrawOp kind) payout

/-- The exit cap as a natural number (`delay = 0` means no cap). -/
def capNat (delay burn exitCap pending : UInt64) : Nat :=
  if delay > 0 then floorMulDiv burn.toNat exitCap.toNat pending.toNat else 2 ^ 64 - 1

theorem WdKept.trans {W V : Ptr → Prop} {k l : Nat} {s t u : SvmState} (h : WdKept W k s t) (g : WdKept V l t u) :
    WdKept (fun x => W x ∨ V x) (k + l) s u := ⟨g.1.trans h.1, h.2.1.trans_union g.2.1, h.2.2.trans g.2.2⟩

theorem WdKept.weaken {W V : Ptr → Prop} {k l : Nat} {s t : SvmState} (h : WdKept W k s t) (hw : ∀ x, W x → V x)
    (hk : k ≤ l) : WdKept V l s t := by
  have hs := h.2.2.1
  exact ⟨h.1, h.2.1.weaken hw, ⟨by omega, h.2.2.2⟩⟩

theorem eff_reads {tM : SvmState} {rData pData : Ptr} {burn curSh totSh delay capLimit : UInt64}
    (hr : inAccMem rData 136) (hp : inAccMem (pData + InsPoolOff.totalShares) 8)
    (hd : (pData + InsPoolOff.totalShares).toNat + 8 ≤ rData.toNat ∨
      rData.toNat + 136 ≤ (pData + InsPoolOff.totalShares).toNat) :
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (rData + InsRecOff.shares) = curSh - burn ∧
    (effState tM rData pData burn curSh totSh delay capLimit).readU64 (pData + InsPoolOff.totalShares) =
      totSh - burn := by
  have hr2 := hr.2
  have hp2 := hp.2
  have e8 := addn hr InsRecOff.shares (by decide)
  have o8 : (InsRecOff.shares).toNat = 8 := rfl
  unfold effState effPre
  simp only [InsRecOff.shares, InsRecOff.minShares] at *
  constructor
  all_goals rw [commitState_other hr (by omega) (by omega)]
  all_goals svm_raw_read

theorem inAcc_sub {r : Ptr} {n : Nat} (h : inAccMem r n) (off : UInt64) (m : Nat) (ho : off.toNat + m ≤ n) :
    inAccMem (r + off) m := (Clear.sub (W := fun _ => False) ⟨h, fun _ _ h => h⟩ off m ho).1

/-- The payout of the compiled handler as a natural number: `min (floor (burn * ins / totalShares)) exitCap`. -/
def wdPayNat (s : SvmState) (ix : LeanSVM.ByteSlice) (pData rData : Ptr) (ins : UInt64) : Nat :=
  min (floorMulDiv (s.readU64 (ix.ptr + 1)).toNat ins.toNat (s.readU64 (pData + InsPoolOff.totalShares)).toNat)
    (capNat (s.readU64 (pData + InsPoolOff.withdrawDelaySlots)) (s.readU64 (ix.ptr + 1))
      (s.readU64 (rData + InsRecOff.exitCapPayout)) (s.readU64 (rData + InsRecOff.pendingWithdrawShares)))

/-- Legacy instruction lengths discharge the decoded-minimum premise without any payout assumption. -/
theorem wdMinOk_legacy (s : SvmState) (ix : LeanSVM.ByteSlice) (pData rData : Ptr) (ins : UInt64)
    (legacy : ix.len ≠ 17) :
    (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤ wdPayNat s ix pData rData ins := by
  simp only [beq_iff_eq, legacy, ↓reduceIte]
  exact Nat.zero_le _

/-- The receipt data is not touched by the Core CPI or the event log. -/
theorem recFrame {kind : UInt8} {tE u t sP : SvmState} {pool dex mkt destTok mint vault tokProg percProg : AccountView}
    {pData rData : Ptr} {payNat : Nat}
    (pp : PayPre tE kind pool dex mkt destTok mint vault tokProg percProg pData rData payNat)
    (hr : inAccMem rData 136)
    (spec : CpiForwardSpec (payPre tE dex mkt pool destTok mint vault tokProg) u t
      (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
        tokProg).call percProg ⟨(payPre tE dex mkt pool destTok mint vault tokProg).stackSp - 736 + 544, 9⟩
      (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
        tokProg).entries
      (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint vault
        tokProg).views 736)
    (hmem : sP.mem = t.mem) :
    ∀ o : UInt64, o.toNat + 8 ≤ 136 → sP.readU64 (rData + o) = tE.readU64 (rData + o) := by
  intro o ho
  obtain ⟨-, memP⟩ := payPre_frame tE dex mkt pool destTok mint vault tokProg (pp.room.mono (by omega))
  have hn := sp_sub 56 56 rfl (pp.room.mono (by omega))
  have := pp.room.2
  have := hr.1
  have := hr.2
  have := addn hr o (by omega)
  have unch := spec.wire.preserve_account_span (p := rData) (len := 136) spec.frame
    (by change (tE.stackSp - 56).toNat ≤ _
        omega)
    (by change (tE.stackSp - 56).toNat ≤ _
        omega)
    hr.1 pp.static.mems pp.recOut
  have hrng : memEqRange (payPre tE dex mkt pool destTok mint vault tokProg).mem sP.mem (rData + o) 8 :=
    fun x hx => hmem ▸ unch x (by
      unfold inSpan at hx ⊢
      have h136 : (136 : UInt64).toNat = 136 := rfl
      have h8 : (8 : UInt64).toNat = 8 := rfl
      omega)
  rw [(readU64_eq_of_memEqRange (by omega) hrng).symm]
  exact rd64 memP (clr (inAcc_sub hr o 8 ho))

/-- Hypotheses of `handleWithdrawK_exists`: the parsed ten-account input, the guard and field conditions, stack
    room, disjoint spans, cooldown and queued-exit windows, the market read and the pay-stage contract. -/
structure WdHyps (kind : UInt8) (s : SvmState) (input : Ptr) (n : UInt64)
    (pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView) (progId : Ptr)
    (ix : LeanSVM.ByteSlice) (ins : UInt64) : Prop where
  parsed : Parsed10 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  guards : WdGuards s pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix
  room : StackRoom s 96
  align : s.stackSp.toNat % 8 = 0
  receiptMem : inAccMem (AccountView.dataPtr receipt) 136
  poolMem : inAccMem (AccountView.dataPtr pool) 168
  disjoint : (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat + 8 ≤ (AccountView.dataPtr receipt).toNat ∨
    (AccountView.dataPtr receipt).toNat + 136 ≤ (AccountView.dataPtr pool + InsPoolOff.totalShares).toNat
  cooled : s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) > 0 →
    (s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot)).toNat +
      (s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots)).toNat < 2 ^ 64 ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.lastDepositSlot) +
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.cooldownSlots) ≤ s.slot
  delayed : s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 →
    0 < s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) ∧
    s.readU64 (AccountView.dataPtr receipt + InsRecOff.withdrawUnlockSlot) ≤ s.slot
  market : ∀ t, MemStackOr s t (fun _ => False) → wdIns kind percProg mkt (AccountView.dataPtr pool) t = .ok ins t
  minOk : (if ix.len == 17 then s.readU64 (ix.ptr + 9) else 0).toNat ≤
    wdPayNat s ix pool.dataPtr receipt.dataPtr ins
  pay : ∀ tE, WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE →
    0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
    PayPre tE kind pool dex mkt destTok mint vault tokProg percProg (AccountView.dataPtr pool)
      (AccountView.dataPtr receipt) (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins)

/-- Conclusion of `handleWithdrawK_exists`, with the Core opcode `op` named explicitly. -/
def WdConcl (kind op : UInt8) (s : SvmState) (input : Ptr)
    (pool receipt dex mkt destTok mint vault tokProg percProg : AccountView) (ix : LeanSVM.ByteSlice)
    (ins : UInt64) : Prop :=
  ∃ tE sPost, handleWithdrawK kind input s = .ok () sPost ∧
    WdKept (Wfoot (AccountView.dataPtr receipt) (AccountView.dataPtr pool)) 96 s tE ∧
    tE.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) =
      s.readU64 (AccountView.dataPtr receipt + InsRecOff.shares) - s.readU64 (ix.ptr + 1) ∧
    tE.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) =
      s.readU64 (AccountView.dataPtr pool + InsPoolOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
    (∃ capLimit : UInt64, capLimit.toNat = capNat (s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots))
        (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout))
        (s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)) ∧
      tE.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) =
        (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 then
          s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) - s.readU64 (ix.ptr + 1)
        else s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares)) ∧
      tE.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) =
        (if s.readU64 (AccountView.dataPtr pool + InsPoolOff.withdrawDelaySlots) > 0 then
          (if s.readU64 (AccountView.dataPtr receipt + InsRecOff.pendingWithdrawShares) - s.readU64 (ix.ptr + 1) == 0
            then 0 else s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout) - capLimit)
        else s.readU64 (AccountView.dataPtr receipt + InsRecOff.exitCapPayout))) ∧
    (wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins = 0 → sPost.mem = tE.mem) ∧
    (0 < wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins →
      ∃ (payout : UInt64) (u t : SvmState), payout.toNat =
          wdPayNat s ix (AccountView.dataPtr pool) (AccountView.dataPtr receipt) ins ∧ sPost.mem = t.mem ∧
        CpiForwardSpec (payPre tE dex mkt pool destTok mint vault tokProg) u t
          (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint
            vault tokProg).call percProg
          ⟨(payPre tE dex mkt pool destTok mint vault tokProg).stackSp - 736 + 544, 9⟩
          (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint
            vault tokProg).entries
          (withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool destTok mint
            vault tokProg).views 736 ∧
        memReadBytes u.mem ((withdrawLayout (payPre tE dex mkt pool destTok mint vault tokProg).stackSp dex mkt pool
          destTok mint vault tokProg).call.inv u).dataPtr 9 = [op] ++ u64ToLeBytes payout ∧
        u.linkedCalleeProgs = tE.linkedCalleeProgs ∧
        ∀ o : UInt64, o.toNat + 8 ≤ 136 →
          sPost.readU64 (AccountView.dataPtr receipt + o) = tE.readU64 (AccountView.dataPtr receipt + o))

/-- Constructive compiled forward execution of `InsuranceModule.handleWithdrawK` for any pool kind.

    Scope. Under `WdHyps` (the `Parsed10` ten-account parse chain, the guards, stack room, cooldown/queued-exit
    windows, `WdHyps.market` and the pay-stage `PayPre` contract) it produces `tE` (the effect state) and `sPost`
    with `handleWithdrawK kind input s = .ok () sPost`, and proves:
    * `pool.totalShares` and the receipt `shares`/queue fields at `tE` (burn, pending shares, exit cap).
    * The receipt data is preserved from `tE` to `sPost` (`WdConcl`, last conjunct).
    * for `payout = 0`, `sPost.mem = tE.mem`, and for `payout > 0` the exact forwarded 9-byte CPI
      `[op] ++ u64ToLeBytes payout` as a `CpiForwardSpec`, with `sPost.mem = t.mem` of that call.
    It does not by itself state SPL balances or `pool.totalShares` at `sPost`, see `TypedInsWithdrawPayment`. -/
theorem handleWithdrawK_exists {kind : UInt8} (op : UInt8) (hop : poolWithdrawOp kind = op) {s : SvmState}
    {input : Ptr} {n : UInt64} {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView}
    {progId : Ptr} {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps kind s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdConcl kind op s input pool receipt dex mkt destTok mint vault tokProg percProg ix ins := by
  let pD := AccountView.dataPtr pool
  let rD := AccountView.dataPtr receipt
  let burn := s.readU64 (ix.ptr + 1)
  obtain ⟨P, G, room, al, hr, hp, hd, cool, delayed, hIns, minOk, hPay⟩ := H
  subst hop
  unfold WdConcl
  rw [handler_eq, bind_run P.parse]
  dsimp only
  rw [bind_same (guard P.ok), bind_same P.c1, bind_same P.c2, bind_same P.c3, bind_same P.c4, bind_same P.c5,
    bind_same P.c6, bind_same P.c7, bind_same P.c8, bind_same P.c9, wdGuard_run G]
  have hp' : inAccMem (pD + InsPoolOff.totalShares) 8 := inAcc_sub hp _ 8 (by decide)
  obtain ⟨t, hGate, k1, al1, room1⟩ := wdGate_run (m := 7) (kind := kind) (pool := pool) (receipt := receipt)
    (dex := dex) (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault) (tokProg := tokProg)
    (percProg := percProg) (room.mono (by omega)) al
    (fun hc => ⟨inAcc_sub hr _ 8 (by decide), (cool hc).1, (cool hc).2⟩)
  rw [hGate]
  have rd : ∀ {u}, MemStackOr s u (fun _ => False) → ∀ p, inAccMem p 8 → u.readU64 p = s.readU64 p :=
    fun hu p h => rd64 hu (clr h)
  have iR : ∀ o : UInt64, o.toNat + 8 ≤ 136 → inAccMem (rD + o) 8 := fun o ho => inAcc_sub hr o 8 ho
  have iP : ∀ o : UInt64, o.toNat + 8 ≤ 168 → inAccMem (pD + o) 8 := fun o ho => inAcc_sub hp o 8 ho
  obtain ⟨capL, tC, hCap, k2, roomC, capPos, capNeg⟩ := wdCap_run (m := 7) (kind := kind) (pool := pool)
    (receipt := receipt) (dex := dex) (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault)
    (tokProg := tokProg) (percProg := percProg) room1 al1 (by
      intro hdel
      rw [rd k1.2.1 _ (iP _ (by decide))] at hdel
      obtain ⟨a, b, c⟩ := delayed hdel
      rw [rd k1.2.1 _ (iR _ (by decide)), rd k1.2.1 _ (iR _ (by decide)), rd k1.2.1 _ (iR _ (by decide)), k1.1.slot]
      exact ⟨a, b, c, iR _ (by decide), mulDiv_bound b⟩)
  rw [hCap]
  have m12 : MemStackOr s tC (fun _ => False) := (k1.2.1.trans_union k2.2.1).weaken fun _ h => h.elim id id
  obtain ⟨q, tM, run, qv, hPost, kE, memM⟩ := wdPost_run (kind := kind) (pool := pool) (receipt := receipt) (dex := dex)
    (mkt := mkt) (destTok := destTok) (mint := mint) (vault := vault) (tokProg := tokProg) (percProg := percProg)
    (curSh := s.readU64 (rD + InsRecOff.shares)) (hIns tC m12) (roomC.mono (by omega)) hr hp'
    (UInt64.pos_iff_ne_zero.mp G.totPos) (UInt64.le_iff_toNat_le.mpr (Nat.le_trans
      (UInt64.le_iff_toNat_le.mp G.burnLeCur) (UInt64.le_iff_toNat_le.mp G.curLeTot)))
  rw [hPost]
  have K : WdKept (Wfoot rD pD) 96 s (effState tM rD pD burn (s.readU64 (rD + InsRecOff.shares))
      (s.readU64 (pD + InsPoolOff.totalShares)) (t.readU64 (pD + InsPoolOff.withdrawDelaySlots)) capL) :=
    ((k1.trans k2).trans kE).weaken (fun x h => h.elim (fun h => h.elim (fun f => f.elim) fun f => f.elim) id)
      (by omega)
  have reads := eff_reads (tM := tM) (rData := rD) (pData := pD) (burn := burn)
    (curSh := s.readU64 (rD + InsRecOff.shares)) (totSh := s.readU64 (pD + InsPoolOff.totalShares))
    (delay := t.readU64 (pD + InsPoolOff.withdrawDelaySlots)) (capLimit := capL) hr hp' hd
  have memS : MemStackOr s tM (fun _ => False) := (m12.trans_union memM).weaken fun _ h => h.elim id id
  have hcap : capL.toNat = capNat (s.readU64 (pD + InsPoolOff.withdrawDelaySlots)) burn
      (s.readU64 (rD + InsRecOff.exitCapPayout)) (s.readU64 (rD + InsRecOff.pendingWithdrawShares)) := by
    unfold capNat
    rw [rd k1.2.1 _ (iP _ (by decide)), rd k1.2.1 _ (iR _ (by decide)), rd k1.2.1 _ (iR _ (by decide))] at capPos
    rw [rd k1.2.1 _ (iP _ (by decide))] at capNeg
    split
    next h => exact capPos h
    next h => exact (capNeg h).symm ▸ rfl
  have hpay : (if q ≤ capL then q else capL).toNat = wdPayNat s ix pD rD ins := by
    unfold wdPayNat
    rw [← qv, ← hcap]
    split
    next h => exact (Nat.min_eq_left (UInt64.le_iff_toNat_le.mp h)).symm
    next h => exact (Nat.min_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (Std.not_le.mp h)))).symm
  rw [ite_eq_left (UInt64.le_iff_toNat_le.mpr (hpay ▸ minOk))]
  rw [rd k1.2.1 _ (iP InsPoolOff.withdrawDelaySlots (by decide))] at K reads ⊢
  have pc := eff_pc (tM := tM) (rData := rD) (pData := pD) (burn := burn) (curSh := s.readU64 (rD + InsRecOff.shares))
    (totSh := s.readU64 (pD + InsPoolOff.totalShares)) (delay := s.readU64 (pD + InsPoolOff.withdrawDelaySlots))
    (capLimit := capL) hr hp' hd
  rw [rd memS _ (iR _ (by decide)), rd memS _ (iR _ (by decide))] at pc
  by_cases hz : 0 < wdPayNat s ix pD rD ins
  · have pp := hPay _ K hz
    obtain ⟨u, t', sP, hrun, hmem, spec, bytes, lk⟩ := wdPay_pos (kind := kind) (burn := burn)
      (newTot := s.readU64 (pD + InsPoolOff.totalShares) - burn) (ins := ins)
      (UInt64.lt_iff_toNat_lt.mpr (hpay.symm ▸ hz))
      pp.wDx pp.wMk pp.wDt pp.wVl pp.tok pp.room pp.bump pp.static (pp.callee _ hpay)
    exact ⟨_, sP, hrun, K, reads.1, reads.2, ⟨capL, hcap, pc.1, pc.2⟩, fun h0 => absurd h0 (Nat.pos_iff_ne_zero.mp hz),
      fun _ => ⟨_, u, t', hpay, hmem, spec, bytes, lk, recFrame (kind := kind) pp hr spec hmem⟩⟩
  · rw [show (if q ≤ capL then q else capL) = 0 from UInt64.toNat_inj.mp (hpay.trans (Nat.eq_zero_of_not_pos hz))]
    obtain ⟨sP, hrun, hmem, -⟩ := wdPay_zero (kind := kind) (pool := pool) (dex := dex) (mkt := mkt)
      (destTok := destTok) (mint := mint) (vault := vault) (tokProg := tokProg) (percProg := percProg)
      (pData := pD) (s := effState tM rD pD burn (s.readU64 (rD + InsRecOff.shares))
        (s.readU64 (pD + InsPoolOff.totalShares)) (s.readU64 (pD + InsPoolOff.withdrawDelaySlots)) capL)
      (burn := burn) (newTot := s.readU64 (pD + InsPoolOff.totalShares) - burn) (ins := ins)
    exact ⟨_, sP, hrun, K, reads.1, reads.2, ⟨capL, hcap, pc.1, pc.2⟩, fun _ => hmem, fun h => absurd h hz⟩

/-- `kind = 0`: the Insurance pool, Core `WithdrawInsurance`. -/
theorem handleWithdrawInsurance_exists {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps 0 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdConcl 0 IxOp.withdrawInsurance s input pool receipt dex mkt destTok mint vault tokProg percProg ix ins :=
  handleWithdrawK_exists _ rfl H

/-- `kind = 1`: the Buffer pool, Core `WithdrawBuffer`. -/
theorem handleWithdrawBuffer_exists {s : SvmState} {input : Ptr} {n : UInt64}
    {pool receipt owner dex mkt destTok mint vault tokProg percProg : AccountView} {progId : Ptr}
    {ix : LeanSVM.ByteSlice} {ins : UInt64}
    (H : WdHyps 1 s input n pool receipt owner dex mkt destTok mint vault tokProg percProg progId ix ins) :
    WdConcl 1 IxOp.withdrawBuffer s input pool receipt dex mkt destTok mint vault tokProg percProg ix ins :=
  handleWithdrawK_exists _ rfl H

end Percolator.Verify.TypedInsWithdrawExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsWithdrawExists."
