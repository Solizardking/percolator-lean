import Percolator.Verify.AbstractVaultWithdrawFullC
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
/-! ### 3. Constructive `handleRequestWithdrawVault` (Op 5, `0 ≤ k ≤ 8` markets) -/
/-- The five fixed accounts of `RequestWithdrawVault`. -/
structure ReqAccs where
  vault : AccountView
  receipt : AccountView
  owner : AccountView
  vaultPfl : AccountView
  percProg : AccountView
def reqCommit (r : ReqAccs) (curSlot reqShares unlockSlot capPayout : UInt64) : SolanaM Unit := do
  let vData := AccountView.dataPtr r.vault
  let rData := AccountView.dataPtr r.receipt
  SolanaM.require (← AccountView.isWritable r.vault) Err.invalidAccountData
  let oldPend ← loadU64 vData PvOff.totalPendingShares
  storeU64 vData PvOff.totalPendingShares (← checkedAdd64 oldPend reqShares)
  accruePvReceipt rData curSlot
  storeU64 rData PvRecOff.pendingWithdrawShares reqShares
  storeU64 rData PvRecOff.withdrawRequestSlot curSlot
  storeU64 rData PvRecOff.withdrawUnlockSlot unlockSlot
  storeU64 rData PvRecOff.exitCapPayout capPayout
def reqNavTail (r : ReqAccs) (mktStart nMkts curSlot reqShares totSh unlockSlot : UInt64) :
    SolanaM Unit := do
  let vData := AccountView.dataPtr r.vault
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr r.percProg)
  storeU64 mCtx 16 nMkts
  let (totCap, _) ← loadFreshPvNav vData r.vaultPfl r.percProg mCtx curSlot 2
  let capPayout ← if totCap == 0 then pure 0 else LeanSVM.Math.mulDiv64 reqShares totCap totSh
  reqCommit r curSlot reqShares unlockSlot capPayout
def reqNav (r : ReqAccs) (n : UInt64) (_ix : LeanSVM.ByteSlice) (curSlot reqShares totSh : UInt64) :
    SolanaM Unit := do
  let vData := AccountView.dataPtr r.vault
  let delay ← loadU64 vData PvOff.withdrawDelaySlots
  let unlockSlot ← checkedAdd64 curSlot delay
  let nMkts := n - 5
  let mktStart ← if nMkts > 0 then AccountView.nextCursor r.percProg else pure 0
  reqNavTail r mktStart nMkts curSlot reqShares totSh unlockSlot
def reqPre (input : Ptr) : SolanaM Unit := do
  let (n, vault, ix, progId) ← Input.parseIxOnly input
  SolanaM.require (n >= 5 && ix.len >= 9) Err.invalidInstructionData
  let receipt  ← AccountView.nextCursor vault
  let owner    ← AccountView.nextCursor receipt
  let vaultPfl ← AccountView.nextCursor owner
  let percProg ← AccountView.nextCursor vaultPfl
  PercolatorVault.requireNonDup vault
  PercolatorVault.requireNonDup receipt
  PercolatorVault.requireNonDup owner
  PercolatorVault.requireNonDup vaultPfl
  PercolatorVault.requireNonDup percProg
  SolanaM.require (← AccountView.isSigner owner) Err.missingRequiredSignature
  SolanaM.require (← AccountView.isWritable receipt) Err.invalidAccountData
  checkPvVault vault progId
  let vData := AccountView.dataPtr vault
  SolanaM.require (← pubkeyEq (AccountView.keyPtr percProg) (vData + PvOff.percProg)) VErr.progMismatch
  SolanaM.require (← pubkeyEq (AccountView.ownerPtr receipt) progId) Err.illegalOwner
  SolanaM.require ((← AccountView.dataLen receipt) == PvRecOff.size) Err.invalidAccountData
  let rData := AccountView.dataPtr receipt
  SolanaM.require ((← loadU32 rData PvRecOff.magic) == MAGIC_PVREC) PErr.invalidMagic
  SolanaM.require (← pubkeyEq (rData + PvRecOff.vault) (AccountView.keyPtr vault)) VErr.vaultMismatch
  SolanaM.require (← pubkeyEq (rData + PvRecOff.owner) (AccountView.keyPtr owner)) PErr.ownerMismatch
  let reqShares ← loadU64 ix.ptr 1
  let curSh ← loadU64 rData PvRecOff.shares
  let totSh ← loadU64 vData PvOff.totalShares
  SolanaM.require (reqShares > 0 && reqShares <= curSh && curSh <= totSh &&
                   totSh - reqShares >= DEAD_PV_SHARES) PErr.insufficientFunds
  SolanaM.require ((← loadU64 rData PvRecOff.pendingWithdrawShares) == 0) VErr.withdrawAlreadyPending
  let curSlot ← PercolatorVault.getClockSlot
  reqNav ⟨vault, receipt, owner, vaultPfl, percProg⟩ n ix curSlot reqShares totSh
theorem req_split : handleRequestWithdrawVault = reqPre := rfl
attribute [irreducible] reqNav reqPre
/-- Address-space layout for `RequestWithdrawVault` with trailing market accounts. -/
structure ReqLay (r : ReqAccs) (ix : LeanSVM.ByteSlice) (mkts : List AccountView) : Prop where
  mI : inAccMem ix.ptr 9
  mV : inAccMem (AccountView.dataPtr r.vault) PvOff.size.toNat
  mHv : inAccMem r.vault 88
  mR : inAccMem (AccountView.dataPtr r.receipt) PvRecOff.size.toNat
  mHr : inAccMem r.receipt 88
  mP : inAccMem (AccountView.dataPtr r.vaultPfl) PflOff.size.toNat
  mHp : inAccMem r.vaultPfl 88
  mHg : inAccMem r.percProg 88
  mM : ∀ m ∈ mkts, inAccMem m 88
  mMD : ∀ m ∈ mkts, inAccMem (AccountView.dataPtr m) MktOff.size.toNat
  dVR : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size (AccountView.dataPtr r.receipt) PvRecOff.size
  dVP : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size (AccountView.dataPtr r.vaultPfl) PflOff.size
  dVHp : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size r.vaultPfl 88
  dVHg : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size r.percProg 88
  dVHv : spansDisjoint (AccountView.dataPtr r.vault) PvOff.size r.vault 88
  dVM : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.vault) PvOff.size m 88
  dVMD : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.vault) PvOff.size (AccountView.dataPtr m) MktOff.size
  dIV : spansDisjoint ix.ptr 9 (AccountView.dataPtr r.vault) PvOff.size
  dIR : spansDisjoint ix.ptr 9 (AccountView.dataPtr r.receipt) PvRecOff.size
  dRP : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size (AccountView.dataPtr r.vaultPfl) PflOff.size
  dRV : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size r.vault 88
  dRPf : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size r.vaultPfl 88
  dRPg : spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size r.percProg 88
  dRM : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size m 88
  dRMD : ∀ m ∈ mkts, spansDisjoint (AccountView.dataPtr r.receipt) PvRecOff.size (AccountView.dataPtr m) MktOff.size
/-- Header and validation facts of the five `RequestWithdrawVault` accounts. -/
structure ReqHdr (n : UInt64) (input : Ptr) (r : ReqAccs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) : Prop where
  hp : Input.parseIxOnly input s = .ok (n, r.vault, ix, progId) s
  c1 : AccountView.nextCursor r.vault s = .ok r.receipt s
  c2 : AccountView.nextCursor r.receipt s = .ok r.owner s
  c3 : AccountView.nextCursor r.owner s = .ok r.vaultPfl s
  c4 : AccountView.nextCursor r.vaultPfl s = .ok r.percProg s
  g0 : (decide (n ≥ 5) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 r.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 r.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 r.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 r.vaultPfl == ABI.nonDupMarker) = true
  g5 : (s.readU8 r.percProg == ABI.nonDupMarker) = true
  g6 : (s.readU8 (r.owner + ABI.accIsSignerOffset) != 0) = true
  g7 : (s.readU8 (r.receipt + ABI.accIsWritableOffset) != 0) = true
  g8 : decide (readPubkey s r.vault.ownerPtr = readPubkey s progId) = true
  g9 : (s.readU64 (r.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g10 : (s.readU32 (r.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g11 : decide (readPubkey s r.percProg.keyPtr = readPubkey s (r.vault.dataPtr + PvOff.percProg)) = true
  g12 : decide (readPubkey s r.receipt.ownerPtr = readPubkey s progId) = true
  g13 : (s.readU64 (r.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g14 : (s.readU32 (r.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g15 : decide (readPubkey s (r.receipt.dataPtr + PvRecOff.vault) = readPubkey s r.vault.keyPtr) = true
  g16 : decide (readPubkey s (r.receipt.dataPtr + PvRecOff.owner) = readPubkey s r.owner.keyPtr) = true
  g17 : (decide (s.readU64 (ix.ptr + 1) > 0) &&
      decide (s.readU64 (ix.ptr + 1) ≤ s.readU64 (r.receipt.dataPtr + PvRecOff.shares)) &&
      decide (s.readU64 (r.receipt.dataPtr + PvRecOff.shares) ≤ s.readU64 (r.vault.dataPtr + PvOff.totalShares)) &&
      decide (s.readU64 (r.vault.dataPtr + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ≥ DEAD_PV_SHARES)) = true
  g18 : (s.readU64 (r.receipt.dataPtr + PvRecOff.pendingWithdrawShares) == 0) = true
/-- Queue-request numeric & writability premises at the entry state `s`. -/
structure ReqHyp (r : ReqAccs) (ix : LeanSVM.ByteSlice) (s : SvmState) : Prop where
  wVault : (s.readU8 (r.vault + ABI.accIsWritableOffset) != 0) = true
  fitUnlock : s.slot.toNat + (s.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)).toNat < 2 ^ 64
  fitPend : (s.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares)).toNat +
    (s.readU64 (ix.ptr + 1)).toNat < 2 ^ 64
/-- Memory write footprint of `handleRequestWithdrawVault`: only `vault.totalPendingShares` and
    `receipt` data bytes `88..152` (queue fields + accrual fields). -/
def ReqWall (r : ReqAccs) : Ptr → Prop := fun x =>
  inSpan (AccountView.dataPtr r.vault + PvOff.totalPendingShares) 8 x ∨
  inSpan (AccountView.dataPtr r.receipt + 88) 64 x
/-- Post-state of `handleRequestWithdrawVault`: exact snapshot valuation cap, unlock slot, and counters. -/
def ReqPost (r : ReqAccs) (ix : LeanSVM.ByteSlice) (s0 s1 : SvmState) : Prop :=
  MemStackOr s0 s1 (ReqWall r) ∧
  Plain s0 s1 ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.pendingWithdrawShares) = s0.readU64 (ix.ptr + 1) ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawUnlockSlot) =
    s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawRequestSlot) = s0.slot ∧
  s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.exitCapPayout) =
    UInt64.ofNat (floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat
      (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
        s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat) ∧
  s1.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) =
    s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) + s0.readU64 (ix.ptr + 1)
theorem st64_sub {w t : SvmState} {p sz lo len off v : UInt64} (m : inAccMem p sz.toNat)
    (hF : MemStackOr w t (fun x => inSpan (p + lo) len x))
    (h1 : lo.toNat ≤ off.toNat) (h2 : off.toNat + 8 ≤ lo.toNat + len.toNat) (h3 : lo.toNat + len.toNat ≤ sz.toNat) :
    ∃ u, storeU64 p off v t = .ok () u ∧ MemStackOr w u (fun x => inSpan (p + lo) len x) ∧
      Plain t u ∧ u.stackSp = t.stackSp ∧ u.readU64 (p + off) = v ∧
      ∀ {o2 : Ptr}, o2.toNat + 8 ≤ sz.toNat → (o2.toNat + 8 ≤ off.toNat ∨ off.toNat + 8 ≤ o2.toNat) →
        u.readU64 (p + o2) = t.readU64 (p + o2) := by
  have hm := inAccMem_sub m (off := off) (w := 8) (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  refine ⟨_, (fwd_storeU64 p off v t hm.noWrap).run,
    (hF.trans (CpiBufAuto.memStackOr_writeU64 v hm.noWrap)).weaken
      fun x hx => hx.elim id (inSpan_sub_base m h1 (by omega) h3 x),
    ⟨_, _, rfl⟩, rfl, SvmState.readU64_writeU64_same _ _ _, fun {o2} ho2 hd =>
      CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 v hm.noWrap) (inAccMem_sub m ho2)
        (av_same_sub m (by omega) (by omega) (by omega))⟩
theorem accrue_ex_tight (rData : Ptr) (cur : UInt64) (w : SvmState) (mR : inAccMem rData 152) :
    ∃ u, accruePvReceipt rData cur w = .ok () u ∧
      MemStackOr w u (fun x => inSpan (rData + 136) 16 x) ∧ Plain w u ∧ u.stackSp = w.stackSp := by
  refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_ld rfl ?_)))
  obtain ⟨t1, s1, f1, p1, sp1, -⟩ := st64_sub (sz := 152) (lo := 136) (len := 16) mR (MemStackOr.refl w _)
    (off := PvRecOff.cumShareSlots) (v := _) (by decide) (by decide) (by decide)
  obtain ⟨t2, s2, f2, p2, sp2, -⟩ := st64_sub (sz := 152) (lo := 136) (len := 16) mR f1
    (off := PvRecOff.lastAccrualSlot) (v := cur) (by decide) (by decide) (by decide)
  exact ⟨t2, (bind_okV s1).trans s2, f2, p1.trans p2, sp2.trans sp1⟩
theorem reqCommit_ok (r : ReqAccs) (s0 t5 : SvmState)
    (reqShares capPay delVal : UInt64) (lay : ReqLay r ix mkts)
    (hWrt : t5.readU8 (r.vault + ABI.accIsWritableOffset) = s0.readU8 (r.vault + ABI.accIsWritableOffset))
    (hPend : t5.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) =
      s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares))
    (hReq : reqShares = s0.readU64 (ix.ptr + 1))
    (hCap : capPay = UInt64.ofNat (floorMulDiv (s0.readU64 (ix.ptr + 1)).toNat
      (s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.capital) +
        s0.readU64 (AccountView.dataPtr r.vaultPfl + PflOff.totalLockedMm)).toNat
      (s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalShares)).toNat))
    (hDel : delVal = s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots))
    (hw : MemStackOr s0 t5 (fun _ => False)) (p5 : Plain s0 t5) (rh : ReqHyp r ix s0) :
    ∃ s1, reqCommit r s0.slot reqShares delVal capPay t5 = .ok () s1 ∧ ReqPost r ix s0 s1 := by
  refine seq_ld rfl (seq_req (hWrt.symm ▸ rh.wVault) (seq_ld rfl ?_))
  rw [hPend, hReq]
  refine seq_add rh.fitPend ?_
  have mVP := inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide)
  obtain ⟨t6, h6, f6, p6, -, rd6, -⟩ := st64_sub (sz := PvOff.size) (lo := PvOff.totalPendingShares) (len := 8)
    lay.mV (MemStackOr.refl t5 _) (off := PvOff.totalPendingShares)
    (v := s0.readU64 (AccountView.dataPtr r.vault + PvOff.totalPendingShares) + s0.readU64 (ix.ptr + 1))
    (by decide) (by decide) (by decide)
  obtain ⟨t7, h7, f7, p7, -⟩ := accrue_ex_tight (AccountView.dataPtr r.receipt) s0.slot t6 lay.mR
  obtain ⟨t8, h8, f8, p8, -, rd8, -⟩ := st64_sub (sz := PvRecOff.size) (lo := 88) (len := 64) lay.mR
    (f7.weaken (inSpan_sub_base (sz := PvRecOff.size) lay.mR (by decide) (by decide) (by decide)))
    (off := PvRecOff.pendingWithdrawShares) (v := s0.readU64 (ix.ptr + 1)) (by decide) (by decide) (by decide)
  obtain ⟨t9, h9, f9, p9, -, rd9, pr9⟩ := st64_sub (sz := PvRecOff.size) (lo := 88) (len := 64) lay.mR f8
    (off := PvRecOff.withdrawRequestSlot) (v := s0.slot) (by decide) (by decide) (by decide)
  obtain ⟨t10, h10, f10, p10, -, rd10, pr10⟩ := st64_sub (sz := PvRecOff.size) (lo := 88) (len := 64) lay.mR f9
    (off := PvRecOff.withdrawUnlockSlot) (v := delVal) (by decide) (by decide) (by decide)
  obtain ⟨s1, hs1, fRec, ps1, -, rds1, pr11⟩ := st64_sub (sz := PvRecOff.size) (lo := 88) (len := 64) lay.mR f10
    (off := PvRecOff.exitCapPayout) (v := capPay) (by decide) (by decide) (by decide)
  refine ⟨s1, by rw [bind_okV h6, bind_okV h7, bind_okV h8, bind_okV h9, bind_okV h10]
                 exact hs1,
    (((hw.trans f6).weaken fun _ hx => hx.elim False.elim Or.inl).trans fRec).weaken fun _ hx => hx.elim id Or.inr,
    (p5.trans p6).trans (p7.trans (p8.trans (p9.trans (p10.trans ps1)))),
    by rw [pr11 (by decide) (by decide), pr10 (by decide) (by decide), pr9 (by decide) (by decide), rd8],
    by rw [pr11 (by decide) (by decide), rd10, hDel],
    by rw [pr11 (by decide) (by decide), pr10 (by decide) (by decide), rd9],
    hCap ▸ rds1,
    by rw [CpiBufAuto.readU64_outside_writes fRec mVP (av_disj_sub lay.mV lay.mR lay.dVR
         (o1 := PvOff.totalPendingShares) (w1 := 8) (o2 := 88) (w2 := 64) (by decide) (by decide)), rd6]⟩
theorem stk_store_read (t : SvmState) (p off v : UInt64)
    (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    ∃ u, storeU64 p off v t = .ok () u ∧ MemStackOr t u (fun _ => False) ∧ u.stackSp = t.stackSp ∧
      Plain t u ∧ u.readU64 (p + off) = v ∧
      (∀ p2, spansDisjoint (p + off) 8 p2 8 → p2.toNat + 8 ≤ 2 ^ 64 → u.readU64 p2 = t.readU64 p2) ∧
      (∀ x, ¬ inSpan (p + off) 8 x → u.mem x = t.mem x) :=
  have hh := UInt64.toNat_lt STACK_MEM_HI
  ⟨_, (fwd_storeU64 p off v t (by omega)).run, CpiBufAuto.stackOnly_writeU64 v h, rfl, ⟨_, _, rfl⟩,
    SvmState.readU64_writeU64_same _ _ _,
    fun _ hd hp2 => readU64_writeU64_disjoint_span _ _ _ _ (by omega) hp2 hd,
    fun x hx => mem_writeU64_outside_span t (p + off) x v (by omega) hx⟩
theorem mk_mCtx_cps {w : SvmState} {P : SvmState → Prop}
    (v0 v1 v2 : UInt64) (k : Ptr → SolanaM Unit) (room : StackRoom w 24)
    (T : ∀ t3, LocalStackRun 24 w t3 → t3.stackSp = w.stackSp - 24 →
      (w.stackSp - 24).toNat = w.stackSp.toNat - 24 →
      t3.readU64 (w.stackSp - 24 + 0) = v0 → t3.readU64 (w.stackSp - 24 + 8) = v1 →
      t3.readU64 (w.stackSp - 24 + 16) = v2 →
      ∃ t, k (w.stackSp - 24) t3 = .ok () t ∧ P t) :
    ∃ t, (do
      let mCtx ← stackAlloc 24
      storeU64 mCtx 0 v0
      storeU64 mCtx 8 v1
      storeU64 mCtx 16 v2
      k mCtx) w = .ok () t ∧ P t := by
  have hh := UInt64.toNat_lt STACK_MEM_HI
  have r1 := room.1
  have r2 := room.2
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e16 : (16 : UInt64).toNat = 16 := rfl
  let mCtx := w.stackSp - 24
  have hmCtx : mCtx.toNat = w.stackSp.toNat - 24 := u64_sub_toNat_noWrap (a := w.stackSp) (b := 24) (by omega)
  have hnw0 : (mCtx + 0).toNat = mCtx.toNat := by rw [u64_add_0]
  have hnw1 : (mCtx + 8).toNat = mCtx.toNat + 8 := u64_add_toNat_noWrap (by omega)
  have hnw2 : (mCtx + 16).toNat = mCtx.toNat + 16 := u64_add_toNat_noWrap (by omega)
  obtain ⟨t1, r1s, f1, s1s, p1, rd1, -, ab1⟩ := stk_store_read { w with stackSp := mCtx } mCtx 0 v0 (by omega)
  obtain ⟨t2, r2s, f2, s2s, p2, rd2, pr2, ab2⟩ := stk_store_read t1 mCtx 8 v1 (by omega)
  obtain ⟨t3, r3s, f3, s3s, p3, rd3, pr3, ab3⟩ := stk_store_read t2 mCtx 16 v2 (by omega)
  have hsp3 : t3.stackSp = mCtx := s3s.trans (s2s.trans s1s)
  have hsp3n := congrArg UInt64.toNat hsp3
  have ls3 : LocalStackRun 24 w t3 :=
    ⟨(f1.trans_same f2).trans_same f3, (Plain.trans ⟨_, _, rfl⟩ p1).trans (p2.trans p3),
      ⟨by omega, by omega⟩,
      fun x hx => (ab3 x fun ⟨_, h⟩ => by omega).trans
        ((ab2 x fun ⟨_, h⟩ => by omega).trans (ab1 x fun ⟨_, h⟩ => by omega)),
      fun ha => by omega⟩
  obtain ⟨t, ht, pt⟩ := T t3 ls3 hsp3 hmCtx
    ((pr3 (mCtx + 0) (.inr (by omega)) (by omega)).trans ((pr2 (mCtx + 0) (.inr (by omega)) (by omega)).trans rd1))
    ((pr3 (mCtx + 8) (.inr (by omega)) (by omega)).trans rd2) rd3
  refine seq (Q := fun p st => p = mCtx ∧ st = { w with stackSp := mCtx }) ⟨_, _, rfl, rfl, rfl⟩ fun _ _ qp => ?_
  obtain ⟨rfl, rfl⟩ := qp
  exact ⟨t, (bind_okV r1s).trans ((bind_okV r2s).trans ((bind_okV r3s).trans ht)), pt⟩
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
