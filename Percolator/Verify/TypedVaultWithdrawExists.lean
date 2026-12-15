import Percolator.Verify.TypedVaultAmmExit
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedReduceOnlyForwardStep
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Token2022Specs

/-! Common read, receipt and scratch facts for the withdrawal handler. -/
namespace Percolator.Verify.TypedVaultWithdrawExists
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI
open Percolator.Verify.TypedReduceOnlyForward Percolator.Verify.TypedReduceOnlyForwardStep

structure Accs where
  vault : AccountView
  receipt : AccountView
  owner : AccountView
  destTok : AccountView
  dex : AccountView
  vaultPfl : AccountView
  vaultAuthPda : AccountView
  mint : AccountView
  dexVault : AccountView
  tokProg : AccountView
  percProg : AccountView

def hwGate (a : Accs) (payout : UInt64) : SolanaM Unit :=
  pvRequireExitGate (AccountView.dataPtr a.vaultPfl) payout

def hwCpi (a : Accs) (payout mktStart nMkts : UInt64) : SolanaM Unit := do
  if payout > 0 then
    let accs7 ← stackAlloc 56
    storeU64 accs7 0  a.dex
    storeU64 accs7 8  a.vaultPfl
    storeU64 accs7 16 a.vaultAuthPda
    storeU64 accs7 24 a.destTok
    storeU64 accs7 32 a.mint
    storeU64 accs7 40 a.dexVault
    storeU64 accs7 48 a.tokProg
    let bump ← loadU8 (AccountView.dataPtr a.vault) PvOff.pdaBump
    cpiVaultTransfer7 a.percProg accs7 IxOp.withdrawCollateral payout (AccountView.keyPtr a.vault) bump 1 mktStart nMkts
  hwGate a payout

def hwB2 (a : Accs) (burnSh curSh payout mk nm : UInt64) : SolanaM Unit := do
  pvApplyWithdrawReceipt a.receipt a.owner (curSh - burnSh) burnSh
  hwCpi a payout mk nm

def hwB1b (a : Accs) (curSlot burnSh curSh totSh livePayout mk nm : UInt64) : SolanaM Unit := do
  let vData := AccountView.dataPtr a.vault
  let rData := AccountView.dataPtr a.receipt
  let delay ← loadU64 vData PvOff.withdrawDelaySlots
  let payout ← pvQueuedPayout rData delay burnSh livePayout curSlot
  accruePvReceipt rData curSlot
  storeU64 vData PvOff.totalShares (totSh - burnSh)
  hwB2 a burnSh curSh payout mk nm

def hwB1 (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64) : SolanaM Unit := do
  let vData := AccountView.dataPtr a.vault
  let rData := AccountView.dataPtr a.receipt
  let burnSh ← loadU64 ix.ptr 1
  let curSh  ← loadU64 rData PvRecOff.shares
  let totSh  ← loadU64 vData PvOff.totalShares
  SolanaM.require (burnSh > 0 && burnSh <= curSh && curSh <= totSh &&
                   totSh - burnSh >= DEAD_PV_SHARES) PErr.insufficientFunds
  let livePayout ← if cap == 0 then pure 0 else LeanSVM.Math.mulDiv64 burnSh cap totSh
  hwB1b a curSlot burnSh curSh totSh livePayout mk nm

def hwN2 (a : Accs) (n : UInt64) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (preIm : UInt64 := 0) : SolanaM Unit := do
  let vData := AccountView.dataPtr a.vault
  let nMkts ← pvDepositMktCount vData a.vaultPfl (n - 1)
  let mktStart ← if n > 11 then AccountView.nextCursor a.percProg else pure 0
  let mCtx ← stackAlloc 24
  storeU64 mCtx 0  mktStart
  storeU64 mCtx 8  (AccountView.keyPtr a.percProg)
  storeU64 mCtx 16 nMkts
  let loadedCount ← loadU64 mCtx 16
  SolanaM.require (preIm == 0 || loadedCount <= MAX_LEGS) Err.invalidInstructionData
  let nMkts := if preIm == 0 then n - 11 else loadedCount
  SolanaM.require (n >= 11 + nMkts) Err.notEnoughAccountKeys
  let (cap, _) ← loadFreshPvNav vData a.vaultPfl a.percProg mCtx curSlot
  pvCheckDepositSpotAligned vData a.vaultPfl a.percProg mCtx true
  hwB1 a ix curSlot cap mktStart nMkts

def hwNav (a : Accs) (n : UInt64) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) : SolanaM Unit := do
  let vData := AccountView.dataPtr a.vault
  let rData := AccountView.dataPtr a.receipt
  let unlockSlot ← checkedAdd64 (← loadU64 rData PvRecOff.lastDepositSlot) (← loadU64 vData PvOff.lockupSlots)
  SolanaM.require (curSlot >= unlockSlot) VErr.lockupActive
  let preIm ← loadU64 (AccountView.dataPtr a.vaultPfl) PflOff.totalIm
  SolanaM.require (preIm == 0 || curSlot > (← loadU64 rData PvRecOff.lastDepositSlot)) VErr.lockupActive
  let earlyBurn ← loadU64 ix.ptr 1
  let earlyPend ← loadU64 rData PvRecOff.pendingWithdrawShares
  let pendDec := if earlyBurn >= earlyPend then earlyPend else earlyBurn
  let curPend ← loadU64 vData PvOff.totalPendingShares
  let newPend ← checkedSub64 curPend pendDec
  storeU64 vData PvOff.totalPendingShares newPend
  hwN2 a n ix curSlot preIm

def hwPre (input : Ptr) : SolanaM Unit := do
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
  hwNav ⟨vault, receipt, owner, destTok, dex, vaultPfl, vaultAuthPda, mint, dexVault, tokProg, percProg⟩
    n ix curSlot

theorem handle_split : handleWithdrawVault = hwPre := by
  funext input
  unfold handleWithdrawVault
  rfl

attribute [irreducible] hwGate hwCpi hwB2 hwB1b hwB1 hwN2 hwNav hwPre

/-- A step that changes only the memory and the stack pointer (every configuration field is kept). -/
def Plain (s t : SvmState) : Prop := ∃ m sp, t = { s with mem := m, stackSp := sp }

theorem Plain.refl (s : SvmState) : Plain s s := ⟨s.mem, s.stackSp, rfl⟩

theorem Plain.trans {s t u : SvmState} (h : Plain s t) (g : Plain t u) : Plain s u :=
  let ⟨_, _, ht⟩ := h
  let ⟨m', sp', hu⟩ := g
  ⟨m', sp', hu.trans (ht ▸ rfl)⟩

/-- `m` is a `Plain` step that spends at most `n` stack bytes whenever `n` bytes are available. -/
def PlainM {α : Type} (m : SolanaM α) (n : Nat) : Prop :=
  ∀ s a t, n ≤ s.stackSp.toNat → m s = .ok a t → Plain s t ∧ StackStep s t n

theorem PlainM.mono {α : Type} {m : SolanaM α} {n k : Nat} (h : PlainM m n) (le : n ≤ k) : PlainM m k := by
  intro s a t hk r
  obtain ⟨p, c1, c2⟩ := h s a t (by omega) r
  exact ⟨p, by omega, c2⟩

theorem PlainM.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {n1 n2 : Nat} (hm : PlainM m n1)
    (hf : ∀ a, PlainM (f a) n2) : PlainM (m >>= f) (n1 + n2) := by
  intro s b t hn r
  obtain ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp r
  obtain ⟨p1, c1, c2⟩ := hm s a s1 (by omega) h1
  obtain ⟨p2, d1, d2⟩ := hf a s1 b t (by omega) h2
  exact ⟨p1.trans p2, by omega, by omega⟩

theorem PlainM.bindc {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {n1 n2 n : Nat} (hm : PlainM m n1)
    (hf : ∀ a, PlainM (f a) n2) (h : n1 + n2 ≤ n) : PlainM (m >>= f) n := (hm.bind hf).mono h

theorem PlainM.bind0 {α β : Type} {m : SolanaM α} {f : α → SolanaM β} (hm : PlainM m 0)
    (hf : ∀ a, PlainM (f a) 0) : PlainM (m >>= f) 0 := hm.bind hf

theorem StackStep.of_eq {s t : SvmState} (h : t.stackSp = s.stackSp) : StackStep s t 0 := by
  have e := congrArg UInt64.toNat h
  unfold StackStep
  omega

theorem StackStep.mono {s t : SvmState} {k k' : Nat} (h : StackStep s t k) (le : k ≤ k') : StackStep s t k' :=
  ⟨Nat.le_trans (Nat.sub_le_sub_left le _) h.1, h.2⟩

theorem PlainM.pure {α : Type} (a : α) : PlainM (Pure.pure a : SolanaM α) 0 := by
  intro _ _ _ _ h
  cases h
  exact ⟨Plain.refl _, StackStep.refl _ _⟩

theorem PlainM.ofPure {α : Type} {m : SolanaM α} (hp : PureM m) : PlainM m 0 :=
  fun s b t _ h => hp s b t h ▸ ⟨Plain.refl _, StackStep.refl _ _⟩

theorem PlainM.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α} {n : Nat} (ht : PlainM t n)
    (he : PlainM e n) : PlainM (if c then t else e) n := by
  intro s a s' hn h
  split at h
  · exact ht s a s' hn h
  · exact he s a s' hn h

theorem PlainM.fail {α : Type} (e : UInt64) : PlainM (SolanaM.fail (α := α) e) 0 :=
  fun _ _ _ _ h => nomatch h

theorem PlainM.store64 (p o v : UInt64) : PlainM (storeU64 p o v) 0 := by
  intro _ _ _ _ h
  cases h
  exact ⟨⟨_, _, rfl⟩, StackStep.refl _ _⟩

theorem PlainM.store32 (p o : UInt64) (v : UInt32) : PlainM (storeU32 p o v) 0 := by
  intro _ _ _ _ h
  cases h
  exact ⟨⟨_, _, rfl⟩, StackStep.refl _ _⟩

theorem PlainM.rawStore64 (p v : UInt64) : PlainM (rawStoreU64 p v) 0 := by
  intro _ _ _ _ h
  cases h
  exact ⟨⟨_, _, rfl⟩, StackStep.refl _ _⟩

theorem PlainM.mulDiv (a b d : UInt64) : PlainM (LeanSVM.Math.mulDiv64 a b d) 8 := by
  intro s q t hn h
  rcases mulDiv64_state_eq a b d q s t h with rfl | rfl
  · exact ⟨Plain.refl _, StackStep.refl _ _⟩
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 := u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)
    refine ⟨⟨_, _, rfl⟩, ?_, ?_⟩
    · change s.stackSp.toNat - 8 ≤ (s.stackSp - 8).toNat
      omega
    · change (s.stackSp - 8).toNat ≤ s.stackSp.toNat
      omega

private theorem u64_pred_toNat {n : UInt64} {k : Nat} (hn : n.toNat = k + 1) :
    (n == 0) = false ∧ (n - 1).toNat = k := by
  refine ⟨beq_eq_false_iff_ne.mpr fun h => ?_, ?_⟩
  · rw [h] at hn
    exact Nat.noConfusion hn
  · have e1 : (1 : UInt64).toNat = 1 := rfl
    have h1 := u64_sub_toNat_noWrap (a := n) (b := 1) (by omega)
    omega

theorem PlainM.zw (base : UInt64) : ∀ (k : Nat) (off n : UInt64), n.toNat = k → PlainM (zeroWords base off n) 0 := by
  intro k
  induction k with
  | zero =>
    intro off n hn
    have hz : n = 0 := UInt64.toNat_inj.mp hn
    subst hz
    rw [zeroWords]
    exact PlainM.pure _
  | succ k ih =>
    intro off n hn
    obtain ⟨hne, hsub⟩ := u64_pred_toNat hn
    rw [zeroWords]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte]
    exact PlainM.bind0 (PlainM.store64 _ _ _) fun _ => ih _ _ hsub

theorem PlainM.sysClock (p : UInt64) : PlainM (sysGetClock p) 0 := by
  intro s b t _ h
  unfold sysGetClock at h
  split at h
  · cases h
    exact ⟨Plain.refl _, StackStep.refl _ _⟩
  · split at h
    · cases h
    · cases h
      exact ⟨⟨_, _, rfl⟩, StackStep.refl _ _⟩

theorem PlainM.alloc (n : UInt64) : PlainM (stackAlloc n) ((n + 7 &&& 0xFFFFFFFFFFFFFFF8).toNat) := by
  intro s b t hn h
  cases h
  have h1 := u64_sub_toNat_noWrap (a := s.stackSp) (b := (n + 7 &&& 0xFFFFFFFFFFFFFFF8)) hn
  refine ⟨⟨_, _, rfl⟩, ?_, ?_⟩
  all_goals dsimp only
  all_goals omega

theorem PlainM.lamports (a : AccountView) : PlainM (AccountView.lamports a) 0 :=
  PlainM.ofPure (PureM.rawLoadU64 _)

theorem PlainM.setLamports (a : AccountView) (v : UInt64) : PlainM (AccountView.setLamports a v) 0 :=
  PlainM.rawStore64 _ _

macro "plain"  : tactic => `(tactic| repeat' (first
  | with_reducible exact PlainM.lamports _
  | with_reducible exact PlainM.setLamports _ _
  | with_reducible exact PlainM.ofPure (PureM.checkedAdd64 _ _)
  | with_reducible refine PlainM.bind0 ?_ (fun _ => ?_)
  | with_reducible refine PlainM.ite _ ?_ ?_
  | with_reducible exact PlainM.store64 _ _ _
  | with_reducible exact PlainM.store32 _ _ _
  | with_reducible exact PlainM.rawStore64 _ _
  | with_reducible exact PlainM.ofPure (PureM.loadU64 _ _)
  | with_reducible exact PlainM.ofPure (PureM.rawLoadU64 _)
  | with_reducible exact PlainM.ofPure (PureM.require _ _)
  | with_reducible exact PlainM.fail _
  | with_reducible exact PlainM.pure _))

theorem acc_pl (r c : UInt64) : PlainM (accruePvReceipt r c) 0 := by
  unfold accruePvReceipt
  plain

theorem com_pl (r b : UInt64) : PlainM (pvCommitExitQueue r b) 8 := by
  unfold pvCommitExitQueue
  refine PlainM.bindc (PlainM.ofPure (PureM.loadU64 _ _)) (n2 := 8) (fun p => ?_) (by omega)
  refine PlainM.ite _ (PlainM.ite _ (PlainM.mono (n := 0) (by plain) (Nat.zero_le _)) ?_)
    (PlainM.pure _ |>.mono (Nat.zero_le _))
  refine PlainM.bindc (PlainM.ofPure (PureM.loadU64 _ _)) (n2 := 8) (fun _ => ?_) (by omega)
  exact PlainM.bindc (PlainM.mulDiv _ _ _) (n2 := 0) (fun _ => by plain) (by omega)

theorem app_pl (r o : AccountView) (a b : UInt64) : PlainM (pvApplyWithdrawReceipt r o a b) 8 := by
  unfold pvApplyWithdrawReceipt
  refine PlainM.ite _ ?_ ?_
  · exact PlainM.bindc (PlainM.zw _ _ _ _ rfl) (n2 := 0) (fun _ => by plain) (by omega)
  · refine PlainM.bindc (PlainM.ofPure (PureM.loadU64 _ _)) (n2 := 8) (fun _ => ?_) (by omega)
    refine PlainM.bindc (PlainM.store64 _ _ _) (n2 := 8) (fun _ => ?_) (by omega)
    exact PlainM.bindc (PlainM.store64 _ _ _) (n2 := 8) (fun _ => com_pl _ _) (by omega)

theorem clk_pl : PlainM Percolator.OracleAdapter.getClockSlotAndTs 40 := by
  unfold Percolator.OracleAdapter.getClockSlotAndTs
  refine PlainM.bindc (PlainM.alloc 40) (n2 := 0) (fun _ => ?_) (by decide)
  exact PlainM.bindc (PlainM.sysClock _) (n2 := 0) (fun _ => by plain) (by omega)

private theorem u64_succ_lt8 {idx : UInt64} (h : idx < MAX_LEGS) : (idx + 1).toNat = idx.toNat + 1 := by
  have hlt : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_add, e1, Nat.mod_eq_of_lt (by omega)]

theorem scan_flat (fData mCtx curSlot : Ptr) (mode : UInt8) (s : SvmState) (acc idx : UInt64)
    (inact : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0) :
    scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode s = .ok acc s := by
  rw [scanPvPflPosPnlLoop]
  by_cases h : idx < MAX_LEGS
  · have hlt : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
    have h1 := u64_succ_lt8 h
    have ih := scan_flat fData mCtx curSlot mode s acc (idx + 1) (fun j hj hj8 => inact j (by omega) hj8)
    have z := inact idx (Nat.le_refl _) hlt
    simp only [h, ↓reduceDIte, loadU8, rawLoadU8, Bind.bind, SolanaM.bind, z, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    exact ih
  · simp only [h, ↓reduceDIte]
    rfl
termination_by 8 - idx.toNat
decreasing_by
  have _hlt : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
  have _hadd := u64_succ_lt8 h
  omega

theorem fresh_flat (vData mCtx curSlot : Ptr) (vaultPfl percProg : AccountView) (mode : UInt8) (s : SvmState)
    (k1 : readPubkey s (AccountView.keyPtr vaultPfl) = readPubkey s (vData + PvOff.vaultPortfolio))
    (k2 : readPubkey s (AccountView.ownerPtr vaultPfl) = readPubkey s (AccountView.keyPtr percProg))
    (k3 : s.readU64 (vaultPfl + ABI.accDataLenOffset) = PflOff.size)
    (k4 : s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO)
    (inact : ∀ j : UInt64, j.toNat < 8 →
      s.readU8 (AccountView.dataPtr vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0)
    (fit : (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital)).toNat +
      (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    loadFreshPvNav vData vaultPfl percProg mCtx curSlot mode s = .ok
      (s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm),
       s.readU64 (AccountView.dataPtr vaultPfl + PflOff.capital) +
        s.readU64 (AccountView.dataPtr vaultPfl + PflOff.totalLockedMm) + 0) s := by
  unfold loadFreshPvNav
  have sc := scan_flat (AccountView.dataPtr vaultPfl) mCtx curSlot mode s 0 0 (fun j _ hj => inact j hj)
  have k3' : (s.readU64 (vaultPfl + ABI.accDataLenOffset) == PflOff.size) = true := beq_iff_eq.mpr k3
  have k4' : (s.readU32 (AccountView.dataPtr vaultPfl + PflOff.magic) == MAGIC_PORTFOLIO) = true := beq_iff_eq.mpr k4
  svm_fwd using [fwd_of_eq sc]

theorem gate_zero (a : Accs) (w : SvmState)
    (fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    hwGate a 0 w = .ok () w := by
  unfold hwGate pvRequireExitGate
  have p : (((0 : UInt64) == 0 || w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0) ||
      decide (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) ≤
        (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
          w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)) / 5)) = true := by simp
  svm_fwd

theorem cpi_zero (a : Accs) (mk nm : UInt64) (w : SvmState)
    (fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    hwCpi a 0 mk nm w = .ok () w := by
  unfold hwCpi
  svm_fwd using [fwd_of_eq (gate_zero a w fit)]

theorem zw_ok (base : UInt64) : ∀ (k : Nat) (off n : UInt64) (s : SvmState), n.toNat = k →
    ∃ t, zeroWords base off n s = .ok () t := by
  intro k
  induction k with
  | zero =>
    intro off n s hn
    have hz : n = 0 := UInt64.toNat_inj.mp hn
    subst hz
    refine ⟨s, ?_⟩
    rw [zeroWords]
    rfl
  | succ k ih =>
    intro off n s hn
    obtain ⟨hne, hsub⟩ := u64_pred_toNat hn
    obtain ⟨t, ht⟩ := ih (off + 8) (n - 1) (s.writeU64 (base + off) 0) hsub
    refine ⟨t, ?_⟩
    rw [zeroWords]
    simp only [hne, Bool.false_eq_true, ↓reduceDIte, storeU64, rawStoreU64, Bind.bind, SolanaM.bind]
    exact ht

theorem zw_ex (base n : UInt64) (s : SvmState) (hv : base.toNat + n.toNat * 8 < 2 ^ 64) :
    ∃ t, zeroWords base 0 n s = .ok () t ∧ MemStackOr s t (fun x => inSpan base (n * 8) x) := by
  obtain ⟨t, ht⟩ := zw_ok base n.toNat 0 n s rfl
  refine ⟨t, ht, fun x hx => ?_⟩
  have o := (zeroWords_exact base 0 n s t (by simpa using hv) ht).2.2
  have h8 : (n * 8).toNat = n.toNat * 8 := by
    have e8 : (8 : UInt64).toNat = 8 := rfl
    rw [UInt64.toNat_mul, e8]
    exact Nat.mod_eq_of_lt (by omega)
  have hx' : ¬ (x.toNat < STACK_MEM_HI.toNat ∨ inSpan base (n * 8) x) := hx
  unfold inSpan at hx'
  rw [h8] at hx'
  have e0 : (0 : UInt64).toNat = 0 := rfl
  exact o x (by omega)

theorem fr32 {w t : SvmState} {W : Ptr → Prop} (hF : MemStackOr w t W) {a : Ptr} (v : UInt32)
    (hnw : a.toNat + 4 ≤ 2 ^ 64) (hsub : ∀ x, inSpan a 4 x → W x) : MemStackOr w (t.writeU32 a v) W :=
  (hF.trans (CpiBufAuto.memStackOr_writeU32 v hnw)).weaken fun x hx => hx.elim id (hsub x)

theorem fr64 {w t : SvmState} {W : Ptr → Prop} (hF : MemStackOr w t W) {a : Ptr} (v : UInt64)
    (hnw : a.toNat + 8 ≤ 2 ^ 64) (hsub : ∀ x, inSpan a 8 x → W x) : MemStackOr w (t.writeU64 a v) W :=
  (hF.trans (CpiBufAuto.memStackOr_writeU64 v hnw)).weaken fun x hx => hx.elim id (hsub x)

private theorem readU64_zero_of_span {s : SvmState} {p : Ptr} (hnw : p.toNat + 8 ≤ 2 ^ 64)
    (hz : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 8 → s.mem x = 0) : s.readU64 p = 0 := by
  have hk : ∀ k : UInt64, k.toNat < 8 → s.mem (p + k) = 0 := fun k hk => by
    have hpk := u64_add_toNat_noWrap (a := p) (b := k) (by omega)
    exact hz (p + k) (by omega) (by omega)
  unfold SvmState.readU64 SvmState.readU32
  simp only [u64_add_assoc, UInt64.reduceAdd]
  rw [hz p (Nat.le_refl _) (by omega), hk 1 (by decide), hk 2 (by decide), hk 3 (by decide),
    hk 4 (by decide), hk 5 (by decide), hk 6 (by decide), hk 7 (by decide)]
  decide

theorem apply_full_ext (receipt owner : AccountView) (burn : UInt64) (w : SvmState)
    (mR : CpiBufAuto.inAccMem (AccountView.dataPtr receipt) PvRecOff.size.toNat)
    (mHr : CpiBufAuto.inAccMem receipt 88) (mHo : CpiBufAuto.inAccMem owner 88)
    (d1 : spansDisjoint receipt 240 owner 88)
    (fit : (w.readU64 (owner + ABI.accLamportsOffset)).toNat +
      (w.readU64 (receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ u, pvApplyWithdrawReceipt receipt owner 0 burn w = .ok () u ∧
      MemStackOr w u (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) ∧
      u.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
      u.readU64 (owner + ABI.accLamportsOffset) =
        w.readU64 (owner + ABI.accLamportsOffset) + w.readU64 (receipt + ABI.accLamportsOffset) ∧
      u.readU64 (receipt + ABI.accLamportsOffset) = 0 ∧
      ∀ off : UInt64, 88 ≤ off.toNat → off.toNat + 8 ≤ 128 →
        u.readU64 (AccountView.dataPtr receipt + off) = 0 := by
  have ⟨hr1, hr2⟩ := mHr
  have ⟨ho1, ho2⟩ := mHo
  have ⟨mr1, mr2⟩ := mR
  unfold pvApplyWithdrawReceipt
  simp only [beq_self_eq_true, ↓reduceIte]
  have e152n : (PvRecOff.size >>> 3).toNat * 8 = 152 := by decide
  have eS : PvRecOff.size.toNat = 152 := rfl
  have hz : (AccountView.dataPtr receipt).toNat + (PvRecOff.size >>> 3).toNat * 8 < 2 ^ 64 := by omega
  obtain ⟨t1, h1⟩ := zw_ok (AccountView.dataPtr receipt) (PvRecOff.size >>> 3).toNat 0 (PvRecOff.size >>> 3) w rfl
  have zSpec := zeroWords_exact (AccountView.dataPtr receipt) 0 (PvRecOff.size >>> 3) w t1 (by simpa using hz) h1
  have f1 : MemStackOr w t1 (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) := fun x hx => by
    have h0 : (0 : UInt64).toNat = 0 := rfl
    simp only [stackOrRegion, not_or, Nat.not_lt, inSpan] at hx
    exact zSpec.2.2 x (by omega)
  have mMag := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.magic) (w := 4) (by decide)
  have hl := CpiBufAuto.inAccMem_hdr_lamports mHr
  have ho := CpiBufAuto.inAccMem_hdr_lamports mHo
  let t2 := t1.writeU32 (AccountView.dataPtr receipt + PvRecOff.magic) MAGIC_CLOSED
  have c2 := (fwd_storeU32 (AccountView.dataPtr receipt) PvRecOff.magic MAGIC_CLOSED t1 mMag.noWrap).run
  have f12 := CpiBufAuto.memStackOr_writeU32 (s := t1) MAGIC_CLOSED mMag.noWrap
  have f2 : MemStackOr w t2 (fun x => inSpan (AccountView.dataPtr receipt) PvRecOff.size x) :=
    fr32 f1 _ mMag.noWrap fun x hx => by
      simp only [inSpan, UInt64.toNat_add, PvRecOff.magic, PvRecOff.size, UInt64.reduceToNat] at hx ⊢
      omega
  have hL1 : t2.readU64 (receipt + ABI.accLamportsOffset) = w.readU64 (receipt + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f2 hl fun x hx hw => by
      simp only [inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
        PvRecOff.size, UInt64.reduceToNat] at hx hw
      omega
  have hL2 : t2.readU64 (owner + ABI.accLamportsOffset) = w.readU64 (owner + ABI.accLamportsOffset) :=
    CpiBufAuto.readU64_outside_writes f2 ho fun x hx hw => by
      simp only [spansDisjoint, inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset,
        ABI.accDataOffset, PvRecOff.size, UInt64.reduceToNat] at d1 hx hw
      omega
  let sumL := w.readU64 (owner + ABI.accLamportsOffset) + w.readU64 (receipt + ABI.accLamportsOffset)
  let t3 := t2.writeU64 (owner + ABI.accLamportsOffset) sumL
  let t4 := t3.writeU64 (receipt + ABI.accLamportsOffset) 0
  have c3 := (fwd_rawStoreU64 (owner + ABI.accLamportsOffset) sumL t2 ho.noWrap).run
  have c4 := (fwd_rawStoreU64 (receipt + ABI.accLamportsOffset) 0 t3 hl.noWrap).run
  have f23 := CpiBufAuto.memStackOr_writeU64 (s := t2) sumL ho.noWrap
  have f34 := CpiBufAuto.memStackOr_writeU64 (s := t3) 0 hl.noWrap
  have hRun : (zeroWords (AccountView.dataPtr receipt) 0 (PvRecOff.size >>> 3) >>= fun _ =>
      storeU32 (AccountView.dataPtr receipt) PvRecOff.magic MAGIC_CLOSED >>= fun _ =>
      AccountView.lamports receipt >>= fun recLam => AccountView.lamports owner >>= fun ownLam =>
      checkedAdd64 ownLam recLam >>= fun newOwnLam =>
      AccountView.setLamports owner newOwnLam >>= fun _ => AccountView.setLamports receipt 0) w = .ok () t4 := by
    have hAdd : checkedAdd64 (t2.readU64 (owner + ABI.accLamportsOffset))
        (t2.readU64 (receipt + ABI.accLamportsOffset)) t2 = .ok sumL t2 := by
      rw [hL2, hL1]
      exact checkedAdd64_succeeds _ _ t2 fit
    exact (bind_ok_iff ..).mpr ⟨(), t1, h1, (bind_ok_iff ..).mpr ⟨(), t2, c2,
      (bind_ok_iff ..).mpr ⟨_, t2, rfl, (bind_ok_iff ..).mpr ⟨_, t2, rfl,
        (bind_ok_iff ..).mpr ⟨sumL, t2, hAdd, (bind_ok_iff ..).mpr ⟨(), t3, c3, c4⟩⟩⟩⟩⟩⟩
  have fAll : MemStackOr w t4 (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) :=
    ((f2.trans f23).trans f34).weaken fun x hx => by
      simp only [inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
        PvRecOff.size, UInt64.reduceToNat] at hx ⊢
      omega
  have hMag : t4.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED :=
    (CpiBufAuto.readU32_outside_writes (f23.trans f34) mMag fun x hx hw => by
      simp only [spansDisjoint, inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset,
        ABI.accDataOffset, PvRecOff.magic, UInt64.reduceToNat] at d1 hx hw
      omega).trans (readU32_writeU32_same _ _ _)
  have hOwn : t4.readU64 (owner + ABI.accLamportsOffset) = sumL :=
    (CpiBufAuto.readU64_outside_writes f34 ho fun x hx hw => by
      simp only [spansDisjoint, inSpan, UInt64.toNat_add, ABI.accLamportsOffset, UInt64.reduceToNat] at d1 hx hw
      omega).trans (SvmState.readU64_writeU64_same _ _ _)
  refine ⟨t4, hRun, fAll, hMag, hOwn, SvmState.readU64_writeU64_same _ _ _, fun off hlo hhi => ?_⟩
  have mOff := CpiBufAuto.inAccMem_sub mR (off := off) (w := 8) (by omega)
  have aOff := CpiBufAuto.inAccMem.add_toNat mR (off := off) (by omega)
  have aDat := CpiBufAuto.inAccMem.add_toNat mHr (off := ABI.accDataOffset) (by decide)
  have eOff : (AccountView.dataPtr receipt + off).toNat = receipt.toNat + 88 + off.toNat := by
    rw [aOff]
    change (receipt + ABI.accDataOffset).toNat + off.toNat = _
    rw [aDat]
    rfl
  rw [CpiBufAuto.readU64_outside_writes (f12.trans (f23.trans f34)) mOff fun x hx hw => by
    unfold inSpan at hx
    rw [eOff] at hx
    simp only [spansDisjoint, inSpan, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset,
      ABI.accDataOffset, PvRecOff.magic, UInt64.reduceToNat] at d1 hx hw
    omega]
  have h0 : (0 : UInt64).toNat = 0 := rfl
  exact readU64_zero_of_span (by omega) fun x hx1 hx2 => zSpec.2.1 x (by omega) (by omega)

theorem apply_full (receipt owner : AccountView) (burn : UInt64) (w : SvmState)
    (mR : CpiBufAuto.inAccMem (AccountView.dataPtr receipt) PvRecOff.size.toNat)
    (mHr : CpiBufAuto.inAccMem receipt 88) (mHo : CpiBufAuto.inAccMem owner 88)
    (d1 : spansDisjoint receipt 240 owner 88)
    (fit : (w.readU64 (owner + ABI.accLamportsOffset)).toNat +
      (w.readU64 (receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64) :
    ∃ u, pvApplyWithdrawReceipt receipt owner 0 burn w = .ok () u ∧
      MemStackOr w u (fun x => inSpan receipt 240 x ∨ inSpan owner 88 x) ∧
      u.readU32 (AccountView.dataPtr receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
      u.readU64 (owner + ABI.accLamportsOffset) =
        w.readU64 (owner + ABI.accLamportsOffset) + w.readU64 (receipt + ABI.accLamportsOffset) ∧
      u.readU64 (receipt + ABI.accLamportsOffset) = 0 := by
  obtain ⟨u, h1, h2, h3, h4, h5, -⟩ := apply_full_ext receipt owner burn w mR mHr mHo d1 fit
  exact ⟨u, h1, h2, h3, h4, h5⟩

/-- Offsets of the receipt fields (all `u64`) inside its 152-byte data. -/
theorem rec_offs : PvRecOff.shares.toNat = 72 ∧ PvRecOff.pendingWithdrawShares.toNat = 88 ∧
    PvRecOff.withdrawUnlockSlot.toNat = 96 ∧ PvRecOff.withdrawRequestSlot.toNat = 112 ∧
    PvRecOff.exitCapPayout.toNat = 120 ∧ PvRecOff.minShares.toNat = 128 ∧ PvRecOff.size.toNat = 152 := by
  decide

private theorem inSpan_sub_base {r off len tot : UInt64} (mR : CpiBufAuto.inAccMem r tot.toNat)
    (h : off.toNat + len.toNat ≤ tot.toNat) : ∀ x, inSpan (r + off) len x → inSpan r tot x := by
  intro x hx
  have a := CpiBufAuto.inAccMem.add_toNat mR (off := off) (by omega)
  unfold inSpan at hx ⊢
  omega

theorem sub8 {r : Ptr} (mR : CpiBufAuto.inAccMem r 152) {off : UInt64} (h : off.toNat + 8 ≤ 152) :
    ∀ x, inSpan (r + off) 8 x → inSpan r 152 x :=
  inSpan_sub_base (len := 8) (tot := 152) mR h

theorem shares_avoid {r : Ptr} (mR : CpiBufAuto.inAccMem r 152) {off len : UInt64} (hlo : 80 ≤ off.toNat)
    (hhi : off.toNat + len.toNat ≤ 152) :
    CpiBufAuto.Avoids (r + PvRecOff.shares) 8 (fun x => inSpan (r + off) len x) := by
  intro x hx hw
  obtain ⟨o1, -⟩ := rec_offs
  have a := CpiBufAuto.inAccMem.add_toNat mR (off := off) (by omega)
  have b := CpiBufAuto.inAccMem.add_toNat mR (off := PvRecOff.shares) (by omega)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  unfold inSpan at hx hw
  omega

/-- Footprint of the receipt bookkeeping: the receipt (header and data) and the owner header. -/
def Wb2 (a : Accs) : Ptr → Prop := fun x => inSpan a.receipt 240 x ∨ inSpan a.owner 88 x

/-- Receipt and owner post-state of the bookkeeping: remaining shares, or the closed-receipt rent refund. -/
def RecFactsV (a : Accs) (burn curSh : UInt64) (w u : SvmState) : Prop :=
  (curSh - burn ≠ 0 → u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) = curSh - burn) ∧
  (curSh - burn = 0 → u.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
    u.readU64 (a.owner + ABI.accLamportsOffset) =
      w.readU64 (a.owner + ABI.accLamportsOffset) + w.readU64 (a.receipt + ABI.accLamportsOffset) ∧
    u.readU64 (a.receipt + ABI.accLamportsOffset) = 0)

private theorem dsub_aux {r : AccountView} (mHr : CpiBufAuto.inAccMem r 88) :
    ∀ x, inSpan (AccountView.dataPtr r) 152 x → inSpan r 240 x := by
  intro x hx
  have ad := CpiBufAuto.inAccMem.add_toNat mHr (off := ABI.accDataOffset) (by decide)
  simp only [inSpan, AccountView.dataPtr, ABI.accDataOffset, UInt64.reduceToNat] at ad hx ⊢
  omega

theorem accrue_ex (rData : Ptr) (cur : UInt64) (w : SvmState) (mR : CpiBufAuto.inAccMem rData 152) :
    ∃ u, accruePvReceipt rData cur w = .ok () u ∧ MemStackOr w u (fun x => inSpan rData 152 x) ∧
      u.stackSp = w.stackSp := by
  unfold accruePvReceipt
  refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_ld rfl ?_)))
  have h1 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.cumShareSlots) (w := 8) (by decide)
  have h2 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.lastAccrualSlot) (w := 8) (by decide)
  refine seq_u (Q := fun u => MemStackOr w u (fun x => inSpan rData 152 x) ∧ u.stackSp = w.stackSp)
    ⟨_, (fwd_storeU64 rData PvRecOff.cumShareSlots _ w h1.noWrap).run,
      fr64 (MemStackOr.refl w _) _ h1.noWrap (sub8 mR (by decide)), rfl⟩ fun t1 f1 => ?_
  exact ⟨_, (fwd_storeU64 rData PvRecOff.lastAccrualSlot cur t1 h2.noWrap).run,
    fr64 f1.1 _ h2.noWrap (sub8 mR (by decide)), f1.2⟩

/-- Footprint of the share burn: the receipt bookkeeping plus the vault `totalShares` word. -/
def Wb1 (a : Accs) : Ptr → Prop := fun x => Wb2 a x ∨ inSpan (AccountView.dataPtr a.vault + PvOff.totalShares) 8 x

/-- Footprint of the whole prefix before the Core CPI: share burn plus the pending-share word. -/
def Wall (a : Accs) : Ptr → Prop := fun x =>
  Wb1 a x ∨ inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x

/-- What the Core-payment stage may use about the state `u` reached just before `hwCpi`, relative to `w`. -/
structure PreCpi (a : Accs) (burn curSh tot : UInt64) (W : Ptr → Prop) (k : Nat) (w u : SvmState) : Prop where
  frame : MemStackOr w u W
  plain : Plain w u
  step : StackStep w u k
  tot : u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) = tot - burn
  rcf : RecFactsV a burn curSh w u

/-- Arithmetic closer for span avoidance goals over the vault account layout. -/
macro "avoid_tac" : tactic => `(tactic| (
  intro x hx hw
  simp only [inSpan, Wall, Wb1, Wb2, AccountView.dataPtr, UInt64.toNat_add, ABI.accLamportsOffset, ABI.accDataOffset,
    PflOff.capital, PflOff.totalLockedMm, PflOff.size, PortfolioHeader.capitalOff, PortfolioHeader.totalLockedMmOff,
    PvOff.size, PvOff.totalShares, PvOff.totalPendingShares, PvRecOff.size, UInt64.reduceToNat,
    CpiBufAuto.inAccMem, spansDisjoint, or_imp, forall_and] at *
  omega))

theorem dsub {r : AccountView} (mHr : CpiBufAuto.inAccMem r 88) :
    ∀ x, inSpan (AccountView.dataPtr r) 152 x → inSpan r 240 x :=
  dsub_aux mHr

theorem pvq_zero (r : Ptr) (b l c : UInt64) : pvQueuedPayout r 0 b l c = pure l := by
  unfold pvQueuedPayout
  simp

/-- Address-space facts about the accounts of the flat withdrawal. -/
structure Lay (a : Accs) (ix : LeanSVM.ByteSlice) : Prop where
  mI : CpiBufAuto.inAccMem ix.ptr 9
  mV : CpiBufAuto.inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat
  mR : CpiBufAuto.inAccMem (AccountView.dataPtr a.receipt) 152
  mHr : CpiBufAuto.inAccMem a.receipt 88
  mHo : CpiBufAuto.inAccMem a.owner 88
  mP : CpiBufAuto.inAccMem (AccountView.dataPtr a.vaultPfl) PflOff.size.toNat
  mHp : CpiBufAuto.inAccMem a.vaultPfl 88
  mHg : CpiBufAuto.inAccMem a.percProg 88
  d1 : spansDisjoint a.receipt 240 a.owner 88
  dRP : spansDisjoint a.receipt 240 (AccountView.dataPtr a.vaultPfl) PflOff.size
  dOP : spansDisjoint a.owner 88 (AccountView.dataPtr a.vaultPfl) PflOff.size
  dVR : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.receipt 240
  dVO : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.owner 88
  dVP : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size (AccountView.dataPtr a.vaultPfl) PflOff.size
  dIV : spansDisjoint ix.ptr 9 (AccountView.dataPtr a.vault) PvOff.size
  dVHp : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.vaultPfl 88
  dVHg : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.percProg 88

/-- The read-level hypotheses of the share-burn stage. -/
structure B1Hyp (a : Accs) (ix : LeanSVM.ByteSlice) (cap : UInt64) (w : SvmState) : Prop where
  hb : (decide (w.readU64 (ix.ptr + 1) > 0) &&
      decide (w.readU64 (ix.ptr + 1) ≤ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) &&
      decide (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) ≤
        w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) &&
      decide (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - w.readU64 (ix.ptr + 1) ≥
        DEAD_PV_SHARES)) = true
  hdel : w.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0
  fitL : w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) - w.readU64 (ix.ptr + 1) = 0 →
      (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
        (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64
  fit : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64

theorem seq_mulP {a b d : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit} {P : SvmState → Prop}
    (nz : d ≠ 0) (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8)
    (h : ∀ r t, Fr s t 8 → Plain s t → r.toNat = floorMulDiv a.toNat b.toNat d.toNat →
      ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (LeanSVM.Math.mulDiv64 a b d >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz bound room
  exact seq (Q := fun r t' => r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ Fr s t' 8 ∧ Plain s t')
    ⟨r, t, run, val, ⟨step, fun x hx => frame x fun h => hx (Or.inl h)⟩,
      (PlainM.mulDiv a b d s r t room.1 run).1⟩ fun r t' q => h r t' q.2.1 q.2.2 q.1

private theorem rd64_stk {s t : SvmState} (f : MemStackOr s t (fun _ => False)) {p : Ptr}
    (m : CpiBufAuto.inAccMem p 8) : t.readU64 p = s.readU64 p :=
  CpiBufAuto.readU64_outside_writes f m fun _ _ h => h

theorem leg_toNat {P : Ptr} (mP : CpiBufAuto.inAccMem P PflOff.size.toNat) {j : UInt64} (hj : j.toNat < 8) :
    (P + PflOff.headerSize + j * PflOff.legStride + LegOff.active).toNat = P.toNat + 144 + j.toNat * 104 := by
  obtain ⟨c1, c2⟩ := mP
  have eP : PflOff.size.toNat = 976 := rfl
  have hm : (j * PflOff.legStride).toNat = j.toNat * 104 := by
    rw [UInt64.toNat_mul, show PflOff.legStride.toNat = 104 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have s1 : (P + PflOff.headerSize).toNat = P.toNat + 144 := by
    rw [UInt64.toNat_add, show PflOff.headerSize.toNat = 144 from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have s2 : (P + PflOff.headerSize + j * PflOff.legStride).toNat = P.toNat + 144 + j.toNat * 104 := by
    rw [UInt64.toNat_add, s1, hm]
    exact Nat.mod_eq_of_lt (by omega)
  rw [UInt64.toNat_add, s2, show LegOff.active.toNat = 0 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

theorem leg_mem {P : Ptr} (mP : CpiBufAuto.inAccMem P PflOff.size.toNat) {j : UInt64} (hj : j.toNat < 8) :
    CpiBufAuto.inAccMem (P + PflOff.headerSize + j * PflOff.legStride + LegOff.active) 1 := by
  obtain ⟨c1, c2⟩ := mP
  have eP : PflOff.size.toNat = 976 := rfl
  unfold CpiBufAuto.inAccMem
  rw [leg_toNat ⟨c1, c2⟩ hj]
  omega

/-- The read-level hypotheses of the fresh-NAV scan on the flat vault portfolio. -/
structure FreshHyp (a : Accs) (s : SvmState) : Prop where
  k1 : readPubkey s (AccountView.keyPtr a.vaultPfl) =
    readPubkey s (AccountView.dataPtr a.vault + PvOff.vaultPortfolio)
  k2 : readPubkey s (AccountView.ownerPtr a.vaultPfl) = readPubkey s (AccountView.keyPtr a.percProg)
  k3 : s.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size
  k4 : s.readU32 (AccountView.dataPtr a.vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO
  flat : s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) = 0
  inact : ∀ j : UInt64, j.toNat < 8 →
    s.readU8 (AccountView.dataPtr a.vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0

private theorem FreshHyp.of_frame {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} {W : Ptr → Prop}
    (lay : Lay a ix) (f : MemStackOr s t W) (h : FreshHyp a s)
    (a1 : CpiBufAuto.Avoids (AccountView.keyPtr a.vaultPfl) 32 W)
    (a2 : CpiBufAuto.Avoids (AccountView.ownerPtr a.vaultPfl) 32 W)
    (a3 : CpiBufAuto.Avoids (AccountView.keyPtr a.percProg) 32 W)
    (a4 : CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.vaultPortfolio) 32 W)
    (a5 : CpiBufAuto.Avoids (a.vaultPfl + ABI.accDataLenOffset) 8 W)
    (a6 : CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.magic) 4 W)
    (a7 : CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) 8 W)
    (a8 : ∀ j : UInt64, j.toNat < 8 →
      CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.headerSize + j * PflOff.legStride + LegOff.active)
        1 W) : FreshHyp a t := by
  obtain ⟨k1, k2, k3, k4, flat, inact⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key lay.mHp) a1,
      CpiBufAuto.readPubkey_outside_writes f
        (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.vaultPortfolio) (w := 32) (by decide)) a4]
    exact k1
  · rw [CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_owner lay.mHp) a2,
      CpiBufAuto.readPubkey_outside_writes f (CpiBufAuto.inAccMem_hdr_key lay.mHg) a3]
    exact k2
  · rw [CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_dataLen lay.mHp) a5]
    exact k3
  · rw [CpiBufAuto.readU32_outside_writes f
      (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.magic) (w := 4) (by decide)) a6]
    exact k4
  · rw [CpiBufAuto.readU64_outside_writes f
      (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.totalIm) (w := 8) (by decide)) a7]
    exact flat
  · rw [CpiBufAuto.readU8_outside_writes f (leg_mem lay.mP hj) (a8 j hj)]
    exact inact j hj

theorem FreshHyp.stk {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : FreshHyp a s) : FreshHyp a t :=
  h.of_frame lay f (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h)

/-- A `u64` store to the stack keeps everything outside the stack. -/
theorem stk_store (t : SvmState) (p off v : UInt64) (h : (p + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :
    ∃ u, storeU64 p off v t = .ok () u ∧ MemStackOr t u (fun _ => False) ∧ u.stackSp = t.stackSp ∧ Plain t u :=
  have hh := UInt64.toNat_lt STACK_MEM_HI
  ⟨_, (fwd_storeU64 p off v t (by omega)).run, CpiBufAuto.stackOnly_writeU64 v h, rfl, ⟨_, _, rfl⟩⟩

/-- The free-plus-locked capital of the vault portfolio. -/
def capOf (a : Accs) (s : SvmState) : UInt64 :=
  s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital) +
    s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)

theorem capOf_stk {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) : capOf a t = capOf a s := by
  unfold capOf
  rw [rd64_stk f (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.capital) (w := 8) (by decide)),
    rd64_stk f (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide))]

theorem flat_count (a : Accs) (n : UInt64) (w : SvmState) (fh : FreshHyp a w) :
    pvDepositMktCount (AccountView.dataPtr a.vault) a.vaultPfl (n - 1) w = .ok (n - 11) w := by
  unfold pvDepositMktCount
  have hk : pubkeyEq (AccountView.keyPtr a.vaultPfl)
      (AccountView.dataPtr a.vault + PvOff.vaultPortfolio) w = .ok true w :=
    (pubkeyEq_ok_iff _ _ true w w).mpr ⟨by simp only [fh.k1, decide_true], rfl⟩
  have sub : n - 1 - 10 = n - 11 := UInt64.toBitVec_inj.mp (by
    simp [UInt64.toBitVec_sub, BitVec.sub_eq_add_neg, BitVec.add_assoc])
  simp [Bind.bind, SolanaM.bind, loadU64, rawLoadU64, AccountView.dataLen,
    SolanaM.pure, Pure.pure, hk, fh.k3, fh.flat, SolanaM.require, sub]

theorem vnums : PvOff.size.toNat = 304 ∧ PvOff.totalPendingShares.toNat = 296 ∧ PvOff.totalShares.toNat = 152 ∧
    PvOff.withdrawDelaySlots.toNat = 264 ∧ PvOff.vaultPortfolio.toNat = 72 ∧ PflOff.size.toNat = 976 ∧
    PflOff.capital.toNat = 88 ∧ PflOff.totalLockedMm.toNat = 16 ∧ PflOff.magic.toNat = 0 ∧
    PvRecOff.shares.toNat = 72 ∧ PvRecOff.lastDepositSlot.toNat = 80 ∧
    PvRecOff.pendingWithdrawShares.toNat = 88 := by
  decide

/-- Arithmetic closer for reads that avoid the pending-share store. -/
macro "avo" : tactic => `(tactic| (
  intro x hx hw
  simp only [inSpan, AccountView.dataPtr, AccountView.keyPtr, AccountView.ownerPtr, UInt64.toNat_add,
    ABI.accLamportsOffset, ABI.accDataOffset,
    ABI.accKeyOffset, ABI.accOwnerOffset, ABI.accDataLenOffset, UInt64.reduceToNat, CpiBufAuto.inAccMem,
    spansDisjoint] at *
  omega))

theorem FreshHyp.heap {a : Accs} {ix : LeanSVM.ByteSlice} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (h : FreshHyp a s) : FreshHyp a t := by
  have ⟨_, mV, _, _, _, mP, mHp, mHg, _, _, _, _, _, dVP, _, dVHp, dVHg⟩ := lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  refine h.of_frame lay f (by avo) (by avo) (by avo) (by avo) (by avo) (by avo) ?_ fun j hj => ?_
  · intro x hx hw
    have hp := mP.add_toNat (off := PflOff.totalIm) (by decide)
    have hv := mV.add_toNat (off := PvOff.totalPendingShares) (by decide)
    obtain ⟨p1, p2⟩ := mP
    obtain ⟨v1, v2⟩ := mV
    simp only [spansDisjoint, inSpan, hp, hv, PflOff.totalIm, PortfolioHeader.totalImOff,
      UInt64.reduceToNat] at dVP hx hw
    omega
  · intro x hx hw
    have lt := leg_toNat mP hj
    have hP := mP.2
    have hV := mV.2
    have e1 : (1 : UInt64).toNat = 1 := rfl
    unfold inSpan at hx hw
    rw [lt] at hx
    simp only [UInt64.toNat_add, UInt64.reduceToNat, spansDisjoint] at hw dVP
    omega

theorem seq_sub {a b err : UInt64} {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : b.toNat ≤ a.toNat) (k : ∃ u, f (a - b) s = .ok () u ∧ P u) :
    ∃ u, (checkedSub64 a b err >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = a - b ∧ t = s) ⟨_, s, checkedSub64_succeeds a b err s h, rfl, rfl⟩
    fun _ _ ht => ht.1 ▸ ht.2 ▸ k

/-- The read-level hypotheses of the lockup and pending-share bookkeeping stage. -/
structure NavHyp (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (w : SvmState) : Prop where
  fitU : (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot)).toNat +
    (w.readU64 (AccountView.dataPtr a.vault + PvOff.lockupSlots)).toNat < 2 ^ 64
  lock : decide (curSlot ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot) +
    w.readU64 (AccountView.dataPtr a.vault + PvOff.lockupSlots)) = true
  pre : (w.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalIm) == 0 ||
    decide (curSlot > w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.lastDepositSlot))) = true
  pend : (if w.readU64 (ix.ptr + 1) ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
    then w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
    else w.readU64 (ix.ptr + 1)).toNat ≤ (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares)).toNat

/-- The header facts of the eleven accounts, in the exact forms the forward executor consumes. -/
structure Header (n : UInt64) (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice)
    (progId : Ptr) (s : SvmState) : Prop where
  hp : Input.parseIxOnly input s = .ok (n, a.vault, ix, progId) s
  c1 : AccountView.nextCursor a.vault s = .ok a.receipt s
  c2 : AccountView.nextCursor a.receipt s = .ok a.owner s
  c3 : AccountView.nextCursor a.owner s = .ok a.destTok s
  c4 : AccountView.nextCursor a.destTok s = .ok a.dex s
  c5 : AccountView.nextCursor a.dex s = .ok a.vaultPfl s
  c6 : AccountView.nextCursor a.vaultPfl s = .ok a.vaultAuthPda s
  c7 : AccountView.nextCursor a.vaultAuthPda s = .ok a.mint s
  c8 : AccountView.nextCursor a.mint s = .ok a.dexVault s
  c9 : AccountView.nextCursor a.dexVault s = .ok a.tokProg s
  c10 : AccountView.nextCursor a.tokProg s = .ok a.percProg s
  g0 : (decide (n ≥ 11) && decide (ix.len ≥ 9)) = true
  g1 : (s.readU8 a.vault == ABI.nonDupMarker) = true
  g2 : (s.readU8 a.receipt == ABI.nonDupMarker) = true
  g3 : (s.readU8 a.owner == ABI.nonDupMarker) = true
  g4 : (s.readU8 a.destTok == ABI.nonDupMarker) = true
  g5 : (s.readU8 a.dex == ABI.nonDupMarker) = true
  g6 : (s.readU8 a.vaultPfl == ABI.nonDupMarker) = true
  g7 : (s.readU8 a.vaultAuthPda == ABI.nonDupMarker) = true
  g8 : (s.readU8 a.mint == ABI.nonDupMarker) = true
  g9 : (s.readU8 a.dexVault == ABI.nonDupMarker) = true
  g10 : (s.readU8 a.tokProg == ABI.nonDupMarker) = true
  g11 : (s.readU8 a.percProg == ABI.nonDupMarker) = true
  g12 : (s.readU8 (a.owner + ABI.accIsSignerOffset) != 0) = true
  g13 : (s.readU8 (a.vault + ABI.accIsWritableOffset) != 0) = true
  g14 : (s.readU8 (a.receipt + ABI.accIsWritableOffset) != 0) = true
  g15 : (s.readU8 (a.owner + ABI.accIsWritableOffset) != 0) = true
  g16 : (!decide (readPubkey s a.receipt.keyPtr = readPubkey s a.owner.keyPtr)) = true
  g17 : decide (readPubkey s a.vault.ownerPtr = readPubkey s progId) = true
  g18 : (s.readU64 (a.vault + ABI.accDataLenOffset) == PvOff.size) = true
  g19 : (s.readU32 (a.vault.dataPtr + PvOff.magic) == MAGIC_PVAULT) = true
  g20 : decide (readPubkey s a.percProg.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.percProg)) = true
  g21 : decide (readPubkey s a.dex.keyPtr = readPubkey s (a.vault.dataPtr + PvOff.dex)) = true
  g22 : (s.readU64 (a.tokProg.keyPtr + 0) == SPL_TOK_W0 && s.readU64 (a.tokProg.keyPtr + 8) == SPL_TOK_W1 &&
    s.readU64 (a.tokProg.keyPtr + 16) == SPL_TOK_W2 && s.readU64 (a.tokProg.keyPtr + 24) == SPL_TOK_W3) = true
  g23 : decide (readPubkey s a.receipt.ownerPtr = readPubkey s progId) = true
  g24 : (s.readU64 (a.receipt + ABI.accDataLenOffset) == PvRecOff.size) = true
  g25 : (s.readU32 (a.receipt.dataPtr + PvRecOff.magic) == MAGIC_PVREC) = true
  g26 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.vault) = readPubkey s a.vault.keyPtr) = true
  g27 : decide (readPubkey s (a.receipt.dataPtr + PvRecOff.owner) = readPubkey s a.owner.keyPtr) = true

abbrev Hdr := Header 11

theorem NavHyp.stk {a : Accs} {ix : LeanSVM.ByteSlice} {cs : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : NavHyp a ix cs s) : NavHyp a ix cs t := by
  obtain ⟨fitU, lock, pre, pend⟩ := h
  have e1 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.lastDepositSlot) (w := 8) (by decide))
  have e2 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.lockupSlots) (w := 8) (by decide))
  have e3 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.totalIm) (w := 8) (by decide))
  have e4 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have e5 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
  have e6 := rd64_stk f (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [e1, e2, e3, e4, e5, e6]
  · exact fitU
  · exact lock
  · exact pre
  · exact pend

/-- The exit-gate capital words of the vault portfolio survive the prefix footprint. -/
theorem fit_wall (a : Accs) (ix : LeanSVM.ByteSlice) (lay : Lay a ix) (s u : SvmState)
    (fr : MemStackOr s u (Wall a))
    (fit : (s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (s.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64) :
    (u.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.capital)).toNat +
      (u.readU64 (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
  obtain ⟨-, mV, mR, mHr, mHo, mP, -, -, d1, dRP, dOP, dVR, dVO, dVP, -⟩ := lay
  rw [CpiBufAuto.readU64_outside_writes fr (CpiBufAuto.inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide))
      (by avoid_tac),
    CpiBufAuto.readU64_outside_writes fr (CpiBufAuto.inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide))
      (by avoid_tac)]
  exact fit

end Percolator.Verify.TypedVaultWithdrawExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawExists."
