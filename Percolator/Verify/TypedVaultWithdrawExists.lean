import Percolator.Verify.TypedVaultAmmExit
import Percolator.Verify.TypedReduceOnlyForward
import Percolator.Verify.TypedReduceOnlyForwardStep
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Token2022Specs
/-!
Constructive forward execution of the compiled `PercolatorVault.handleWithdrawVault` on the clean flat-vault
regime: `n = 11` (no trailing markets), all eight legs of `vaultPfl` inactive, `withdrawDelaySlots = 0`, and a
zero payout (`cap = 0` or `floor (burn * cap / totalShares) = 0`), so no Core `WithdrawCollateral` CPI is made
and `pvRequireExitGate` is trivially satisfied.

The handler is split into transparent stage definitions (`hwPre`, `hwNav`, `hwN2`, `hwB1`, `hwB1b`, `hwB2`,
`hwCpi`, `hwGate`) with `handle_split : handleWithdrawVault = hwPre` (`rfl`).  The 60-bind prefix is run by the
forward executor, the tail by explicit stage lemmas that thread a stack-or-footprint frame (`MemStackOr`).
The `payout > 0` branch (`hwCpi` with the PDA-signed `cpiVaultTransfer7`) is NOT covered here.
-/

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

/-- A `u64` store inside the receipt data keeps the receipt footprint. -/
theorem st64r {w t : SvmState} {r : Ptr} (mR : CpiBufAuto.inAccMem r 152)
    (hF : MemStackOr w t (fun x => inSpan r 152 x))
    (off : UInt64) (v : UInt64) (h : off.toNat + 8 ≤ 152) :
    ∃ u, storeU64 r off v t = .ok () u ∧ MemStackOr w u (fun x => inSpan r 152 x) :=
  have hm := CpiBufAuto.inAccMem_sub mR (off := off) (w := 8) h
  ⟨_, (fwd_storeU64 r off v t hm.noWrap).run, fr64 hF _ hm.noWrap (sub8 mR h)⟩

theorem sub8q {r : Ptr} (mR : CpiBufAuto.inAccMem r 152) {off : UInt64} (h1 : 88 ≤ off.toNat)
    (h2 : off.toNat + 8 ≤ 128) : ∀ x, inSpan (r + off) 8 x → inSpan (r + 88) 40 x := by
  intro x hx
  have a := CpiBufAuto.inAccMem.add_toNat mR (off := off) (by omega)
  have b := CpiBufAuto.inAccMem.add_toNat mR (off := 88) (by decide)
  have e8 : (8 : UInt64).toNat = 8 := rfl
  have e40 : (40 : UInt64).toNat = 40 := rfl
  have e88 : (88 : UInt64).toNat = 88 := rfl
  unfold inSpan at hx ⊢
  omega

/-- A `u64` store into receipt bytes 88..128 keeps that footprint. -/
theorem st64q {w t : SvmState} {r : Ptr} (mR : CpiBufAuto.inAccMem r 152)
    (hF : MemStackOr w t (fun x => inSpan (r + 88) 40 x)) (off v : UInt64) (h1 : 88 ≤ off.toNat)
    (h2 : off.toNat + 8 ≤ 128) :
    ∃ u, storeU64 r off v t = .ok () u ∧ MemStackOr w u (fun x => inSpan (r + 88) 40 x) :=
  have hm := CpiBufAuto.inAccMem_sub mR (off := off) (w := 8) (by omega)
  ⟨_, (fwd_storeU64 r off v t hm.noWrap).run, fr64 hF _ hm.noWrap (sub8q mR h1 h2)⟩

private theorem seq_st64q {w t : SvmState} {r : Ptr} {K : SolanaM Unit} {P : SvmState → Prop}
    (mR : CpiBufAuto.inAccMem r 152) (hF : MemStackOr w t (fun x => inSpan (r + 88) 40 x))
    (off v : UInt64) (h1 : 88 ≤ off.toNat) (h2 : off.toNat + 8 ≤ 128)
    (hk : ∀ u, MemStackOr w u (fun x => inSpan (r + 88) 40 x) → ∃ v', K u = .ok () v' ∧ P v') :
    ∃ v', (storeU64 r off v >>= fun _ => K) t = .ok () v' ∧ P v' :=
  seq_u (st64q mR hF off v h1 h2) hk

theorem commit_ex (rData : Ptr) (burn : UInt64) (w : SvmState) (mR : CpiBufAuto.inAccMem rData 152)
    (room : StackRoom w 8) :
    ∃ u, pvCommitExitQueue rData burn w = .ok () u ∧ MemStackOr w u (fun x => inSpan (rData + 88) 40 x) := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rec_offs
  unfold pvCommitExitQueue
  refine seq_ld rfl ?_
  by_cases h0 : (w.readU64 (rData + PvRecOff.pendingWithdrawShares)) > 0
  · simp only [h0, ↓reduceIte]
    by_cases h1 : burn ≥ w.readU64 (rData + PvRecOff.pendingWithdrawShares)
    · simp only [h1, ↓reduceIte]
      refine seq_st64q mR (MemStackOr.refl w _) _ 0 (by omega) (by omega) fun _ f1 => ?_
      refine seq_st64q mR f1 _ 0 (by omega) (by omega) fun _ f2 => ?_
      refine seq_st64q mR f2 _ 0 (by omega) (by omega) fun _ f3 => ?_
      exact st64q mR f3 _ 0 (by omega) (by omega)
    · simp only [h1, ↓reduceIte]
      refine seq_ld rfl ?_
      have nz : w.readU64 (rData + PvRecOff.pendingWithdrawShares) ≠ 0 := by
        intro h
        rw [h] at h0
        exact absurd h0 (by decide)
      have le : burn.toNat ≤ (w.readU64 (rData + PvRecOff.pendingWithdrawShares)).toNat :=
        Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h1))
      refine seq_mul nz (Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) (UInt64.toNat_lt _)) room
        fun r t fr _ => ?_
      refine seq_st64q mR (fr.2.weaken fun _ h => h.elim) _ _ (by omega) (by omega) fun _ f1 => ?_
      exact st64q mR f1 _ _ (by omega) (by omega)
  · simp only [h0, ↓reduceIte]
    exact ⟨w, rfl, MemStackOr.refl _ _⟩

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

private theorem stackRoom_of_sp {s t : SvmState} {k : Nat} (h : t.stackSp = s.stackSp) (r : StackRoom s k) :
    StackRoom t k := by
  unfold StackRoom at r ⊢
  rw [h]
  exact r

theorem apply_partial (receipt owner : AccountView) (rem burn : UInt64) (w : SvmState) (hr : rem ≠ 0)
    (mR : CpiBufAuto.inAccMem (AccountView.dataPtr receipt) 152) (room : StackRoom w 8) :
    ∃ u, pvApplyWithdrawReceipt receipt owner rem burn w = .ok () u ∧
      MemStackOr w u (fun x => inSpan (AccountView.dataPtr receipt) 152 x) ∧
      u.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = rem := by
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := rec_offs
  unfold pvApplyWithdrawReceipt
  have hb : (rem == 0) = false := beq_eq_false_iff_ne.mpr hr
  simp only [hb, Bool.false_eq_true, ↓reduceIte]
  refine seq_ld rfl ?_
  have hm1 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by omega)
  have hm2 := CpiBufAuto.inAccMem_sub mR (off := PvRecOff.minShares) (w := 8) (by omega)
  have c1 := fwd_storeU64 (AccountView.dataPtr receipt) PvRecOff.shares rem w hm1.noWrap
  refine seq_u (Q := fun u => MemStackOr w u (fun x => inSpan (AccountView.dataPtr receipt) 152 x) ∧
    u.stackSp = w.stackSp ∧ u.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = rem)
    ⟨_, c1.run, fr64 (MemStackOr.refl w _) _ hm1.noWrap (sub8 mR (by omega)), rfl,
      SvmState.readU64_writeU64_same _ _ _⟩ fun t1 f1 => ?_
  have c2 := fwd_storeU64 (AccountView.dataPtr receipt) PvRecOff.minShares
    (if w.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) ≤ rem then
      w.readU64 (AccountView.dataPtr receipt + PvRecOff.minShares) else rem) t1 hm2.noWrap
  refine seq_u (Q := fun u => MemStackOr w u (fun x => inSpan (AccountView.dataPtr receipt) 152 x) ∧
    u.stackSp = w.stackSp ∧ u.readU64 (AccountView.dataPtr receipt + PvRecOff.shares) = rem)
    ⟨_, c2.run, fr64 f1.1 _ hm2.noWrap (sub8 mR (by omega)), f1.2.1, ?_⟩ fun t2 f2 => ?_
  · rw [CpiBufAuto.readU64_outside_writes (CpiBufAuto.memStackOr_writeU64 _ hm2.noWrap) hm1
      (shares_avoid mR (off := PvRecOff.minShares) (len := 8) (by decide) (by decide))]
    exact f1.2.2
  obtain ⟨u, hu, fu⟩ := commit_ex (AccountView.dataPtr receipt) burn t2 mR (stackRoom_of_sp f2.2.1 room)
  refine ⟨u, hu, (f2.1.trans fu).weaken fun x h => h.elim id (inSpan_sub_base (len := 40) (tot := 152) mR
    (by decide) x), ?_⟩
  rw [CpiBufAuto.readU64_outside_writes fu hm1 (shares_avoid mR (off := 88) (len := 40) (by decide) (by decide))]
  exact f2.2.2

/-- Footprint of the receipt bookkeeping: the receipt (header and data) and the owner header. -/
def Wb2 (a : Accs) : Ptr → Prop := fun x => inSpan a.receipt 240 x ∨ inSpan a.owner 88 x

/-- Receipt and owner post-state of the bookkeeping: remaining shares, or the closed-receipt rent refund. -/
def RecFactsV (a : Accs) (burn curSh : UInt64) (w u : SvmState) : Prop :=
  (curSh - burn ≠ 0 → u.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares) = curSh - burn) ∧
  (curSh - burn = 0 → u.readU32 (AccountView.dataPtr a.receipt + PvRecOff.magic) = MAGIC_CLOSED ∧
    u.readU64 (a.owner + ABI.accLamportsOffset) =
      w.readU64 (a.owner + ABI.accLamportsOffset) + w.readU64 (a.receipt + ABI.accLamportsOffset) ∧
    u.readU64 (a.receipt + ABI.accLamportsOffset) = 0)

private theorem RecFactsV.map_reads {a : Accs} {b1 b2 c1 c2 : UInt64} {s w u : SvmState}
    (hb : b2 = b1) (hc : c2 = c1)
    (ho : w.readU64 (a.owner + ABI.accLamportsOffset) = s.readU64 (a.owner + ABI.accLamportsOffset))
    (hr : w.readU64 (a.receipt + ABI.accLamportsOffset) = s.readU64 (a.receipt + ABI.accLamportsOffset))
    (rf : RecFactsV a b2 c2 w u) : RecFactsV a b1 c1 s u := by
  subst hb
  subst hc
  unfold RecFactsV at rf ⊢
  rw [ho, hr] at rf
  exact rf

private theorem dsub_aux {r : AccountView} (mHr : CpiBufAuto.inAccMem r 88) :
    ∀ x, inSpan (AccountView.dataPtr r) 152 x → inSpan r 240 x := by
  intro x hx
  have ad := CpiBufAuto.inAccMem.add_toNat mHr (off := ABI.accDataOffset) (by decide)
  simp only [inSpan, AccountView.dataPtr, ABI.accDataOffset, UInt64.reduceToNat] at ad hx ⊢
  omega

theorem b2_gen (a : Accs) (burn curSh payout mk nm : UInt64) (w : SvmState) {P : SvmState → Prop}
    (mR : CpiBufAuto.inAccMem (AccountView.dataPtr a.receipt) 152)
    (mHr : CpiBufAuto.inAccMem a.receipt 88) (mHo : CpiBufAuto.inAccMem a.owner 88)
    (d1 : spansDisjoint a.receipt 240 a.owner 88) (room : StackRoom w 8)
    (fitL : curSh - burn = 0 → (w.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
      (w.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (T : ∀ u, MemStackOr w u (Wb2 a) → RecFactsV a burn curSh w u → Plain w u → StackStep w u 8 →
      ∃ v, hwCpi a payout mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB2 a burn curSh payout mk nm w = .ok () v ∧ P v := by
  unfold hwB2
  by_cases hr : curSh - burn = 0
  · rw [hr]
    obtain ⟨u, hu, fu, k1, k2, k3⟩ := apply_full a.receipt a.owner burn w mR mHr mHo d1 (fitL hr)
    obtain ⟨pl, st⟩ := app_pl a.receipt a.owner 0 burn w () u room.1 hu
    obtain ⟨v, hv, pv⟩ := T u fu ⟨fun h => absurd hr h, fun _ => ⟨k1, k2, k3⟩⟩ pl st
    exact ⟨v, (bind_ok_iff ..).mpr ⟨(), u, hu, hv⟩, pv⟩
  · obtain ⟨u, hu, fu, ksh⟩ := apply_partial a.receipt a.owner (curSh - burn) burn w hr mR room
    obtain ⟨pl, st⟩ := app_pl a.receipt a.owner (curSh - burn) burn w () u room.1 hu
    obtain ⟨v, hv, pv⟩ := T u (fu.weaken fun x hx => Or.inl (dsub_aux mHr x hx))
      ⟨fun _ => ksh, fun h => absurd h hr⟩ pl st
    exact ⟨v, (bind_ok_iff ..).mpr ⟨(), u, hu, hv⟩, pv⟩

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

theorem b1b_gen (a : Accs) (curSlot burnSh curSh totSh live mk nm : UInt64) (s0 w : SvmState) {kF : Nat}
    {P : SvmState → Prop} (hF : MemStackOr s0 w (fun _ => False)) (pF : Plain s0 w) (sF : StackStep s0 w kF)
    (room : StackRoom w 100)
    (mV : CpiBufAuto.inAccMem (AccountView.dataPtr a.vault) PvOff.size.toNat)
    (mR : CpiBufAuto.inAccMem (AccountView.dataPtr a.receipt) 152)
    (mHr : CpiBufAuto.inAccMem a.receipt 88) (mHo : CpiBufAuto.inAccMem a.owner 88)
    (d1 : spansDisjoint a.receipt 240 a.owner 88)
    (dVR : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.receipt 240)
    (dVO : spansDisjoint (AccountView.dataPtr a.vault) PvOff.size a.owner 88)
    (hdel : s0.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) = 0)
    (fitL : curSh - burnSh = 0 → (s0.readU64 (a.owner + ABI.accLamportsOffset)).toNat +
      (s0.readU64 (a.receipt + ABI.accLamportsOffset)).toNat < 2 ^ 64)
    (T : ∀ u, PreCpi a burnSh curSh totSh (Wb1 a) (kF + 8) s0 u →
      ∃ v, hwCpi a live mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB1b a curSlot burnSh curSh totSh live mk nm w = .ok () v ∧ P v := by
  unfold hwB1b
  have md := CpiBufAuto.inAccMem_sub mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide)
  have ed := CpiBufAuto.readU64_outside_writes hF md (fun x _ h => h)
  refine seq_ld rfl ?_
  rw [ed, hdel, pvq_zero]
  refine seq_pure ?_
  obtain ⟨t1, h1, f1, s1⟩ := accrue_ex (AccountView.dataPtr a.receipt) curSlot w mR
  refine seq_u (Q := fun t => MemStackOr w t (fun x => inSpan (AccountView.dataPtr a.receipt) 152 x) ∧
    t.stackSp = w.stackSp ∧ Plain w t)
    ⟨t1, h1, f1, s1, (acc_pl _ _ w () t1 (Nat.zero_le _) h1).1⟩ fun t1 f1 => ?_
  have mt := CpiBufAuto.inAccMem_sub mV (off := PvOff.totalShares) (w := 8) (by decide)
  refine seq_u (Q := fun t => MemStackOr w t (fun x => inSpan (AccountView.dataPtr a.receipt) 152 x ∨
    inSpan (AccountView.dataPtr a.vault + PvOff.totalShares) 8 x) ∧ t.stackSp = w.stackSp ∧
    t.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) = totSh - burnSh ∧ Plain w t)
    ⟨_, (fwd_storeU64 (AccountView.dataPtr a.vault) PvOff.totalShares (totSh - burnSh) t1 mt.noWrap).run,
      (f1.1.trans (CpiBufAuto.memStackOr_writeU64 _ mt.noWrap)).weaken fun _ hx => hx.elim Or.inl Or.inr,
      f1.2.1, SvmState.readU64_writeU64_same _ _ _, f1.2.2.trans ⟨_, _, rfl⟩⟩ fun t2 f2 => ?_
  have fr2 : MemStackOr s0 t2 (fun x => inSpan (AccountView.dataPtr a.receipt) 152 x ∨
      inSpan (AccountView.dataPtr a.vault + PvOff.totalShares) 8 x) :=
    (hF.trans f2.1).weaken fun _ hx => hx.elim False.elim id
  have e1 := CpiBufAuto.readU64_outside_writes fr2 (CpiBufAuto.inAccMem_hdr_lamports mHo) (by avoid_tac)
  have e2 := CpiBufAuto.readU64_outside_writes fr2 (CpiBufAuto.inAccMem_hdr_lamports mHr) (by avoid_tac)
  refine b2_gen a burnSh curSh live mk nm t2 mR mHr mHo d1 ((stackRoom_of_sp f2.2.1 room).mono (by omega))
    (fun h => by
      rw [e1, e2]
      exact fitL h) fun u fu rf pl st => ?_
  refine T u ⟨(fr2.trans fu).weaken fun x hx => hx.elim (fun h => h.elim (fun h => Or.inl (Or.inl (dsub mHr x h)))
    Or.inr) Or.inl, pF.trans (f2.2.2.2.trans pl), (sF.trans (StackStep.of_eq f2.2.1)).trans st, ?_,
    rf.map_reads rfl rfl e1 e2⟩
  rw [CpiBufAuto.readU64_outside_writes fu mt (by avoid_tac)]
  exact f2.2.2.1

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

theorem b1_gen (a : Accs) (ix : LeanSVM.ByteSlice) (curSlot cap mk nm : UInt64) (w : SvmState)
    {P : SvmState → Prop} (room : StackRoom w 108) (lay : Lay a ix) (h : B1Hyp a ix cap w)
    (T : ∀ r u, r.toNat = floorMulDiv (w.readU64 (ix.ptr + 1)).toNat cap.toNat
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpi a (w.readU64 (ix.ptr + 1)) (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wb1 a) 16 w u →
      ∃ v, hwCpi a r mk nm u = .ok () v ∧ P v) :
    ∃ v, hwB1 a ix curSlot cap mk nm w = .ok () v ∧ P v := by
  obtain ⟨-, mV, mR, mHr, mHo, mP, -, -, d1, dRP, dOP, dVR, dVO, dVP, -⟩ := lay
  obtain ⟨hb, hdel, fitL, fit⟩ := h
  unfold hwB1
  refine seq_ld rfl (seq_ld rfl (seq_ld rfl (seq_req hb ?_)))
  have hb' := hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hb'
  have hz0 : (0 : UInt64) < w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) :=
    UInt64.lt_of_lt_of_le h1 (UInt64.le_trans h2 h3)
  have z := MemStackOr.refl w (fun _ => False)
  by_cases hc : (cap == 0) = true
  · have hc0 : cap = 0 := beq_iff_eq.mp hc
    simp only [hc, ↓reduceIte]
    refine seq_pure ?_
    refine b1b_gen a curSlot _ _ _ 0 mk nm w w z (Plain.refl w) (StackStep.refl w 0) (room.mono (by omega))
      mV mR mHr mHo d1 dVR dVO hdel fitL fun u pc => ?_
    refine T 0 u ?_ ⟨pc.frame, pc.plain, pc.step.mono (by omega), pc.tot, pc.rcf⟩
    subst hc0
    have e0 : (0 : UInt64).toNat = 0 := rfl
    simp only [floorMulDiv, e0, Nat.mul_zero, Nat.zero_div]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have nz : w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) ≠ 0 := fun h => by
      rw [h] at hz0
      exact absurd hz0 (by decide)
    have le : (w.readU64 (ix.ptr + 1)).toNat ≤ (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat :=
      UInt64.le_iff_toNat_le.mp (UInt64.le_trans h2 h3)
    refine seq_mulP nz (Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ le) (UInt64.toNat_lt _))
      (room.mono (by omega)) fun r t fr pl hr => ?_
    have rm : StackRoom t 100 := fr.1.room_after (room.mono (by omega))
    refine b1b_gen a curSlot _ _ _ r mk nm w t fr.2 pl fr.1 rm mV mR mHr mHo d1 dVR dVO hdel fitL fun u pc => ?_
    exact T r u hr ⟨pc.frame, pc.plain, pc.step, pc.tot, pc.rcf⟩
private theorem rd64_stk {s t : SvmState} (f : MemStackOr s t (fun _ => False)) {p : Ptr}
    (m : CpiBufAuto.inAccMem p 8) : t.readU64 p = s.readU64 p :=
  CpiBufAuto.readU64_outside_writes f m fun _ _ h => h

private theorem B1Hyp.of_frame {a : Accs} {ix : LeanSVM.ByteSlice} {cap : UInt64} {s t : SvmState} {W : Ptr → Prop}
    (lay : Lay a ix) (f : MemStackOr s t W) (h : B1Hyp a ix cap s)
    (a1 : CpiBufAuto.Avoids (ix.ptr + 1) 8 W)
    (a2 : CpiBufAuto.Avoids (AccountView.dataPtr a.receipt + PvRecOff.shares) 8 W)
    (a3 : CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.totalShares) 8 W)
    (a4 : CpiBufAuto.Avoids (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) 8 W)
    (a5 : CpiBufAuto.Avoids (a.owner + ABI.accLamportsOffset) 8 W)
    (a6 : CpiBufAuto.Avoids (a.receipt + ABI.accLamportsOffset) 8 W)
    (a7 : CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.capital) 8 W)
    (a8 : CpiBufAuto.Avoids (AccountView.dataPtr a.vaultPfl + PflOff.totalLockedMm) 8 W) : B1Hyp a ix cap t := by
  obtain ⟨hb, hdel, fitL, fit⟩ := h
  have e1 := CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_sub lay.mI (off := 1) (w := 8) (by decide)) a1
  have e2 := CpiBufAuto.readU64_outside_writes f
    (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.shares) (w := 8) (by decide)) a2
  have e3 := CpiBufAuto.readU64_outside_writes f
    (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide)) a3
  have e4 := CpiBufAuto.readU64_outside_writes f
    (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.withdrawDelaySlots) (w := 8) (by decide)) a4
  have e5 := CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHo) a5
  have e6 := CpiBufAuto.readU64_outside_writes f (CpiBufAuto.inAccMem_hdr_lamports lay.mHr) a6
  have e7 := CpiBufAuto.readU64_outside_writes f
    (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.capital) (w := 8) (by decide)) a7
  have e8 := CpiBufAuto.readU64_outside_writes f
    (CpiBufAuto.inAccMem_sub lay.mP (off := PflOff.totalLockedMm) (w := 8) (by decide)) a8
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [e1, e2, e3, e4, e5, e6, e7, e8]
  · exact hb
  · exact hdel
  · exact fitL
  · exact fit

theorem B1Hyp.stk {a : Accs} {ix : LeanSVM.ByteSlice} {cap : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun _ => False)) (h : B1Hyp a ix cap s) : B1Hyp a ix cap t :=
  h.of_frame lay f (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h)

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

private theorem seq_alloc24_init (w : SvmState) (v0 v1 v2 : UInt64) {K : Ptr → SolanaM Unit} {P : SvmState → Prop}
    (room : StackRoom w 24)
    (hk : ∀ t, MemStackOr w t (fun _ => False) → t.stackSp = w.stackSp - 24 → Plain w t →
      StackStep w t 24 → ∃ v, K (w.stackSp - 24) t = .ok () v ∧ P v) :
    ∃ v, (stackAlloc 24 >>= fun mCtx => storeU64 mCtx 0 v0 >>= fun _ => storeU64 mCtx 8 v1 >>= fun _ =>
      storeU64 mCtx 16 v2 >>= fun _ => K mCtx) w = .ok () v ∧ P v := by
  have hh := UInt64.toNat_lt STACK_MEM_HI
  have e24 : (24 : UInt64).toNat = 24 := rfl
  have rm1 := room.1
  have rm2 := room.2
  have s24 : (w.stackSp - 24).toNat = w.stackSp.toNat - 24 :=
    u64_sub_toNat_noWrap (a := w.stackSp) (b := 24) (by omega)
  have ad : ∀ o : UInt64, o.toNat + 8 ≤ 24 → ((w.stackSp - 24) + o).toNat + 8 ≤ STACK_MEM_HI.toNat := by
    intro o ho
    rw [UInt64.toNat_add, s24, Nat.mod_eq_of_lt (by omega)]
    omega
  refine seq (Q := fun r t => r = w.stackSp - 24 ∧ MemStackOr w t (fun _ => False) ∧
    t.stackSp = w.stackSp - 24 ∧ Plain w t) ⟨_, _, rfl, rfl, fun _ _ => rfl, rfl, ⟨_, _, rfl⟩⟩ fun _ t0 q => ?_
  obtain ⟨rfl, f0, s0, p0⟩ := q
  obtain ⟨t1, r1, f1, s1, p1⟩ := stk_store t0 (w.stackSp - 24) 0 v0 (ad 0 (by decide))
  refine seq_u (Q := fun t => MemStackOr w t (fun _ => False) ∧ t.stackSp = w.stackSp - 24 ∧ Plain w t)
    ⟨t1, r1, f0.trans_same f1, s1.trans s0, p0.trans p1⟩ fun t1 q1 => ?_
  obtain ⟨t2, r2, f2, s2, p2⟩ := stk_store t1 (w.stackSp - 24) 8 v1 (ad 8 (by decide))
  refine seq_u (Q := fun t => MemStackOr w t (fun _ => False) ∧ t.stackSp = w.stackSp - 24 ∧ Plain w t)
    ⟨t2, r2, q1.1.trans_same f2, s2.trans q1.2.1, q1.2.2.trans p2⟩ fun t2 q2 => ?_
  obtain ⟨t3, r3, f3, s3, p3⟩ := stk_store t2 (w.stackSp - 24) 16 v2 (ad 16 (by decide))
  refine seq_u (Q := fun t => MemStackOr w t (fun _ => False) ∧ t.stackSp = w.stackSp - 24 ∧ Plain w t)
    ⟨t3, r3, q2.1.trans_same f3, s3.trans q2.2.1, q2.2.2.trans p3⟩ fun t3 q3 => ?_
  have sw : StackStep w t3 24 := by
    unfold StackStep
    rw [q3.2.1, s24]
    omega
  exact hk t3 q3.1 q3.2.1 q3.2.2 sw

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

theorem n2_gen (a : Accs) (n : UInt64) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (w : SvmState)
    {P : SvmState → Prop} (hn : ¬ (n - 11 > 0)) (room : StackRoom w 132) (lay : Lay a ix) (fh : FreshHyp a w)
    (h : B1Hyp a ix (capOf a w) w)
    (T : ∀ r u, r.toNat = floorMulDiv (w.readU64 (ix.ptr + 1)).toNat (capOf a w).toNat
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpi a (w.readU64 (ix.ptr + 1)) (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wb1 a) 40 w u →
      ∃ v, hwCpi a r 0 (n - 11) u = .ok () v ∧ P v) :
    ∃ v, hwN2 a n ix curSlot 0 w = .ok () v ∧ P v := by
  unfold hwN2
  refine seq_ld (flat_count a n w fh) ?_
  have n11 : n = 11 := by
    have hz : n - 11 = 0 := UInt64.le_antisymm (UInt64.not_lt.mp hn) UInt64.zero_le
    simpa only [UInt64.sub_add_cancel, UInt64.zero_add] using congrArg (fun x : UInt64 => x + 11) hz
  subst n
  simp only [show ¬ ((11 : UInt64) > 11) from by decide, ↓reduceIte]
  refine seq_pure (seq_alloc24_init w 0 _ _ (room.mono (by omega)) fun t3 fr3 sp3 pl3 sw => ?_)
  have fl := fresh_flat (AccountView.dataPtr a.vault) (w.stackSp - 24) curSlot a.vaultPfl a.percProg 0 t3
    (fh.stk lay fr3).k1 (fh.stk lay fr3).k2 (fh.stk lay fr3).k3 (fh.stk lay fr3).k4 (fh.stk lay fr3).inact
    (h.stk lay fr3).fit
  refine seq_ld rfl (seq_req rfl (seq_req (by
    simp only [BEq.rfl, ↓reduceIte, UInt64.reduceSub, UInt64.reduceAdd]
    decide) (seq_ld fl ?_)))
  have hspot : pvCheckDepositSpotAligned (AccountView.dataPtr a.vault) a.vaultPfl a.percProg
      (w.stackSp - 24) true t3 = .ok () t3 := by
    unfold pvCheckDepositSpotAligned
    simp only [loadU64, rawLoadU64, (fh.stk lay fr3).flat, Bind.bind, SolanaM.bind,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]
  refine seq_u ⟨t3, hspot, rfl⟩ fun _ ht => ?_
  subst ht
  have g1 := rd64_stk fr3 (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide))
  have g2 := rd64_stk fr3 (CpiBufAuto.inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have g3 := rd64_stk fr3 (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.shares) (w := 8) (by decide))
  have g4 := rd64_stk fr3 (CpiBufAuto.inAccMem_hdr_lamports lay.mHo)
  have g5 := rd64_stk fr3 (CpiBufAuto.inAccMem_hdr_lamports lay.mHr)
  have rm3 : StackRoom t3 108 := sw.room_after (room.mono (by omega))
  refine b1_gen a ix curSlot (capOf a t3) 0 (11 - 11) t3 rm3 lay (capOf_stk lay fr3 ▸ h.stk lay fr3)
    fun r u hr pc => ?_
  refine T r u (by rw [hr, g2, g1, capOf_stk lay fr3])
    ⟨(fr3.trans pc.frame).weaken fun _ hx => hx.elim False.elim id, pl3.trans pc.plain, sw.trans pc.step,
      by rw [pc.tot, g1, g2], pc.rcf.map_reads g2 g3 g4 g5⟩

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

theorem B1Hyp.heap {a : Accs} {ix : LeanSVM.ByteSlice} {cap : UInt64} {s t : SvmState} (lay : Lay a ix)
    (f : MemStackOr s t (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x))
    (h : B1Hyp a ix cap s) : B1Hyp a ix cap t := by
  have ⟨mI, mV, mR, mHr, mHo, mP, _, _, d1, dRP, dOP, dVR, dVO, dVP, dIV, _, _⟩ := lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  exact h.of_frame lay f (by avo) (by avo) (by avo) (by avo) (by avo) (by avo) (by avo) (by avo)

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

theorem nav_gen (a : Accs) (n : UInt64) (ix : LeanSVM.ByteSlice) (curSlot : UInt64) (w : SvmState)
    {P : SvmState → Prop} (hn : ¬ (n - 11 > 0)) (room : StackRoom w 132) (lay : Lay a ix)
    (nh : NavHyp a ix curSlot w) (fh : FreshHyp a w) (h : B1Hyp a ix (capOf a w) w)
    (T : ∀ r u, r.toNat = floorMulDiv (w.readU64 (ix.ptr + 1)).toNat (capOf a w).toNat
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpi a (w.readU64 (ix.ptr + 1)) (w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (w.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) 40 w u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if w.readU64 (ix.ptr + 1) ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else w.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a r 0 (n - 11) u = .ok () v ∧ P v) :
    ∃ v, hwNav a n ix curSlot w = .ok () v ∧ P v := by
  unfold hwNav
  refine seq_ld rfl (seq_ld rfl (seq_add nh.fitU (seq_req nh.lock (seq_ld (show
    loadU64 (AccountView.dataPtr a.vaultPfl) PflOff.totalIm w = .ok 0 w from by
      simp [loadU64, rawLoadU64, fh.flat]) (seq_ld rfl
    (seq_req (by simpa only [fh.flat] using nh.pre) (seq_ld rfl (seq_ld rfl
      (seq_ld rfl (seq_sub nh.pend ?_))))))))))
  have mt := CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide)
  refine seq_u (Q := fun t => MemStackOr w t (fun x => inSpan (AccountView.dataPtr a.vault +
    PvOff.totalPendingShares) 8 x) ∧ t.stackSp = w.stackSp ∧
    t.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
      w.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
        (if w.readU64 (ix.ptr + 1) ≥ w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          then w.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
          else w.readU64 (ix.ptr + 1)) ∧ Plain w t)
    ⟨_, (fwd_storeU64 (AccountView.dataPtr a.vault) PvOff.totalPendingShares _ w mt.noWrap).run,
      CpiBufAuto.memStackOr_writeU64 _ mt.noWrap, rfl, SvmState.readU64_writeU64_same _ _ _, ⟨_, _, rfl⟩⟩
    fun t1 q => ?_
  have ⟨mI, mV, mR, mHr, mHo, mP, _, _, d1, _, _, dVR, dVO, dVP, dIV, _, _⟩ := lay
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12⟩ := vnums
  have rdh : ∀ {p : Ptr}, CpiBufAuto.inAccMem p 8 → CpiBufAuto.Avoids p 8
      (fun x => inSpan (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) → t1.readU64 p = w.readU64 p :=
    fun m av => CpiBufAuto.readU64_outside_writes q.1 m av
  have hcap : capOf a t1 = capOf a w := by
    unfold capOf
    rw [rdh (CpiBufAuto.inAccMem_sub mP (off := PflOff.capital) (w := 8) (by decide)) (by avo),
      rdh (CpiBufAuto.inAccMem_sub mP (off := PflOff.totalLockedMm) (w := 8) (by decide)) (by avo)]
  refine n2_gen a n ix curSlot t1 hn (stackRoom_of_sp q.2.1 room) lay (fh.heap lay q.1) (hcap ▸ h.heap lay q.1)
    fun r u hr pc => ?_
  have eI := rdh (CpiBufAuto.inAccMem_sub mI (off := 1) (w := 8) (by decide)) (by avo)
  have eT := rdh (CpiBufAuto.inAccMem_sub mV (off := PvOff.totalShares) (w := 8) (by decide)) (by avo)
  refine T r u (by rw [hr, hcap, eI, eT])
    ⟨(q.1.trans pc.frame).weaken fun _ hx => hx.elim Or.inr Or.inl, q.2.2.2.trans pc.plain,
      StackStep.trans (StackStep.of_eq q.2.1) pc.step, by rw [pc.tot, eT, eI],
      pc.rcf.map_reads eI (rdh (CpiBufAuto.inAccMem_sub mR (off := PvRecOff.shares) (w := 8) (by decide)) (by avo))
        (rdh (CpiBufAuto.inAccMem_hdr_lamports mHo) (by avo))
        (rdh (CpiBufAuto.inAccMem_hdr_lamports mHr) (by avo))⟩ ?_
  rw [CpiBufAuto.readU64_outside_writes pc.frame mt (by avoid_tac)]
  exact q.2.2.1

/-- The header facts of the eleven accounts, in the exact forms the forward executor consumes. -/
structure Hdr (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState) : Prop where
  hp : Input.parseIxOnly input s = .ok (11, a.vault, ix, progId) s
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
  g0 : (decide (11 ≥ 11) && decide (ix.len ≥ 9)) = true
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

/-- CPS forward execution of the flat `WithdrawVault`: the prefix runs up to the Core-payment stage, whose
    continuation `T` receives the state `u` just before `hwCpi` together with the payout `r`. -/
theorem handleWithdrawVault_flat_cps (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) {P : SvmState → Prop} (hdr : Hdr input a ix progId s) (room : StackRoom s 600)
    (align : s.stackSp.toNat % 8 = 0) (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s)
    (h : B1Hyp a ix (capOf a s) s)
    (T : ∀ r u, r.toNat = floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat →
      PreCpi a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares))
        (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)) (Wall a) 80 s u →
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) →
      ∃ v, hwCpi a r 0 0 u = .ok () v ∧ P v) :
    ∃ v, handleWithdrawVault input s = .ok () v ∧ P v := by
  rw [handle_split]
  obtain ⟨hp, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
    g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27⟩ := hdr
  have e40 : ((40 : UInt64) + 7 &&& 18446744073709551608) = 40 := by decide
  have e40n : (40 : UInt64).toNat = 40 := rfl
  have e0n : (0 : UInt64).toNat = 0 := rfl
  have r1 := room.1
  have r2 := room.2
  have s40 : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    u64_sub_toNat_noWrap (a := s.stackSp) (b := 40) (by omega)
  have q1 : StackRoom s ((40 : UInt64) + 7 &&& 18446744073709551608).toNat := by
    rw [e40]
    exact room.mono (by decide)
  have q2 : s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) ≠ 0 := fun h0 => by
    have := congrArg UInt64.toNat h0
    rw [e40, s40] at this
    omega
  have q3 : (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat % 8 = 0 := by
    rw [e40, s40]
    omega
  have q4 : (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608)).toNat + 40 ≤ STACK_MEM_HI.toNat := by
    rw [e40, s40]
    omega
  have tokFwd : checkSplTokenProg a.tokProg s = .ok () s := by
    have g := g22
    simp only [Bool.and_eq_true, beq_iff_eq] at g
    have hSpl : accKey s a.tokProg = splTokenProgId := by
      unfold accKey readPubkey AccountView.keyPtr
      simp only [AccountView.keyPtr, UInt64.add_zero] at g
      rw [g.1.1.1, g.1.1.2, g.1.2, g.2]
      decide
    exact (Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff a.tokProg PErr.invalidTokenProg s s).mpr ⟨rfl, Or.inl hSpl⟩
  unfold hwPre
  show ∃ u, _ ∧ _
  repeat
    svm_fwd_step using [fwd_of_eq hp, fwd_of_eq c1, fwd_of_eq c2, fwd_of_eq c3, fwd_of_eq c4, fwd_of_eq c5,
      fwd_of_eq c6, fwd_of_eq c7, fwd_of_eq c8, fwd_of_eq c9, fwd_of_eq c10, fwd_of_eq tokFwd]
  rename_i fmA rc w cert pAll pRc pSp pSlot pEp pEpoch pLs pTs fm1 fm
  have hF : MemStackOr s w (fun _ => False) := fm.weaken fun _ hx => by simp at hx
  have hsp : w.stackSp = s.stackSp - 40 := by rw [pSp, e40]
  rw [show w.readU64 (s.stackSp - ((40 : UInt64) + 7 &&& 18446744073709551608) + 0) = s.slot from by
    rw [UInt64.add_zero, pSlot]]
  have sw : StackStep s w 40 := by
    unfold StackStep
    rw [hsp, s40]
    omega
  have g1 := rd64_stk hF (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalShares) (w := 8) (by decide))
  have g2 := rd64_stk hF (CpiBufAuto.inAccMem_sub lay.mI (off := 1) (w := 8) (by decide))
  have g3 := rd64_stk hF (CpiBufAuto.inAccMem_sub lay.mV (off := PvOff.totalPendingShares) (w := 8) (by decide))
  have g4 := rd64_stk hF (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.pendingWithdrawShares) (w := 8) (by decide))
  have g5 := rd64_stk hF (CpiBufAuto.inAccMem_sub lay.mR (off := PvRecOff.shares) (w := 8) (by decide))
  have g6 := rd64_stk hF (CpiBufAuto.inAccMem_hdr_lamports lay.mHo)
  have g7 := rd64_stk hF (CpiBufAuto.inAccMem_hdr_lamports lay.mHr)
  have hcap := capOf_stk lay hF
  have pS : Plain s w := Plain.trans ⟨_, _, rfl⟩ (PlainM.sysClock _ _ rc w (Nat.zero_le _) cert.run).1
  refine nav_gen a 11 ix s.slot w (by decide) (sw.room_after (room.mono (by omega))) lay (nh.stk lay hF)
    (fh.stk lay hF) (hcap ▸ h.stk lay hF) fun r u hr pc hp => ?_
  exact T r u (by rw [hr, g2, g1, hcap])
    ⟨(hF.trans pc.frame).weaken fun _ hx => hx.elim False.elim id, pS.trans pc.plain, sw.trans pc.step,
      by rw [pc.tot, g1, g2], pc.rcf.map_reads g2 g5 g6 g7⟩ (by rw [hp, g3, g2, g4])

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

/-- Forward existence of the payout-free flat `WithdrawVault` (no Core CPI is needed when `payout = 0`). -/
theorem handleWithdrawVault_flat_zero_exists (input : Ptr) (a : Accs) (ix : LeanSVM.ByteSlice) (progId : Ptr)
    (s : SvmState) (hdr : Hdr input a ix progId s) (room : StackRoom s 600) (align : s.stackSp.toNat % 8 = 0)
    (lay : Lay a ix) (nh : NavHyp a ix s.slot s) (fh : FreshHyp a s) (h : B1Hyp a ix (capOf a s) s)
    (hz : capOf a s = 0 ∨ floorMulDiv (s.readU64 (ix.ptr + 1)).toNat (capOf a s).toNat
      (s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares)).toNat = 0) :
    ∃ u, handleWithdrawVault input s = .ok () u ∧ MemStackOr s u (Wall a) ∧
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalShares) - s.readU64 (ix.ptr + 1) ∧
      u.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) =
        s.readU64 (AccountView.dataPtr a.vault + PvOff.totalPendingShares) -
          (if s.readU64 (ix.ptr + 1) ≥ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            then s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares)
            else s.readU64 (ix.ptr + 1)) ∧
      RecFactsV a (s.readU64 (ix.ptr + 1)) (s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.shares)) s u := by
  refine handleWithdrawVault_flat_cps input a ix progId s hdr room align lay nh fh h fun r u hr pc hp => ?_
  have r0 : r = 0 := UInt64.toNat_inj.mp (by
    rw [hr]
    rcases hz with h0 | h0
    · simp only [h0, floorMulDiv, show (0 : UInt64).toNat = 0 from rfl, Nat.mul_zero, Nat.zero_div]
    · exact h0)
  subst r0
  exact ⟨u, cpi_zero a 0 0 u (fit_wall a ix lay s u pc.frame h.fit), pc.frame, pc.tot, hp, pc.rcf⟩

end Percolator.Verify.TypedVaultWithdrawExists

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultWithdrawExists."
