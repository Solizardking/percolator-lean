import Percolator.Verify.AbstractVaultAmmExit
import Percolator.Verify.AbstractReduceOnlySeq
import LeanSVM.Verify.ConstructiveCpiFwd
import LeanSVM.Verify.CpiInvokeAuto
import LeanSVM.Verify.Token2022Specs
/-! Common read, receipt and scratch facts for the withdrawal handler. -/
namespace Percolator.Verify.AbstractVaultWithdrawExists
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI
open Percolator.Verify.AbstractReduceOnlySeq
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
theorem PlainM.ofPure {α : Type} {m : SolanaM α} (hp : PureM m) : PlainM m 0 :=
  fun s b t _ h => hp s b t h ▸ ⟨Plain.refl _, StackStep.refl _ _⟩
theorem PlainM.pure {α : Type} (a : α) : PlainM (Pure.pure a : SolanaM α) 0 :=
  PlainM.ofPure (PureM.pure a)
theorem PlainM.ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α} {n : Nat} (ht : PlainM t n)
    (he : PlainM e n) : PlainM (if c then t else e) n := by
  split
  all_goals assumption
theorem PlainM.store32 (p o : UInt64) (v : UInt32) : PlainM (storeU32 p o v) 0 := by
  intro _ _ _ _ h
  cases h
  exact ⟨⟨_, _, rfl⟩, StackStep.refl _ _⟩
theorem PlainM.rawStore64 (p v : UInt64) : PlainM (rawStoreU64 p v) 0 := by
  intro _ _ _ _ h
  cases h
  exact ⟨⟨_, _, rfl⟩, StackStep.refl _ _⟩
theorem PlainM.store64 (p o v : UInt64) : PlainM (storeU64 p o v) 0 :=
  PlainM.rawStore64 _ _
theorem PlainM.mulDiv (a b d : UInt64) : PlainM (LeanSVM.Math.mulDiv64 a b d) 8 := by
  intro s q t hn h
  rcases mulDiv64_state_eq a b d q s t h with rfl | rfl
  · exact ⟨Plain.refl _, StackStep.refl _ _⟩
  · have h8 : (8 : UInt64).toNat = 8 := rfl
    have h1 := u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) (by omega)
    exact ⟨⟨_, _, rfl⟩, show s.stackSp.toNat - 8 ≤ (s.stackSp - 8).toNat by omega,
      show (s.stackSp - 8).toNat ≤ s.stackSp.toNat by omega⟩
theorem u64_pred_toNat {n : UInt64} {k : Nat} (hn : n.toNat = k + 1) :
    (n == 0) = false ∧ (n - 1).toNat = k := by
  refine ⟨beq_eq_false_iff_ne.mpr fun h => ?_, ?_⟩
  · exact Nat.noConfusion (h ▸ hn)
  · have e1 : (1 : UInt64).toNat = 1 := rfl
    have h1 := u64_sub_toNat_noWrap (a := n) (b := 1) (by omega)
    omega
theorem PlainM.zw (base : UInt64) : ∀ (k : Nat) (off n : UInt64), n.toNat = k → PlainM (zeroWords base off n) 0 := by
  intro k
  induction k with
  | zero =>
    intro off n hn
    obtain rfl : n = 0 := UInt64.toNat_inj.mp hn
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
  repeat' split at h
  all_goals cases h
  all_goals exact ⟨⟨_, _, rfl⟩, StackStep.refl _ _⟩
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
theorem PlainM.fail {α : Type} (e : UInt64) : PlainM (SolanaM.fail (α := α) e) 0 :=
  fun _ _ _ _ h => nomatch h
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
theorem u64_succ_lt8 {idx : UInt64} (h : idx < MAX_LEGS) : (idx + 1).toNat = idx.toNat + 1 := by
  have hlt : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_add, e1, Nat.mod_eq_of_lt (by omega)]
theorem scan_flat (fData mCtx curSlot : Ptr) (mode : UInt8) (s : SvmState) (acc idx : UInt64)
    (inact : ∀ j : UInt64, idx.toNat ≤ j.toNat → j.toNat < 8 →
      s.readU8 (fData + PflOff.headerSize + j * PflOff.legStride + LegOff.active) = 0) :
    scanPvPflPosPnlLoop fData mCtx curSlot idx acc mode s = .ok acc s := by
  rw [scanPvPflPosPnlLoop]
  by_cases h : idx < MAX_LEGS
  · have h1 := u64_succ_lt8 h
    simp only [h, ↓reduceDIte, loadU8, rawLoadU8, Bind.bind, SolanaM.bind,
      inact idx (Nat.le_refl _) (UInt64.lt_iff_toNat_lt.mp h), bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact scan_flat fData mCtx curSlot mode s acc (idx + 1) (fun j hj hj8 => inact j (by omega) hj8)
  · simp only [h, ↓reduceDIte]
    rfl
termination_by 8 - idx.toNat
decreasing_by
  have _hlt : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp h
  have _hadd := u64_succ_lt8 h
  omega
end Percolator.Verify.AbstractVaultWithdrawExists
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawExists."
