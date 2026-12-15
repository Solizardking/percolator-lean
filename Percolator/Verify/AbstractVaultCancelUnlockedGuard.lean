import Percolator.Verify.TypedVaultAmmExit

/-!
Universal and concrete regression proofs for Issue #181 (`handleCancelVaultAmmExit`, Op 8):
once an AMM exit cooldown has unlocked (`exitUnlockSlot > 0 ∧ curSlot ≥ exitUnlockSlot`) while
`totalPendingShares > 0`, Op 8 ALWAYS rejects even if a 1-slot deposit pushes `remEq ≥ 5 * totalIm`
and clears the instantaneous cash shortfall. When `totalPendingShares == 0`, Op 8 still succeeds.
-/

open LeanSVM LeanSVM.AccountView LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher Percolator.Verify.TypedVaultAmmExit

namespace Percolator.Verify.AbstractVaultCancelUnlockedGuard

/-- Five accounts parsed by `PercolatorVault.handleCancelVaultAmmExit` (Op 8). -/
def Op8Accounts (input : Ptr) (s : SvmState)
    (vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView) : Prop :=
  ∃ (n : UInt64) (ix : LeanSVM.ByteSlice) (progId : Ptr),
    Input.parseIxOnly input s = .ok (n, vault, ix, progId) s ∧
    AccountView.nextCursor vault s = .ok vaultPfl s ∧
    AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
    AccountView.nextCursor vaultAuthPda s = .ok matcherProg s ∧
    AccountView.nextCursor matcherProg s = .ok ammCtx s

private theorem step_pvClock {β : Type} {f : UInt64 → SolanaM β} {r : β} {s t : SvmState}
    (room : 41 ≤ s.stackSp.toNat) (run : (PercolatorVault.getClockSlot >>= f) s = .ok r t) :
    ∃ u, PercolatorVault.getClockSlot s = .ok s.slot u ∧ f s.slot u = .ok r t := by
  obtain ⟨slotOut, u, hPv, next⟩ := (LeanSVM.Verify.bind_ok_iff ..).mp run
  have hL : LeanSVM.getClockSlot s = .ok slotOut u := by
    simpa only [PercolatorVault.getClockSlot, LeanSVM.getClockSlot, LeanSVM.getClock,
      LeanSVM.Verify.bind_ok_iff, LeanSVM.Verify.require_ok_iff,
      LeanSVM.Verify.loadU64_ok_iff, LeanSVM.Verify.rawLoadU64_ok_iff, u64_add_0] using hPv
  have hBind : (LeanSVM.getClockSlot >>= f) s = .ok r t :=
    (LeanSVM.Verify.bind_ok_iff ..).mpr ⟨slotOut, u, hL, next⟩
  obtain ⟨u', hL', _, _, hNext⟩ := AgaveAuto.step_getClockSlot room hBind
  cases hL.symm.trans hL'
  exact ⟨u, hPv, hNext⟩

/-- **Universal Op 8 Unlocked-Exit Guard (Issue #181)**:
    Over compiled `handleCancelVaultAmmExit`, whenever `exitUnlockSlot > 0`, `curSlot ≥ exitUnlockSlot`,
    and `totalPendingShares > 0`, Op 8 ALWAYS rejects (`≠ .ok () t`). -/
theorem compiled_cancelVaultAmmExit_rejects_after_unlock {input : Ptr} {s t : SvmState}
    {vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView}
    (hSp : 49 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc : Op8Accounts input s vault vaultPfl vaultAuthPda matcherProg ammCtx)
    (hAmmSpan : SpanValid (dataPtr ammCtx) AmmOff.size)
    (hPend : 0 < (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat)
    (hUnlPos : 0 < (s.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot)).toNat)
    (hUnlocked : (s.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot)).toNat ≤ s.slot.toNat) :
    handleCancelVaultAmmExit input s ≠ .ok () t := by
  intro hOk
  obtain ⟨_, _, _, hp₀, hc₀, hc₁, hc₂, hc₃⟩ := hAcc
  have hSp8 : 8 ≤ s.stackSp.toNat := by omega
  unfold handleCancelVaultAmmExit at hOk
  svm_symexec +split hOk using [checkPvVault, PercolatorVault.requireNonDup]
  · cases hp₀.symm.trans hparse
    have hZ := congrArg UInt64.toNat hc
    rw [UInt64.toNat_zero] at hZ
    omega
  · cases hp₀.symm.trans hparse
    cases hc₀.symm.trans hcursor
    cases hc₁.symm.trans hcursor_1
    cases hc₂.symm.trans hcursor_2
    cases hc₃.symm.trans hcursor_3
    have hSp1 : 41 ≤ s₁.stackSp.toNat := by
      have h1 := hstack.1
      omega
    obtain ⟨uClk, _, hOk⟩ := step_pvClock hSp1 hOk
    svm_symexec hOk
    have hf := hAmmSpan.field_noWrap (off := AmmOff.exitUnlockSlot) (w := 8) (by decide)
    have hUnlEq : s₁.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot) =
        s.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot) :=
      readU64_eq_of_memEqRange hf.2.1 fun x hx => hframe.mem x fun h =>
        h.elim (fun hs => absurd hx.1 (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hs (Nat.le_trans hSpHi hf.2.2))))
          False.elim
    have hSlotEq : s₁.slot = s.slot := (MathSpecs.mulDiv64_preservesMeta _ _ _ _ _ _ hmulDiv).1
    simp only [hUnlEq, hSlotEq] at hreq_21
    rcases hreq_21 with hZ | hLt
    · have h0 := congrArg UInt64.toNat hZ
      rw [UInt64.toNat_zero] at h0
      omega
    · have hLtNat := UInt64.lt_iff_toNat_lt.mp hLt
      omega

/-- Even when a 1-slot deposit clears the instantaneous shortfall (`¬ TriggerAt s vault vaultPfl`),
    compiled `handleCancelVaultAmmExit` still rejects once `exitUnlockSlot > 0` and unlocked. -/
theorem compiled_cancelVaultAmmExit_rejects_after_unlock_despite_deposit_headroom
    {input : Ptr} {s t : SvmState}
    {vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView}
    (hSp : 49 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAcc : Op8Accounts input s vault vaultPfl vaultAuthPda matcherProg ammCtx)
    (hAmmSpan : SpanValid (dataPtr ammCtx) AmmOff.size)
    (hPend : 0 < (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat)
    (_hNoTrigger : ¬ TriggerAt s vault vaultPfl)
    (hUnlPos : 0 < (s.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot)).toNat)
    (hUnlocked : (s.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot)).toNat ≤ s.slot.toNat) :
    handleCancelVaultAmmExit input s ≠ .ok () t :=
  compiled_cancelVaultAmmExit_rejects_after_unlock hSp hSpHi hAcc hAmmSpan hPend hUnlPos hUnlocked

/-- Full `PercolatorVault.dispatch` Op 8 rejects once `exitUnlockSlot > 0`, `curSlot ≥ exitUnlockSlot`,
    and `totalPendingShares > 0`. -/
theorem compiled_dispatch_op8_rejects_after_unlock {input : Ptr} {s t : SvmState}
    {n : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView}
    (hSp : 49 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hOp : s.readU8 ix.ptr = 8)
    (hCursors : AccountView.nextCursor vault s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      AccountView.nextCursor vaultAuthPda s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok ammCtx s)
    (hAmmSpan : SpanValid (dataPtr ammCtx) AmmOff.size)
    (hPend : 0 < (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat)
    (hUnlPos : 0 < (s.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot)).toNat)
    (hUnlocked : (s.readU64 (dataPtr ammCtx + AmmOff.exitUnlockSlot)).toNat ≤ s.slot.toNat) :
    PercolatorVault.dispatch input s ≠ .ok () t := by
  intro hOk
  unfold PercolatorVault.dispatch at hOk
  svm_symexec hOk
  rw [hParse] at hparse
  cases hparse
  rw [u64_add_0, hOp] at hOk
  simp only [show ((8 : UInt8) == 0) = false from by decide, show ((8 : UInt8) == 1) = false from by decide,
    show ((8 : UInt8) == 2) = false from by decide, show ((8 : UInt8) == 3) = false from by decide,
    show ((8 : UInt8) == 4) = false from by decide, show ((8 : UInt8) == 5) = false from by decide,
    show ((8 : UInt8) == 6) = false from by decide, show ((8 : UInt8) == 7) = false from by decide,
    show ((8 : UInt8) == 8) = true from by decide, Bool.false_eq_true, ↓reduceIte] at hOk
  exact compiled_cancelVaultAmmExit_rejects_after_unlock hSp hSpHi
    ⟨n, ix, progId, hParse, hCursors.1, hCursors.2.1, hCursors.2.2.1, hCursors.2.2.2⟩
    hAmmSpan hPend hUnlPos hUnlocked hOk

/-! ## Concrete 2-Step Regression Witness (`DepositVault` → Op 8 `CancelVaultAmmExit`) -/

private def slotStride (dlen : UInt64) : UInt64 := (dlen + ABI.accStrideRoundAdd) &&& ABI.align8Mask
private inductive WordTree where | empty | node (off : Nat) (val : UInt64) (lo hi : WordTree)
private def WordTree.lookup : WordTree → Nat → UInt64
  | .empty, _ => 0
  | .node off val lo hi, a => if a < off then lo.lookup a else if a = off then val else hi.lookup a
private def WordTree.insert : WordTree → Nat → UInt64 → WordTree
  | .empty, a, v => .node a v .empty .empty
  | .node off val lo hi, a, v =>
    if a < off then .node off val (lo.insert a v) hi
    else if a = off then .node off v lo hi else .node off val lo (hi.insert a v)
private def treeMem (t : WordTree) (addr : Ptr) : UInt8 :=
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else LeanSVM.Verify.u64Byte (t.lookup ((addr.toNat - ACC_MEM_LO.toNat) / 8)) ((addr.toNat - ACC_MEM_LO.toNat) % 8)
private def tPut64 (t : WordTree) (p v : UInt64) : WordTree := t.insert ((p.toNat - ACC_MEM_LO.toNat) / 8) v
private def tPutPub (t : WordTree) (p : Ptr) (k : LeanSVM.Verify.Pubkey) : WordTree :=
  tPut64 (tPut64 (tPut64 (tPut64 t p k.w0) (p + 8) k.w1) (p + 16) k.w2) (p + 24) k.w3
private def tPutHdr (t : WordTree) (slot : Ptr) (wr sg : UInt8)
    (key own : LeanSVM.Verify.Pubkey) (dlen : UInt64) : WordTree :=
  let w0 := ABI.nonDupMarker.toUInt64 ||| (sg.toUInt64 <<< 8) ||| (wr.toUInt64 <<< 16)
  tPut64 (tPutPub (tPutPub (tPut64 t slot w0) (slot + 8) key) (slot + 40) own) (slot + 80) dlen
private def tPutList (t : WordTree) (ps : List (Ptr × UInt64)) : WordTree :=
  ps.foldl (fun acc kv => tPut64 acc kv.1 kv.2) t
private def pk (n : UInt64) : LeanSVM.Verify.Pubkey := ⟨n, 0, 0, 0⟩
private def kAuth : LeanSVM.Verify.Pubkey :=
  ⟨13172416110784217661, 17147057411228562355, 16368728175085738031, 4405839489221343403⟩
private def accPtrs (p : Ptr) : List UInt64 → List Ptr
  | [] => [] | d :: ds => p :: accPtrs (p + slotStride d) ds
private def ds : List Ptr :=
  accPtrs (ACC_MEM_LO + 8) [PvOff.size, PvRecOff.size, 0, 165, 160, PflOff.size, 82, 165, 0, 0]
private def os : List Ptr := accPtrs (ACC_MEM_LO + 8) [PvOff.size, PflOff.size, 0, 0, AmmOff.size]
private def putVaultAndPfl (t : WordTree) (sV sP : Ptr) (wr : UInt8)
    (totSh pend cap lockMm : UInt64) : WordTree :=
  let dV := sV + 88
  let mw := MAGIC_PVAULT.toUInt64 ||| ((254 : UInt64) <<< 32) ||| ((1 : UInt64) <<< 40)
  let t := tPutPub (tPutPub (tPutPub (tPutHdr t sV wr 0 (pk 401) (pk 404) PvOff.size)
    (dV + PvOff.percProg) (pk 409)) (dV + PvOff.dex) (pk 411)) (dV + PvOff.vaultPortfolio) (pk 405)
  let t := tPutList (tPutPub t (dV + PvOff.allowedMatcherProg) (pk 420))
    [(dV + PvOff.magic, mw), (dV + PvOff.totalShares, totSh), (dV + PvOff.totalPendingShares, pend)]
  let dP := sP + 88
  let t := tPutPub (tPutPub (tPutHdr t sP wr 0 (pk 405) (pk 409) PflOff.size)
    (dP + PflOff.dex) (pk 411)) (dP + PflOff.owner) kAuth
  tPutList t [(dP + PflOff.magic, MAGIC_PORTFOLIO.toUInt64), (dP + PflOff.capital, cap),
    (dP + PflOff.totalLockedMm, lockMm)]
private def depTree : WordTree :=
  let dix := ds[9]! + slotStride 0
  let t := putVaultAndPfl (tPut64 .empty ACC_MEM_LO 10) ds[0]! ds[5]! 1 1000 600 1000 1000
  let d1 := ds[1]! + 88
  let t := tPutPub (tPutPub (tPutHdr t ds[1]! 1 0 (pk 402) (pk 404) PvRecOff.size)
    (d1 + PvRecOff.vault) (pk 401)) (d1 + PvRecOff.owner) (pk 403)
  let t := tPutPub (tPutPub (tPutHdr (tPutHdr t ds[2]! 0 1 (pk 403) (pk 404) 0)
    ds[3]! 1 0 (pk 415) LeanSVM.Verify.splTokenProgId 165) (ds[3]! + 88) (pk 413)) (ds[3]! + 120) (pk 403)
  let t := tPutHdr (tPutHdr (tPutHdr (tPutHdr (tPutHdr t ds[4]! 1 0 (pk 411) (pk 409) 160)
    ds[6]! 0 0 (pk 413) LeanSVM.Verify.splTokenProgId 82) ds[7]! 1 0 (pk 414) LeanSVM.Verify.splTokenProgId 165)
    ds[8]! 0 0 LeanSVM.Verify.splTokenProgId (pk 404) 0) ds[9]! 0 0 (pk 409) (pk 404) 0
  tPutList (tPutPub t (dix + 32) (pk 404)) [(d1 + PvRecOff.magic, MAGIC_PVREC.toUInt64),
    (d1 + PvRecOff.shares, 400), (ds[3]! + 152, 5000), (dix, 24),
    (dix + 8, (2 : UInt64) ||| ((1000 : UInt64) <<< 8)), (dix + 16, (1000 : UInt64) >>> 56)]
private def op8Tree (totSh pend cap lockMm : UInt64) : WordTree :=
  let ix := os[4]! + slotStride AmmOff.size
  let t := putVaultAndPfl (tPut64 .empty ACC_MEM_LO 5) os[0]! os[1]! 0 totSh pend cap lockMm
  let t := tPutHdr (tPutHdr (tPutHdr t os[2]! 0 0 kAuth (pk 404) 0) os[3]! 0 0 (pk 420) (pk 404) 0)
    os[4]! 1 0 (pk 421) (pk 420) AmmOff.size
  let d4 := os[4]! + 88
  let t := tPutPub (tPutPub (tPutPub t (d4 + AmmOff.lpPfl) (pk 405)) (d4 + AmmOff.dex) (pk 411))
    (d4 + AmmOff.percolatorProg) (pk 409)
  tPutList (tPutPub t (ix + 16) (pk 404)) [(d4 + AmmOff.magic, MAGIC_MRET.toUInt64),
    (d4 + AmmOff.cooldownSlots, 5), (d4 + AmmOff.startSlot, 1), (d4 + AmmOff.exitRequestSlot, 5),
    (d4 + AmmOff.exitUnlockSlot, 10), (ix, 8), (ix + 8, 8)]
private def creditPflCpi (mem : Ptr → UInt8) (inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  match inv.infos[1]? with
  | some p => (0, memWriteU64 mem (p.dataPtr + PflOff.capital)
      (memReadU64 mem (p.dataPtr + PflOff.capital) + memReadU64 mem (inv.dataPtr + 1)))
  | none => (1, mem)
private def ammClearCpi (mem : Ptr → UInt8) (inv : CpiInvocation) : UInt64 × (Ptr → UInt8) :=
  match inv.infos[0]? with
  | some a => (0, memWriteU64 (memWriteU64 mem (a.dataPtr + AmmOff.exitRequestSlot) 0)
      (a.dataPtr + AmmOff.exitUnlockSlot) 0)
  | none => (1, mem)
private def privMap (ps : List Ptr) (fs : List (Bool × Bool)) : UInt64 → Option (Bool × Bool) :=
  pinCpiCallerSlots fun p => ((ps.zip fs).map fun (q, f) => (q + 72, f)).lookup p

/-- Pre-deposit state at `slot = 10` (`exitUnlockSlot = 10`, `totalPendingShares = 600 > 0`). -/
def depPreState : SvmState :=
  { mem := treeMem depTree, slot := 10, callerProgramId := LeanSVM.Verify.pubkeyToBytes (pk 404),
    callerSlotPrivileges := privMap ds [(false, true), (false, true), (true, false), (false, true),
      (false, true), (false, true), (false, false), (false, true), (false, false), (false, false)],
    cpiHandler := creditPflCpi }

/-- Op 8 state constructed from post-deposit `vault` and `vaultPfl` (`slot = 10`, `exitUnlockSlot = 10`). -/
def op8State (totSh pend cap lockMm : UInt64) : SvmState :=
  { mem := treeMem (op8Tree totSh pend cap lockMm), slot := 10,
    callerProgramId := LeanSVM.Verify.pubkeyToBytes (pk 404),
    callerSlotPrivileges := privMap os [(false, false), (false, false), (false, false),
      (false, false), (false, true)],
    cpiHandler := ammClearCpi }

private theorem step1_deposit_ok :
    (match PercolatorVault.dispatch ACC_MEM_LO depPreState with
     | .err _ _ => false
     | .ok () p => p.readU64 (ds[0]! + 88 + PvOff.totalShares) == 1500 &&
       p.readU64 (ds[0]! + 88 + PvOff.totalPendingShares) == 600 &&
       p.readU64 (ds[5]! + 88 + PflOff.capital) == 2000 &&
       p.readU64 (ds[5]! + 88 + PflOff.totalLockedMm) == 1000) = true := by decide +kernel
private theorem step2_op8_unlocked_rejects :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 600 2000 1000) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true := by decide +kernel
private theorem step3_op8_zero_pending_ok :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000) with
     | .ok () p => p.readU64 (os[4]! + 88 + AmmOff.exitRequestSlot) == 0 &&
       p.readU64 (os[4]! + 88 + AmmOff.exitUnlockSlot) == 0
     | .err _ _ => false) = true := by decide +kernel

/-- **Concrete Regression Witness (Issue #181)**:
    1. Pre-deposit shortfall (`pendVal = 1200 > 1000`), cleared by Op 2 (`DepositVault`) to `1200 ≤ 2000`.
    2. Op 8 (`CancelVaultAmmExit`) on that post-deposit state at `slot = 10 ≥ 10` rejects (`515`).
    3. Op 8 when `totalPendingShares = 0` at `slot = 10 ≥ 10` still succeeds and clears exit slots. -/
theorem concrete_deposit_clears_shortfall_op8_still_rejects_after_unlock :
    Trigger 600 1000 1000 1000 0 ∧
    (∃ postDep, PercolatorVault.dispatch ACC_MEM_LO depPreState = .ok () postDep ∧
      let totSh := postDep.readU64 (ds[0]! + 88 + PvOff.totalShares)
      let pend := postDep.readU64 (ds[0]! + 88 + PvOff.totalPendingShares)
      let cap := postDep.readU64 (ds[5]! + 88 + PflOff.capital)
      let lockMm := postDep.readU64 (ds[5]! + 88 + PflOff.totalLockedMm)
      totSh = 1500 ∧ pend = 600 ∧ cap = 2000 ∧ lockMm = 1000 ∧
      pend.toNat * (cap.toNat + lockMm.toNat) / totSh.toNat ≤ cap.toNat ∧
      ∃ errSt, PercolatorVault.dispatch ACC_MEM_LO (op8State totSh pend cap lockMm) =
        .err VErr.withdrawAlreadyPending errSt) ∧
    (∃ postZero, PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000) = .ok () postZero ∧
      postZero.readU64 (os[4]! + 88 + AmmOff.exitRequestSlot) = 0 ∧
      postZero.readU64 (os[4]! + 88 + AmmOff.exitUnlockSlot) = 0) := by
  refine ⟨by
    unfold Trigger
    decide, ?_, ?_⟩
  · have h1 := step1_deposit_ok
    cases hr1 : PercolatorVault.dispatch ACC_MEM_LO depPreState with
    | err _ _ => simp [hr1] at h1
    | ok u postDep =>
      cases u
      simp only [hr1, Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨⟨hSh, hPend⟩, hCap⟩, hMm⟩ := h1
      refine ⟨postDep, rfl, hSh, hPend, hCap, hMm, by
        rw [hSh, hPend, hCap, hMm]
        decide, ?_⟩
      rw [hSh, hPend, hCap, hMm]
      have h2 := step2_op8_unlocked_rejects
      cases hr2 : PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 600 2000 1000) with
      | ok _ _ => simp [hr2] at h2
      | err c errSt =>
        simp only [hr2, beq_iff_eq] at h2
        exact ⟨errSt, congrArg (fun x => SvmStep.err x errSt) h2⟩
  · have h3 := step3_op8_zero_pending_ok
    cases hr3 : PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000) with
    | err _ _ => simp [hr3] at h3
    | ok u postZero =>
      cases u
      simp only [hr3, Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨postZero, rfl, h3.1, h3.2⟩

end Percolator.Verify.AbstractVaultCancelUnlockedGuard

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCancelUnlockedGuard."
