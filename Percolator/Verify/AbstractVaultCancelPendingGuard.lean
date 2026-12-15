import Percolator.Verify.AbstractVaultCancelUnlockedGuard

/-!
Universal and concrete regression proofs for Issue #189 (`handleCancelVaultAmmExit`, Op 8):
whenever `totalPendingShares > 0`, Op 8 ALWAYS rejects with `VErr.withdrawAlreadyPending` (`515`)
for ANY `curSlot` (including `curSlot < exitUnlockSlot`) and ANY deposit/balance/shortfall state.
When `totalPendingShares == 0`, Op 8 still succeeds and clears `exitRequestSlot` and `exitUnlockSlot`.
-/

open LeanSVM LeanSVM.AccountView LeanSVM.Verify
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Verify.AbstractVaultCancelUnlockedGuard

namespace Percolator.Verify.AbstractVaultCancelPendingGuard

/-- Valid 5-account vault, portfolio, and AMM preconditions checked by Op 8
    before testing `totalPendingShares == 0`. -/
def Op8ValidAccounts (n : UInt64) (s : SvmState)
    (vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView) (progId : Ptr) : Prop :=
  5 ≤ n.toNat ∧
  (∀ a ∈ [vault, vaultPfl, vaultAuthPda, matcherProg, ammCtx], s.readU8 a = ABI.nonDupMarker) ∧
  readPubkey s (ownerPtr vault) = readPubkey s progId ∧
  s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size ∧
  s.readU32 (dataPtr vault + PvOff.magic) = MAGIC_PVAULT ∧
  readPubkey s (keyPtr matcherProg) = readPubkey s (dataPtr vault + PvOff.allowedMatcherProg) ∧
  readPubkey s (keyPtr vaultPfl) = readPubkey s (dataPtr vault + PvOff.vaultPortfolio) ∧
  readPubkey s (ownerPtr vaultPfl) = readPubkey s (dataPtr vault + PvOff.percProg) ∧
  s.readU64 (vaultPfl + ABI.accDataLenOffset) = PflOff.size ∧
  s.readU32 (dataPtr vaultPfl + PflOff.magic) = MAGIC_PORTFOLIO ∧
  readPubkey s (dataPtr vaultPfl + PflOff.owner) = readPubkey s (keyPtr vaultAuthPda) ∧
  readPubkey s (ownerPtr ammCtx) = readPubkey s (dataPtr vault + PvOff.allowedMatcherProg) ∧
  s.readU8 (ammCtx + ABI.accIsWritableOffset) ≠ 0

private theorem bind_ok_eq {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {a : α} {s t : SvmState} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  change SolanaM.bind m f s = f a t
  unfold SolanaM.bind
  rw [h]

private theorem req_eq_ok {α : Type} [BEq α] [LawfulBEq α] {x y : α} (h : x = y) (e : UInt64)
    (s : SvmState) : SolanaM.require (x == y) e s = .ok () s :=
  require_succeeds _ _ s (h ▸ beq_self_eq_true _)

private theorem pkEq_ok {p q : Ptr} {s : SvmState} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s := by
  rw [(pubkeyEq_ok_iff _ _ _ s s).mpr ⟨rfl, rfl⟩, h, decide_eq_true rfl]

private theorem nd_ok {m : AccountView} {s : SvmState} (h : s.readU8 m = ABI.nonDupMarker) :
    PercolatorVault.requireNonDup m s = .ok () s := by
  unfold PercolatorVault.requireNonDup
  rw [bind_ok_eq (rfl : rawLoadU8 m s = .ok (s.readU8 m) s), h, beq_self_eq_true]
  rfl

private theorem checkPvVault_ok {vault : AccountView} {progId : Ptr} {s : SvmState}
    (hvOwn : readPubkey s (ownerPtr vault) = readPubkey s progId)
    (hvLen : s.readU64 (vault + ABI.accDataLenOffset) = PvOff.size)
    (hvMag : s.readU32 (dataPtr vault + PvOff.magic) = MAGIC_PVAULT) :
    checkPvVault vault progId s = .ok () s := by
  unfold checkPvVault
  rw [bind_ok_eq (pkEq_ok hvOwn), bind_ok_eq (rfl : SolanaM.require true Err.illegalOwner s = .ok () s),
    bind_ok_eq (rfl : AccountView.dataLen vault s = .ok _ s), bind_ok_eq (req_eq_ok hvLen _ s),
    bind_ok_eq (rfl : loadU32 (dataPtr vault) PvOff.magic s = .ok _ s), req_eq_ok hvMag _ s]

/-- **Universal Op 8 Pending-Withdrawal Guard (Issue #189)**:
    For ANY `curSlot` (`s.slot`, including `curSlot < exitUnlockSlot`), ANY deposit/balance/shortfall
    state, and ANY valid vault state with `totalPendingShares > 0`, `PercolatorVault.dispatch` Op 8
    returns `.err VErr.withdrawAlreadyPending s` (`515`). -/
theorem compiled_cancelVaultAmmExit_rejects_while_pending {input : Ptr} {s : SvmState}
    {n : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    {vault vaultPfl vaultAuthPda matcherProg ammCtx : AccountView}
    (hParse : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (hIxLen : 1 ≤ ix.len.toNat) (hOp : s.readU8 ix.ptr = 8)
    (hCursors : AccountView.nextCursor vault s = .ok vaultPfl s ∧
      AccountView.nextCursor vaultPfl s = .ok vaultAuthPda s ∧
      AccountView.nextCursor vaultAuthPda s = .ok matcherProg s ∧
      AccountView.nextCursor matcherProg s = .ok ammCtx s)
    (hValid : Op8ValidAccounts n s vault vaultPfl vaultAuthPda matcherProg ammCtx progId)
    (hPend : 0 < (s.readU64 (dataPtr vault + PvOff.totalPendingShares)).toNat) :
    PercolatorVault.dispatch input s = .err VErr.withdrawAlreadyPending s := by
  obtain ⟨hN, hNd, hvOwn, hvLen, hvMag, hmKey, hpKey, hpOwn, hpLen, hpMag, hpAuth, haOwn, haWr⟩ := hValid
  have hNd0 := hNd vault (by simp)
  have hNd1 := hNd vaultPfl (by simp)
  have hNd2 := hNd vaultAuthPda (by simp)
  have hNd3 := hNd matcherProg (by simp)
  have hNd4 := hNd ammCtx (by simp)
  have hIx1 : decide (ix.len ≥ 1) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (show (1 : UInt64).toNat ≤ ix.len.toNat from hIxLen))
  have hN5 : decide (n ≥ 5) = true :=
    decide_eq_true (UInt64.le_iff_toNat_le.mpr (show (5 : UInt64).toNat ≤ n.toNat from hN))
  have hPendFalse : (s.readU64 (dataPtr vault + PvOff.totalPendingShares) == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro hz
    have h0 := congrArg UInt64.toNat hz
    rw [UInt64.toNat_zero] at h0
    omega
  unfold PercolatorVault.dispatch
  rw [bind_ok_eq hParse]
  dsimp only
  rw [bind_ok_eq (require_succeeds _ _ s hIx1),
    bind_ok_eq (show loadU8 ix.ptr 0 s = .ok 8 s by simp [loadU8, rawLoadU8, hOp])]
  simp only [show ((8 : UInt8) == 0) = false from by decide, show ((8 : UInt8) == 1) = false from by decide,
    show ((8 : UInt8) == 2) = false from by decide, show ((8 : UInt8) == 3) = false from by decide,
    show ((8 : UInt8) == 4) = false from by decide, show ((8 : UInt8) == 5) = false from by decide,
    show ((8 : UInt8) == 6) = false from by decide, show ((8 : UInt8) == 7) = false from by decide,
    show ((8 : UInt8) == 8) = true from by decide, Bool.false_eq_true, ↓reduceIte]
  unfold handleCancelVaultAmmExit
  rw [bind_ok_eq hParse]
  dsimp only
  rw [bind_ok_eq (require_succeeds _ _ s hN5), bind_ok_eq hCursors.1,
    bind_ok_eq hCursors.2.1, bind_ok_eq hCursors.2.2.1, bind_ok_eq hCursors.2.2.2,
    bind_ok_eq (nd_ok hNd0), bind_ok_eq (nd_ok hNd1), bind_ok_eq (nd_ok hNd2),
    bind_ok_eq (nd_ok hNd3), bind_ok_eq (nd_ok hNd4),
    bind_ok_eq (checkPvVault_ok hvOwn hvLen hvMag),
    bind_ok_eq (pkEq_ok hmKey), bind_ok_eq (require_succeeds _ _ s rfl),
    bind_ok_eq (pkEq_ok hpKey), bind_ok_eq (require_succeeds _ _ s rfl),
    bind_ok_eq (pkEq_ok hpOwn), bind_ok_eq (require_succeeds _ _ s rfl),
    bind_ok_eq (rfl : AccountView.dataLen vaultPfl s = .ok _ s), bind_ok_eq (req_eq_ok hpLen _ s),
    bind_ok_eq (rfl : loadU32 (dataPtr vaultPfl) PflOff.magic s = .ok _ s),
    bind_ok_eq (req_eq_ok hpMag _ s),
    bind_ok_eq (pkEq_ok hpAuth), bind_ok_eq (require_succeeds _ _ s rfl),
    bind_ok_eq (pkEq_ok haOwn), bind_ok_eq (require_succeeds _ _ s rfl),
    bind_ok_eq (rfl : AccountView.isWritable ammCtx s = .ok _ s),
    bind_ok_eq (require_succeeds _ _ s (bne_iff_ne.mpr haWr)),
    bind_ok_eq (rfl : loadU64 (dataPtr vault) PvOff.totalPendingShares s = .ok _ s),
    hPendFalse]
  rfl

private theorem step2b_op8_pre_unlock_rejects :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 600 2000 1000 9) with
     | .err c _ => c == VErr.withdrawAlreadyPending | .ok _ _ => false) = true := by decide +kernel

private theorem step3b_op8_zero_pending_pre_unlock_ok :
    (match PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000 9) with
     | .ok () p => p.readU64 (op8Accs[4]! + 88 + AmmOff.exitRequestSlot) == 0 &&
       p.readU64 (op8Accs[4]! + 88 + AmmOff.exitUnlockSlot) == 0
     | .err _ _ => false) = true := by decide +kernel

/-- **Concrete Pre-Unlock Regression Witness (Issue #189)**:
    1. At `curSlot = 9 = exitUnlockSlot - 1` WITH same-tx deposit headroom (`1200 ≤ 2000`) and
       `totalPendingShares = 600 > 0`, Op 8 rejects with `515` (`VErr.withdrawAlreadyPending`).
    2. Positive non-vacuity control: when `totalPendingShares = 0` at `curSlot = 9`, Op 8 succeeds
       and clears `exitRequestSlot` and `exitUnlockSlot`. -/
theorem concrete_op8_rejects_before_unlock_with_headroom :
    (∃ errSt, PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 600 2000 1000 9) =
      .err VErr.withdrawAlreadyPending errSt) ∧
    (∃ postZero, PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000 9) = .ok () postZero ∧
      postZero.readU64 (op8Accs[4]! + 88 + AmmOff.exitRequestSlot) = 0 ∧
      postZero.readU64 (op8Accs[4]! + 88 + AmmOff.exitUnlockSlot) = 0) := by
  refine ⟨?_, ?_⟩
  · have h2 := step2b_op8_pre_unlock_rejects
    cases hr2 : PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 600 2000 1000 9) with
    | ok _ _ => simp [hr2] at h2
    | err c errSt =>
      simp only [hr2, beq_iff_eq] at h2
      exact ⟨errSt, congrArg (fun x => SvmStep.err x errSt) h2⟩
  · have h3 := step3b_op8_zero_pending_pre_unlock_ok
    cases hr3 : PercolatorVault.dispatch ACC_MEM_LO (op8State 1500 0 2000 1000 9) with
    | err _ _ => simp [hr3] at h3
    | ok u postZero =>
      cases u
      simp only [hr3, Bool.and_eq_true, beq_iff_eq] at h3
      exact ⟨postZero, rfl, h3.1, h3.2⟩

end Percolator.Verify.AbstractVaultCancelPendingGuard

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultCancelPendingGuard."
