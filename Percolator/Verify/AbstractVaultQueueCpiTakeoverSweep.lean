import Percolator.Verify.AbstractVaultQueueCpiTakeoverWire
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import LeanSVM.Verify.Hygiene

/-!
Authentic-CPI bridge for Op 4's optional keeper-fee sweep
(`cpiVaultTransfer7 ... IxOp.depositCollateral`, Core Op 6) under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueCpiTakeoverSweep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractVaultQueueCpiTransfer

/-- Authentic-CPI discharge of Op 4's optional keeper-fee sweep (`cpiVaultTransfer7`, Core Op 6). -/
theorem takeover_sweep_cpi_authentic {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {percProgId : Pubkey} {s t : SvmState} {perc : AccountView} {accs vk : Ptr}
    {amount : UInt64} {bump : UInt8} {i0 i9 : ι}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (room : 1209 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPercAb : STACK_MEM_HI.toNat ≤ perc.toNat ∧ perc.toNat + 88 < 2 ^ 64)
    (hProg : readPubkey s (AccountView.keyPtr perc) = percProgId)
    (hPfl : s.readU64 (accs + 8) = L.slotPtr i9)
    (hNe01 : readPubkey s (AccountView.keyPtr (s.readU64 (accs + 0))) ≠
      readPubkey s (AccountView.keyPtr (L.slotPtr i9)))
    (hMap : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), ∃ i, s.readU64 (accs + k) = L.slotPtr i)
    (hNd : (([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => s.readU64 (accs + k))).Nodup)
    (hNot0 : L.slotPtr i0 ∉ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => s.readU64 (accs + k)))
    (hLens : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (run : cpiVaultTransfer7 perc accs IxOp.depositCollateral amount vk bump 1 0 0 s = .ok () t) :
    (∀ x : Ptr, (L.slotPtr i0).toNat ≤ x.toNat →
      x.toNat < (L.slotPtr i0).toNat + 88 + L.origLen i0 + 10240 → t.mem x = s.mem x) ∧
    readPubkey t (L.ownerPtr i9) = percProgId ∧
    t.readU64 (L.lamportsPtr i9 + 8) = PflOff.size ∧
    t.readU32 (L.dataPtr i9 + PflOff.magic) = s.readU32 (L.dataPtr i9 + PflOff.magic) ∧
    readPubkey t (L.dataPtr i9 + PflOff.dex) = readPubkey s (L.dataPtr i9 + PflOff.dex) ∧
    readPubkey t (L.dataPtr i9 + PflOff.owner) = readPubkey s (L.dataPtr i9 + PflOff.owner) ∧
    readPubkey t (L.dataPtr i9 + PflOff.matcherCtx) = readPubkey s (L.dataPtr i9 + PflOff.matcherCtx) ∧
    (s.readU64 (L.dataPtr i9 + PflOff.capital)).toNat ≤ (t.readU64 (L.dataPtr i9 + PflOff.capital)).toNat ∧
    t.readU64 (L.dataPtr i9 + PflOff.totalLockedMm) = s.readU64 (L.dataPtr i9 + PflOff.totalLockedMm) ∧
    StackStep s t 1208 := by
  have hWin : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), AccWindow (s.readU64 (accs + k)) := by
    intro k hk
    obtain ⟨i, hiEq⟩ := hMap k hk
    rw [hiEq]
    have hF := L.fits i
    exact ⟨L.above i, by omega⟩
  obtain ⟨buf, u, wire, call, scratch, hOp, hBuf⟩ := takeover_deposit_payload_wire room hi hWin run
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h1120 : (1120 : UInt64).toNat = 1120 := rfl
  have hDataNW : (buf + 1120).toNat + 9 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  let cArgs : CpiCallArgs := ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩
  obtain ⟨_, _, hCapInc, hDataKeep, hOwn9, hLen9, hOut⟩ := authentic_cpi_of_wire (L := L) (iPfl := i9)
    (isWithdraw := false) (amt := u.readU64 ((cArgs.inv u).dataPtr + 1))
    hAuth wire call hi hPercAb hProg rfl hDataNW (wire.dataPtr ▸ hOp) rfl
    ⟨s.readU64 (accs + 0), 1, 0, 1, 0,
      [(s.readU64 (accs + 16), 0, 1), (s.readU64 (accs + 24), 1, 0), (s.readU64 (accs + 32), 0, 0),
        (s.readU64 (accs + 40), 1, 0), (s.readU64 (accs + 48), 0, 0)],
      [s.readU64 (accs + 16), s.readU64 (accs + 24), s.readU64 (accs + 32),
        s.readU64 (accs + 40), s.readU64 (accs + 48)],
      by simp [Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries, hPfl],
      by simp [hPfl], hNe01⟩
    (List.forall_mem_map.mpr hMap) hNd hLens
  have hF9 := L.fits i9
  have hD9 := L.dataPtr_toNat i9
  have hC : PflOff.capital.toNat = 88 ∧ PflOff.size.toNat = 976 := ⟨rfl, rfl⟩
  have hSpan (off w : Ptr) (hO : off.toNat + w.toNat ≤ 88 ∨ 96 ≤ off.toNat ∧ off.toNat + w.toNat ≤ 976) :
      (L.dataPtr i9 + off).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange t.mem s.mem (L.dataPtr i9 + off) w := by
    have hAdd := u64_add_toNat_noWrap (a := L.dataPtr i9) (b := off) (by omega)
    refine ⟨by omega, fun x hx => ?_⟩
    unfold inSpan at hx
    rw [show x = L.dataPtr i9 + UInt64.ofNat (x.toNat - (L.dataPtr i9).toNat) from UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)]
    exact hDataKeep _ (by omega) (by omega)
  have hCapLe : (s.readU64 (L.dataPtr i9 + PflOff.capital)).toNat ≤
      (t.readU64 (L.dataPtr i9 + PflOff.capital)).toNat := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hCapInc
    rw [hCapInc.2, u64_add_toNat_noWrap hCapInc.1]
    omega
  have hSp := call.frame.stack
  unfold StackStep at hSp
  rw [scratch.sp] at hSp
  exact ⟨hOut i0 hNot0, hOwn9, hLen9, (hSpan PflOff.magic 4 (by decide)).elim readU32_eq_of_memEqRange,
    (hSpan PflOff.dex 32 (by decide)).elim readPubkey_eq_of_memEqRange,
    (hSpan PflOff.owner 32 (by decide)).elim readPubkey_eq_of_memEqRange,
    (hSpan PflOff.matcherCtx 32 (by decide)).elim readPubkey_eq_of_memEqRange, hCapLe,
    (hSpan PflOff.totalLockedMm 8 (by decide)).elim readU64_eq_of_memEqRange, ⟨by omega, by omega⟩⟩

end Percolator.Verify.AbstractVaultQueueCpiTakeoverSweep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiTakeoverSweep."
