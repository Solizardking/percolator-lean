import Percolator.Verify.TypedVaultQueueCpiTakeoverWire
import Percolator.Verify.AbstractShareLedgerVaultTakeoverCommitE
import LeanSVM.Verify.Hygiene

/-!
Authentic-CPI bridge for Op 4's optional keeper-fee sweep
(`cpiVaultTransfer7 ... IxOp.depositCollateral`, Core Op 6) under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverSweep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiBind
open Percolator.Verify.TypedVaultQueueCpiTransfer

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
  have hDataNW : (buf + 1120).toNat + 9 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by have : (1120 : UInt64).toNat = 1120 := rfl
                                 omega)]
    have : (1120 : UInt64).toNat = 1120 := rfl
    omega
  let cArgs : CpiCallArgs := ⟨buf, buf + 280, 7, buf + 1136 + 56, 1⟩
  have hMapV : ∀ v ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => s.readU64 (accs + k)),
      ∃ i, v = L.slotPtr i := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact hMap k hk
  obtain ⟨_, _, hCapInc, hDataKeep, hOwn9, hLen9, hOut⟩ := authentic_cpi_of_wire (L := L) (iPfl := i9)
    (isWithdraw := false) (amt := u.readU64 ((cArgs.inv u).dataPtr + 1))
    hAuth wire call hi hPercAb hProg rfl hDataNW (by rw [wire.dataPtr]
                                                     exact hOp) rfl
    ⟨s.readU64 (accs + 0), 1, 0, 1, 0,
      [(s.readU64 (accs + 16), 0, 1), (s.readU64 (accs + 24), 1, 0), (s.readU64 (accs + 32), 0, 0),
        (s.readU64 (accs + 40), 1, 0), (s.readU64 (accs + 48), 0, 0)],
      [s.readU64 (accs + 16), s.readU64 (accs + 24), s.readU64 (accs + 32),
        s.readU64 (accs + 40), s.readU64 (accs + 48)],
      by simp [Percolator.Verify.AbstractVaultWithdrawCpi.vtEntries, hPfl],
      by simp [hPfl], hNe01⟩
    hMapV hNd hLens
  have hF9 := L.fits i9
  have hD9 := L.dataPtr_toNat i9
  have hDataB (off : Nat) (hLt : off < PflOff.capital.toNat) :
      t.mem (L.dataPtr i9 + UInt64.ofNat off) = s.mem (L.dataPtr i9 + UInt64.ofNat off) :=
    hDataKeep off (by have : PflOff.capital.toNat = 88 := rfl
                      have : PflOff.size.toNat = 976 := rfl
                      omega) (Or.inl hLt)
  have hMag : t.readU32 (L.dataPtr i9 + PflOff.magic) = s.readU32 (L.dataPtr i9 + PflOff.magic) := by
    have h0 := hDataB 0 (by decide)
    have h1 : t.mem (L.dataPtr i9 + 1) = s.mem (L.dataPtr i9 + 1) := hDataB 1 (by decide)
    have h2 : t.mem (L.dataPtr i9 + 2) = s.mem (L.dataPtr i9 + 2) := hDataB 2 (by decide)
    have h3 : t.mem (L.dataPtr i9 + 3) = s.mem (L.dataPtr i9 + 3) := hDataB 3 (by decide)
    simp only [show PflOff.magic = 0 from rfl, u64_add_0, show UInt64.ofNat 0 = 0 from rfl] at h0 ⊢
    unfold SvmState.readU32
    rw [h0, h1, h2, h3]
  have hDex : readPubkey t (L.dataPtr i9 + PflOff.dex) = readPubkey s (L.dataPtr i9 + PflOff.dex) := by
    have hO : PflOff.dex.toNat = 24 := rfl
    have hC : PflOff.capital.toNat = 88 := rfl
    refine readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), hO]
                                           omega) fun x hx => ?_
    unfold inSpan at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [u64_add_toNat_noWrap (by omega), hO] at hx
    let off := x.toNat - (L.dataPtr i9).toNat
    have hxEq : x = L.dataPtr i9 + UInt64.ofNat off := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [hxEq]
    exact hDataB off (by omega)
  have hOwn : readPubkey t (L.dataPtr i9 + PflOff.owner) = readPubkey s (L.dataPtr i9 + PflOff.owner) := by
    have hO : PflOff.owner.toNat = 56 := rfl
    have hC : PflOff.capital.toNat = 88 := rfl
    refine readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), hO]
                                           omega) fun x hx => ?_
    unfold inSpan at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [u64_add_toNat_noWrap (by omega), hO] at hx
    let off := x.toNat - (L.dataPtr i9).toNat
    have hxEq : x = L.dataPtr i9 + UInt64.ofNat off := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [hxEq]
    exact hDataB off (by omega)
  have hCtx : readPubkey t (L.dataPtr i9 + PflOff.matcherCtx) = readPubkey s (L.dataPtr i9 + PflOff.matcherCtx) := by
    have hO : PflOff.matcherCtx.toNat = 112 := rfl
    have hC : PflOff.capital.toNat = 88 := rfl
    have hS : PflOff.size.toNat = 976 := rfl
    refine readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), hO]
                                           omega) fun x hx => ?_
    unfold inSpan at hx
    have h32 : (32 : UInt64).toNat = 32 := rfl
    rw [u64_add_toNat_noWrap (by omega), hO] at hx
    let off := x.toNat - (L.dataPtr i9).toNat
    have hxEq : x = L.dataPtr i9 + UInt64.ofNat off := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [hxEq]
    exact hDataKeep off (by omega) (Or.inr (by omega))
  have hCapLe : (s.readU64 (L.dataPtr i9 + PflOff.capital)).toNat ≤
      (t.readU64 (L.dataPtr i9 + PflOff.capital)).toNat := by
    simp only [Bool.false_eq_true, ↓reduceIte] at hCapInc
    rw [hCapInc.2, u64_add_toNat_noWrap hCapInc.1]
    omega
  have hLock : t.readU64 (L.dataPtr i9 + PflOff.totalLockedMm) =
      s.readU64 (L.dataPtr i9 + PflOff.totalLockedMm) := by
    have hO : PflOff.totalLockedMm.toNat = 16 := rfl
    have hC : PflOff.capital.toNat = 88 := rfl
    have hS : PflOff.size.toNat = 976 := rfl
    refine readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), hO]
                                        omega) fun x hx => ?_
    unfold inSpan at hx
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by omega), hO] at hx
    let off := x.toNat - (L.dataPtr i9).toNat
    have hxEq : x = L.dataPtr i9 + UInt64.ofNat off := UInt64.toNat_inj.mp (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)
    rw [hxEq]
    exact hDataKeep off (by omega) (Or.inl (by omega))
  have hSp := call.frame.stack
  unfold StackStep at hSp
  rw [scratch.sp] at hSp
  exact ⟨hOut i0 hNot0, hOwn9, hLen9, hMag, hDex, hOwn, hCtx, hCapLe, hLock, ⟨by omega, by omega⟩⟩

end Percolator.Verify.TypedVaultQueueCpiTakeoverSweep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverSweep."
