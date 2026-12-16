import Percolator.Verify.AbstractExactVaultSpecModel
import Percolator.Verify.AbstractVaultLpTakeoverBind
import LeanSVM.Verify.Hygiene

/-! # Exact Vault Spec: `handleVaultTakeoverLiquidate` (Op 4, Issue #171)

Op 4 runs `prefix (s to s0, stack only)`, the liquidation CPI `(s0 to s1)`, the realized-fee check
`(s1 to s2)`, an optional fee-sweep CPI `(s2 to s3)` and only THEN its local vault writes
`(s3 to t)`: the two saturating takeover counters, written only when the vault account is writable.
So the structure is "CPI frame, then local writes". `handleVaultTakeoverLiquidate_exact` gives

* `VaultRec.read s0 = VaultRec.read s` on the pre-CPI state `s0`, unconditionally,
* `VaultRec.read t = takeoverVault (VaultRec.read s3) w gained` on the post-CPI state `s3`,
  unconditionally, every field determined,
* the same equation against the entry state `s` under ONE byte-frame premise over the vault span,
  `RegionAgreement s0 s3 vault.dataPtr PvOff.size` (the CPI window).

The writable flag `w` is read at `s3` from the vault's account header, outside the data span.
This handler never touches a share receipt, so there is no `ReceiptRec` equation. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactVaultSpecTakeover
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractVaultLpTakeoverBind

/-- Fee swept by a takeover: the realized fee-token gain, zero when the balance did not grow. -/
def takeoverGained (preFee postFee : UInt64) : UInt64 := if postFee > preFee then postFee - preFee else 0

/-- Post vault record of a takeover: both counters saturate, and move only for a writable vault. -/
def takeoverVault (v : VaultRec) (writable : Bool) (gained : UInt64) : VaultRec :=
  if writable then
    { v with
      totalTakeoverCount := PercolatorVault.satAdd64 v.totalTakeoverCount 1
      totalTakeoverFees := PercolatorVault.satAdd64 v.totalTakeoverFees gained }
  else v

/-- The compiled suffix of Op 4 after its last CPI: counter writes, then the IM entry cap. -/
def takeoverFinish (vault pfl : AccountView) (preFee postFee : UInt64) : SolanaM Unit := do
  if (← AccountView.isWritable vault) then
    let gained := if postFee > preFee then postFee - preFee else 0
    storeU64 vault.dataPtr PvOff.totalTakeoverCount
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
    storeU64 vault.dataPtr PvOff.totalTakeoverFees
      (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
  let postCap ← loadU64 pfl.dataPtr PflOff.capital
  let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
  let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
  let postEq ← checkedAdd64 postCap postLock
  SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded

/-- Exact vault record across the compiled counter suffix, with the writable flag it read. -/
theorem takeoverFinish_exact {vault pfl : AccountView} {preFee postFee : UInt64} {s3 t : SvmState}
    (span : SpanValid vault.dataPtr PvOff.size)
    (run : takeoverFinish vault pfl preFee postFee s3 = .ok () t) :
    ∃ w, AccountView.isWritable vault s3 = .ok w s3 ∧
      VaultRec.read t vault.dataPtr =
        takeoverVault (VaultRec.read s3 vault.dataPtr) w (takeoverGained preFee postFee) := by
  obtain ⟨w, s4, hW, body⟩ := (bind_ok_iff ..).mp run
  have same : s4 = s3 := by
    unfold AccountView.isWritable at hW
    svm_symexec hW
    exact hpost
  subst same
  refine ⟨w, hW, ?_⟩
  cases w
  · simp only [Bool.false_eq_true, ↓reduceIte] at body
    svm_symexec body
    rw [hpost]
    rfl
  · simp only [↓reduceIte] at body
    svm_symexec body
    have top := span.2
    change _ + 304 < _ at top
    have h8 : (8 : Ptr).toNat = 8 := rfl
    have aC : (vault.dataPtr + PvOff.totalTakeoverCount).toNat = vault.dataPtr.toNat + 288 :=
      u64_add_toNat_noWrap (by
        change _ + 288 < _
        omega)
    have aF : (vault.dataPtr + PvOff.totalTakeoverFees).toNat = vault.dataPtr.toNat + 280 :=
      u64_add_toNat_noWrap (by
        change _ + 280 < _
        omega)
    have K : Kept s4 t vault.dataPtr PvOff.size [(280, 8), (288, 8)] := ⟨span, fun x hx out => by
      rw [hs4₂, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hit => out ⟨(280, 8), by decide, by
        unfold inSpan at hit
        omega⟩), hs4₁, mem_writeU64_outside_span _ _ _ _ (by omega) (fun hit => out ⟨(288, 8), by decide, by
        unfold inSpan at hit
        omega⟩)]⟩
    have count : t.readU64 (vault.dataPtr + PvOff.totalTakeoverCount) =
        PercolatorVault.satAdd64 (s4.readU64 (vault.dataPtr + PvOff.totalTakeoverCount)) 1 := by
      rw [hs4₂, readU64_writeU64_field_disj _ _ _ _ _ (by decide) (by
        change _ + 288 + 8 ≤ _
        omega) (by
        change _ + 280 + 8 ≤ _
        omega), hs4₁, SvmState.readU64_writeU64_same]
    have fees : t.readU64 (vault.dataPtr + PvOff.totalTakeoverFees) =
        PercolatorVault.satAdd64 (s4.readU64 (vault.dataPtr + PvOff.totalTakeoverFees))
          (takeoverGained preFee postFee) := by
      rw [hs4₂, SvmState.readU64_writeU64_same, hs4₁, readU64_writeU64_field_disj _ _ _ _ _ (by decide) (by
        change _ + 280 + 8 ≤ _
        omega) (by
        change _ + 288 + 8 ≤ _
        omega)]
      rfl
    rw [VaultRec.read_ledger (K.mono (by decide)), count, fees,
      K.readU64 (off := PvOff.totalShares) (by decide) (by decide),
      K.readU64 (off := PvOff.totalDeposited) (by decide) (by decide),
      K.readU64 (off := PvOff.totalPendingShares) (by decide) (by decide)]
    rfl

/-- Exact record spec of compiled Op 4. `s0` is the pre-CPI state, `s3` the state after the last
    CPI. The record at `t` is exact against `s3` unconditionally and against `s` under the one
    byte-frame premise `RegionAgreement s0 s3 vault.dataPtr PvOff.size` over the CPI window, which
    also contains the stack-only fee check and sweep preparation. Every phase fact of
    `takeover_handler_bound_phases` is re-exported so the premise can be discharged for these very
    states. No receipt is touched. -/
theorem handleVaultTakeoverLiquidate_exact {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t)
    (geometry : ∀ (n : UInt64) (vault : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr),
      Input.parseIxOnly input s = .ok (n, vault, ix, progId) s → SpanValid vault.dataPtr PvOff.size) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty count gap preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (w : Bool) (sGap s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      s.readU8 (entry.amm.dataPtr + OracleAmmMatcher.AmmOff.paused) = 1 ∧
      readPubkey s entry.amm.keyPtr = readPubkey s (pfl.dataPtr + PflOff.matcherCtx) ∧
      pvTakeoverSpotGap entry.amm.dataPtr entry.market.dataPtr entry.feed
        (s.readU64 (entry.market.dataPtr + MktOff.marketId)) s = .ok gap sGap ∧
      pvLegRawByMid victim.dataPtr (s.readU64 (entry.market.dataPtr + MktOff.marketId)) 0 sGap =
        .ok preRaw sGap ∧
      SymFrame (fun _ => False) s sGap ∧
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      RegionAgreement s s0 vault.dataPtr PvOff.size ∧
      VaultRec.read s0 vault.dataPtr = VaultRec.read s vault.dataPtr ∧
      cpiTakeoverLiquidateSigned perc accs qty vault.keyPtr bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr (s.readU64 (entry.market.dataPtr + MktOff.marketId)) gap
        (sGap.readU64 (fee.dataPtr + 64)) preRaw s1 = .ok postFee s2 ∧
      ((postFee > sGap.readU64 (fee.dataPtr + 64) ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - sGap.readU64 (fee.dataPtr + 64))
          vault.keyPtr bump 1 0 0 u = .ok () s3) ∨
        (¬ postFee > sGap.readU64 (fee.dataPtr + 64) ∧ s3 = s2)) ∧
      takeoverFinish vault pfl (sGap.readU64 (fee.dataPtr + 64)) postFee s3 = .ok () t ∧
      AccountView.isWritable vault s3 = .ok w s3 ∧
      VaultRec.read t vault.dataPtr = takeoverVault (VaultRec.read s3 vault.dataPtr) w
        (takeoverGained (sGap.readU64 (fee.dataPtr + 64)) postFee) ∧
      (RegionAgreement s0 s3 vault.dataPtr PvOff.size →
        VaultRec.read t vault.dataPtr = takeoverVault (VaultRec.read s vault.dataPtr) w
          (takeoverGained (sGap.readU64 (fee.dataPtr + 64)) postFee)) := by
  obtain ⟨vault, pfl, perc, fee, victim, trail, accs, qty, count, gap, preRaw, bump, postFee,
    sGap, s0, s1, s2, s3, entry, paused, matcher, spot, gapFrame, raw, countEq, stack, trailing,
    pointers, prep, handler, linked, market, liquidate, feeCheck, sweep, finish⟩ :=
    takeover_handler_bound_phases room hi run
  have span := geometry _ _ _ _ entry.parsed
  have pre : RegionAgreement s s0 vault.dataPtr PvOff.size := ⟨span, fun x hx => prep x fun h =>
    h.elim (fun low => by
      have := span.1
      unfold inSpan at hx
      omega) id⟩
  have preRec := VaultRec.read_same (Kept.of_region pre)
  obtain ⟨w, writable, exact⟩ := takeoverFinish_exact span finish
  exact ⟨vault, pfl, perc, fee, victim, trail, accs, qty, count, gap, preRaw, bump, postFee, w,
    sGap, s0, s1, s2, s3, entry, paused, matcher, spot, raw, gapFrame, countEq, stack, trailing,
    pointers, prep, handler, linked, market, pre, preRec, liquidate, feeCheck, sweep, finish,
    writable, exact, fun window => by
      rw [exact, VaultRec.read_same (Kept.of_region window), preRec]⟩

end Percolator.Verify.AbstractExactVaultSpecTakeover

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactVaultSpecTakeover."
