import Percolator.Verify.AbstractShareLedgerVaultOpsC
namespace Percolator.Verify.AbstractShareLedgerVaultOps
open LeanSVM LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.Verify.AbstractShareLedgerTrace
open Percolator.Verify.AbstractShareLedgerOps Percolator.Verify.AbstractShareLedgerVault
/-- Core liquidation cannot be SPL TransferChecked because its second resolved account is a market. -/
theorem vault_takeover_cpi_default_rejects {mem : Ptr → UInt8} {inv : CpiInvocation}
    (length : inv.dataLen = 10) (opcode : mem inv.dataPtr = IxOp.liquidate) (marketNot82 : ∀ dex market rest,
      resolveDefaultCpiInfos mem inv = some (dex :: market :: rest) → market.dataLen ≠ 82) :
    defaultCpiHandler mem inv = (1, mem) := by
  unfold defaultCpiHandler
  cases hRes : resolveDefaultCpiInfos mem inv with
  | none => rfl
  | some resolved =>
    extract_lets w0 w1 w2 w3 isSystem isSplTokenV1 validTokSize validMintSize execSplTransfer
      opSys amtSys newTxAlloc opSpl amtSpl decSpl authType newOpt lenOk
    cases isSystem
    · simp -zeta only [Bool.false_eq_true, ite_false]
      cases isSplTokenV1
      · rfl
      · simp -zeta [opSpl, opcode, IxOp.liquidate, length]
        cases resolved with
        | nil => rfl
        | cons dex rest =>
          cases rest with
          | nil => rfl
          | cons market tail =>
            cases tail with
            | nil => rfl
            | cons dst tail =>
              cases tail with
              | nil => rfl
              | cons auth tail => simp -zeta [validMintSize, marketNot82 dex market _ hRes]
    · simp -zeta only [ite_true, length, UInt64.reduceLT, ite_false]
      repeat' split
      all_goals rfl
/-- Successful callbacks whose payload the built-ins reject use the external policy. -/
theorem vault_rejected_cpi_external {progId : Pubkey} {hCpi : VerifyCpiHandler}
    {mem proposed : Ptr → UInt8} {inv : CpiInvocation} (env : CpiAgaveStrict progId hCpi)
    (reject : defaultCpiHandler mem inv = (1, mem)) (run : hCpi mem inv = (0, proposed)) :
    ¬ isSystemProgInv mem inv ∧ ¬ isSplTokenV1Inv mem inv := by
  have impossible (canonical : isSplTokenV1Inv mem inv ∨ isSystemProgInv mem inv) : False := by
    rw [env.policy.1 mem inv canonical, reject] at run
    exact (by decide : (1 : UInt64) ≠ 0) (Prod.mk.inj run).1
  exact ⟨fun system => impossible (Or.inr system), fun token => impossible (Or.inl token)⟩
/-- The two counter words occupy a span disjoint from the ledger and cooldown fields. -/
theorem vault_takeover_counter_disjoint {data off width : Ptr} (span : SpanValid data PvOff.size)
    (fit : off.toNat + width.toNat ≤ PvOff.size.toNat)
    (outside : off.toNat + width.toNat ≤ PvOff.totalTakeoverFees.toNat ∨
      PvOff.totalTakeoverFees.toNat + 16 ≤ off.toNat) :
    spansDisjoint (data + off) width (data + PvOff.totalTakeoverFees) 16 :=
  FrameAuto.fields_disjoint span fit (by decide) outside
/-- Counter-only writes retain magic, supply, cooldown and the pending-share aggregate. -/
theorem vault_takeover_counter_reads {data : Ptr} {s t : SvmState} (span : SpanValid data PvOff.size)
    (frame : MemStackOr s t (fun x => inSpan (data + PvOff.totalTakeoverFees) 16 x)) :
    t.readU32 (data + PvOff.magic) = s.readU32 (data + PvOff.magic) ∧
    t.readU64 (data + PvOff.totalShares) = s.readU64 (data + PvOff.totalShares) ∧
    t.readU64 (data + PvOff.withdrawDelaySlots) = s.readU64 (data + PvOff.withdrawDelaySlots) ∧
    t.readU64 (data + PvOff.totalPendingShares) = s.readU64 (data + PvOff.totalPendingShares) := by
  have clean {off width : Ptr} (fit : off.toNat + width.toNat ≤ PvOff.size.toNat)
      (apart : off.toNat + width.toNat ≤ PvOff.totalTakeoverFees.toNat ∨
        PvOff.totalTakeoverFees.toNat + 16 ≤ off.toNat) :
      ∀ x, inSpan (data + off) width x → ¬ inSpan (data + PvOff.totalTakeoverFees) 16 x := by
    intro x hit
    exact not_inSpan_of_spansDisjoint
      (vault_takeover_counter_disjoint (off := off) (width := width) span fit apart).symm hit
  exact ⟨frame.readU32_outside span (by decide) (clean (by decide) (by decide)),
    frame.readU64_outside span (by decide) (clean (by decide) (by decide)),
    frame.readU64_outside span (by decide) (clean (by decide) (by decide)),
    frame.readU64_outside span (by decide) (clean (by decide) (by decide))⟩
/-- Per-call writeback caps do not imply the original serialized-slot capacity bound. -/
theorem vault_repeated_cpi_growth_bound_gap :
    cpiWritebackDataLen 0 MAX_PERMITTED_DATA_INCREASE = MAX_PERMITTED_DATA_INCREASE ∧
    cpiWritebackDataLen MAX_PERMITTED_DATA_INCREASE (2 * MAX_PERMITTED_DATA_INCREASE) =
      2 * MAX_PERMITTED_DATA_INCREASE ∧
    ABI.maxPermittedDataIncrease < 2 * MAX_PERMITTED_DATA_INCREASE := by
  decide
end Percolator.Verify.AbstractShareLedgerVaultOps
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractShareLedgerVaultOps."
