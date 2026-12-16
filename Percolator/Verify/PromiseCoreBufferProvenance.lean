/-
  Percolator.Verify.PromiseCoreBufferProvenance
  Issues #178 / #182 (bad-debt buffer provenance) over `Core.dispatch`, as two instances of
  `PromiseCoreOracleFrame.core_dispatch_keeps`.
  PROVED here, for a serialized transaction on which `Core.dispatch` succeeds:
  * `core_dispatch_nonbankrupt_preserves_cumBadDebtPaid`: every pre-existing `pid`-owned `Market` keeps
    `cumBadDebtPaid`, for every covered opcode except 13 (`ClearDeadLeg`).
  * `core_dispatch_nonbankrupt_preserves_buffer`: it keeps `buffer`, for every covered opcode except 13,
    16 (`ResolveMarket`), 17 (`ClaimResolved`), 24 (`DepositBuffer`) and 25 (`WithdrawBuffer`).
  ASSUMED: `AgaveTxBounds`, `CpiPolicyAgave pid hCpi` and `pid ≠ splToken2022ProgId`.
  NOT COVERED: opcodes 0, 19, 23, and ALL of opcode 12 (`Liquidate`). In particular the solvent `mode = 1`
  liquidation, which the source never lets charge the buffer, is excluded here together with `mode = 0`.
-/
import Percolator.Verify.PromiseCoreOracleFrame

namespace Percolator.Verify.PromiseCoreBufferProvenance

open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.PromiseCoreOracleFrame

/-- A one-field frozen list is kept as soon as that field is. -/
theorem single_kept {d d' : ByteArray} {o : UInt64}
    (e : byteArrayReadU64 d' o.toNat = byteArrayReadU64 d o.toNat) :
    ∀ f ∈ [(⟨o, 8⟩ : FieldSpan)], byteArrayReadU64 d' f.off.toNat = byteArrayReadU64 d f.off.toNat :=
  fun _ hf => List.mem_singleton.mp hf ▸ e

/-- Market bytes below `cumBadDebtPaid` (offset 456). -/
def BelowCumW (m x : Ptr) : Prop := (x - m).toNat < 456
/-- Market bytes below `cumBadDebtPaid` and outside `buffer` (offsets 400..408). -/
def NoBufferW (m x : Ptr) : Prop := (x - m).toNat < 400 ∨ (408 ≤ (x - m).toNat ∧ (x - m).toNat < 456)

section
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
  (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
  (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
  {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a)
include hB hPol hNe22 run hOld hMkt

/-- **#178 / #182, part 1.** If `Core.dispatch` succeeds on a serialized transaction whose opcode is not 13
    (`ClearDeadLeg`) and not one of the four opcodes this layer does not cover (0, 12, 19, 23), every
    pre-existing `pid`-owned `Market` still exists after `commitTx` with `cumBadDebtPaid` unchanged. -/
theorem core_dispatch_nonbankrupt_preserves_cumBadDebtPaid
    (hop : byteArrayRead ix 0 ∉ ([0, 12, 13, 19, 23] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid := by
  have keep : MarketsKeep pid [⟨Market.cumBadDebtPaidOff, 8⟩] c (commitTx c metas sg post) :=
    core_dispatch_keeps (N := BelowCumW) (written := [⟨0, 456⟩]) hB hPol hNe22 (by decide) (by decide) (by decide)
      (fun m x h => ⟨⟨0, 456⟩, by decide, Nat.zero_le _, h⟩) (fun o hc => ?_) run
  · obtain ⟨a', hc, ho, hs, h⟩ := keep k a hOld hMkt
    exact ⟨a', hc, ho, hs, h ⟨Market.cumBadDebtPaidOff, 8⟩ (by decide)⟩
  · cases o
    all_goals first
      | exact (hop (hc ▸ by decide)).elim
      | exact trivial
      | exact fun d d' i r h => single_kept (congrArg Market.cumBadDebtPaid h)
      | exact fun d d' v h => single_kept (congrArg Market.cumBadDebtPaid h)
      | (intro m x h
         simp only [SolventW, SweepW, OracleUpdW, OracleB, AcctB, BelowCumW] at h ⊢
         omega)

/-- **#178 / #182, part 2.** If `Core.dispatch` succeeds on a serialized transaction whose opcode is not 13
    (`ClearDeadLeg`), 16 (`ResolveMarket`), 17 (`ClaimResolved`), 24 (`DepositBuffer`) or 25 (`WithdrawBuffer`),
    and not one of the four opcodes this layer does not cover (0, 12, 19, 23), every pre-existing `pid`-owned
    `Market` still exists after `commitTx` with `buffer` unchanged. -/
theorem core_dispatch_nonbankrupt_preserves_buffer
    (hop : byteArrayRead ix 0 ∉ ([0, 12, 13, 16, 17, 19, 23, 24, 25] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').buffer = (mktOf a).buffer := by
  have keep : MarketsKeep pid [⟨Market.bufferOff, 8⟩] c (commitTx c metas sg post) :=
    core_dispatch_keeps (N := NoBufferW) (written := [⟨0, 400⟩, ⟨408, 48⟩]) hB hPol hNe22 (by decide) (by decide)
      (by decide) (fun m x h => h.elim (fun h => ⟨⟨0, 400⟩, by decide, Nat.zero_le _, h⟩)
        fun h => ⟨⟨408, 48⟩, by decide, h.1, h.2⟩) (fun o hc => ?_) run
  · obtain ⟨a', hc, ho, hs, h⟩ := keep k a hOld hMkt
    exact ⟨a', hc, ho, hs, h ⟨Market.bufferOff, 8⟩ (by decide)⟩
  · cases o
    all_goals first
      | exact (hop (hc ▸ by decide)).elim
      | exact trivial
      | exact fun d d' i r h => single_kept (congrArg Market.buffer h)
      | (intro m x h
         simp only [SolventW, OracleUpdW, OracleB, AcctB, NoBufferW] at h ⊢
         omega)
end

end Percolator.Verify.PromiseCoreBufferProvenance
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreBufferProvenance."
