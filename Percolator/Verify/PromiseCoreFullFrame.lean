/-
  Percolator.Verify.PromiseCoreFullFrame
  Issues #139 (oracle-field frame) and #178 / #182 (bad-debt buffer provenance) over `Core.dispatch` for 20 of
  the 21 live Core opcodes: the 17 of `PromiseCoreOracleFrame` / `PromiseCoreBufferProvenance` plus ops 0
  (`InitDex`), 19 (`CloseAccount`) and 23 (`TradeWithMatcher`).
  PROVED here, for a serialized transaction on which `Core.dispatch` succeeds and a pre-existing `pid`-owned
  `Market` at key `k`:
  * `core_dispatch_oracle_field_frame_20`: `markPrice`, `lastOracleSlot`, `kLong`, `kShort` are unchanged, for
    every opcode except 4 (`UpdateOracle`) and 12.
  * `core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_20`: `cumBadDebtPaid` is unchanged, except ops 12, 13.
  * `core_dispatch_nonbankrupt_preserves_buffer_20`: `buffer` is unchanged, except ops 12, 13, 16, 17, 24, 25.
  ASSUMED: `AgaveTxBounds`, `CpiPolicyAgave pid hCpi`, `pid ≠ splToken2022ProgId`. For opcode 0 only, `hInit`
  (the Token-2022 guard of `initDex_effect`). For opcode 19 only, `hClose : k ≠ metas[0].key`, which excludes
  exactly the account being closed (so a portfolio close excludes no `Market`).
  NOT COVERED: ALL of opcode 12 (`Liquidate`), solvent `mode = 1` included. Its fee-transfer CPI needs the
  caller metadata carried through the settlement kernels, which no leaf proves yet. These are therefore NOT
  21-of-21 theorems and are not named as such.
-/
import Percolator.Verify.PromiseCoreMatcherTrade
import Percolator.Verify.PromiseCoreBufferProvenance

namespace Percolator.Verify.PromiseCoreFullFrame

open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreKernelFootprints
open Percolator.Verify.PromiseCoreOracleFrame Percolator.Verify.PromiseCoreBufferProvenance
open Percolator.Verify.PromiseCoreSlotFootprints Percolator.Verify.TypedToken2022Guard
open Percolator.Verify.PromiseCoreMatcherTrade

section
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas sg ix)
  (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
  (run : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
  {k : Pubkey} {a : ChainAcct} (hOld : c.accts k = some a) (hMkt : IsMktAcct pid a)
  (hInit : byteArrayRead ix 0 = 0 → hCpi = defaultCpiHandler ∨ Token2022NoOwnerEscalation pid hCpi)
  (hClose : byteArrayRead ix 0 = 19 → ∀ h : 0 < metas.length, (metas[0]'h).key ≠ k)
include hB hPol run hOld hMkt hInit hClose

/-- Ops 0 (`InitDex`), 19 (`CloseAccount`) and 23 (`TradeWithMatcher`) keep, for every span list `F` disjoint
    from the solvent offsets `written`, the leading `u64` (`byteArrayReadU64` at the starting offset) of each
    span of `F` in the `Market` at `k`. The three headlines below only use 8-byte spans, where this is the
    whole field. -/
theorem newOps_keeps {written F : List FieldSpan} (hDisj : FieldSpan.allDisjoint F written = true)
    (hFit : ∀ w ∈ written, w.off.toNat + w.size.toNat ≤ 464) (hF8 : ∀ f ∈ F, 8 ≤ f.size.toNat)
    (hM : ∀ m x, SolventW m x → inFieldSpansOff written (x - m).toNat)
    (hop : byteArrayRead ix 0 ∈ ([0, 19, 23] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      ∀ f ∈ F, byteArrayReadU64 a'.data f.off.toNat = byteArrayReadU64 a.data f.off.toNat := by
  obtain ⟨op, hCode, hH⟩ := routeOK hB run
  cases op
  case initDex =>
    exact initDex_keeps hB hDisj hFit hF8 hOld hMkt hPol (hInit hCode) hH
  case closeAccount => exact closeAccount_keeps hB hDisj hFit hF8 hOld hMkt (hClose hCode) hH
  case tradeWithMatcher => exact tradeWithMatcher_keeps hB hDisj hFit hF8 hM hOld hMkt hH
  all_goals exact absurd (hCode ▸ hop) (by decide)

include hNe22

/-- Split an exclusion list: outside `[0, 19, 23]` and outside `l`, the opcode is outside the old list. -/
macro "old_ops " h:ident hop:ident : tactic => `(tactic| (
  intro m
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at m $h:ident $hop:ident
  simp only [$h:ident, $hop:ident, or_self] at m))

/-- **#139 oracle-field frame, 20 of 21 opcodes.** If `Core.dispatch` succeeds on a serialized transaction
    whose opcode is not 4 (`UpdateOracle`) and not 12 (`Liquidate`, not covered), the `Market` at `k` still
    exists after `commitTx` with the same owner and size and with `markPrice`, `lastOracleSlot`, `kLong` and
    `kShort` unchanged. Opcode 19 is covered for every `k` except the account it closes (`hClose`). -/
theorem core_dispatch_oracle_field_frame_20 (hop : byteArrayRead ix 0 ∉ ([4, 12] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').markPrice = (mktOf a).markPrice ∧ (mktOf a').lastOracleSlot = (mktOf a).lastOracleSlot ∧
      (mktOf a').kLong = (mktOf a).kLong ∧ (mktOf a').kShort = (mktOf a).kShort := by
  by_cases h : byteArrayRead ix 0 ∈ ([0, 19, 23] : List UInt8)
  · obtain ⟨a', hc, ho, hs, hf⟩ := newOps_keeps hB hPol run hOld hMkt hInit hClose (F := oracleF)
      (written := noOracleSpans) (by decide) (by decide) (by decide) (fun m x w => bankruptW_spans m x (by
        simp only [SolventW, BankruptW, OracleB, AcctB] at w ⊢
        omega)) h
    exact ⟨a', hc, ho, hs, hf ⟨Market.markPriceOff, 8⟩ (by decide), hf ⟨Market.lastOracleSlotOff, 8⟩ (by decide),
      hf ⟨Market.kLongOff, 8⟩ (by decide), hf ⟨Market.kShortOff, 8⟩ (by decide)⟩
  · exact core_dispatch_oracle_field_frame hB hPol hNe22 run (by old_ops h hop) hOld hMkt

/-- **#178 / #182, part 1, 20 of 21 opcodes.** For every opcode except 13 (`ClearDeadLeg`) and 12
    (`Liquidate`, not covered in ANY mode), the `Market` at `k` keeps `cumBadDebtPaid`. -/
theorem core_dispatch_nonbankrupt_preserves_cumBadDebtPaid_20
    (hop : byteArrayRead ix 0 ∉ ([12, 13] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').cumBadDebtPaid = (mktOf a).cumBadDebtPaid := by
  by_cases h : byteArrayRead ix 0 ∈ ([0, 19, 23] : List UInt8)
  · obtain ⟨a', hc, ho, hs, hf⟩ := newOps_keeps hB hPol run hOld hMkt hInit hClose
      (F := [⟨Market.cumBadDebtPaidOff, 8⟩]) (written := [⟨0, 456⟩]) (by decide) (by decide) (by decide)
      (fun m x w => ⟨⟨0, 456⟩, by decide, Nat.zero_le _, by
        simp only [SolventW, OracleB, AcctB] at w
        exact w.2.1⟩) h
    exact ⟨a', hc, ho, hs, hf ⟨Market.cumBadDebtPaidOff, 8⟩ (by decide)⟩
  · exact core_dispatch_nonbankrupt_preserves_cumBadDebtPaid hB hPol hNe22 run hOld hMkt (by old_ops h hop)

/-- **#178 / #182, part 2, 20 of 21 opcodes.** For every opcode except 13, 16, 17, 24, 25 and 12
    (`Liquidate`, not covered in ANY mode), the `Market` at `k` keeps `buffer`. -/
theorem core_dispatch_nonbankrupt_preserves_buffer_20
    (hop : byteArrayRead ix 0 ∉ ([12, 13, 16, 17, 24, 25] : List UInt8)) :
    ∃ a', (commitTx c metas sg post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data.size = a.data.size ∧
      (mktOf a').buffer = (mktOf a).buffer := by
  by_cases h : byteArrayRead ix 0 ∈ ([0, 19, 23] : List UInt8)
  · obtain ⟨a', hc, ho, hs, hf⟩ := newOps_keeps hB hPol run hOld hMkt hInit hClose
      (F := [⟨Market.bufferOff, 8⟩]) (written := [⟨0, 400⟩, ⟨408, 48⟩]) (by decide) (by decide) (by decide)
      (fun m x w => by
        simp only [SolventW, OracleB, AcctB] at w
        by_cases lt : (x - m).toNat < 400
        · exact ⟨⟨0, 400⟩, by decide, Nat.zero_le _, lt⟩
        · exact ⟨⟨408, 48⟩, by decide, show 408 ≤ _ by omega, show _ < 408 + 48 by omega⟩) h
    exact ⟨a', hc, ho, hs, hf ⟨Market.bufferOff, 8⟩ (by decide)⟩
  · exact core_dispatch_nonbankrupt_preserves_buffer hB hPol hNe22 run hOld hMkt (by old_ops h hop)
end

end Percolator.Verify.PromiseCoreFullFrame
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreFullFrame."
