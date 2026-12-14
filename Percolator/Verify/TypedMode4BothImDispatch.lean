import Percolator.Verify.TypedMode4BothImOp23
import Percolator.Verify.TypedMode4FlipWitness

/-!
Top-level Issue #159 verification leaf:
- `TypedMode4BothIm`: `tradeNettedCore_bothIm` and `tradeNettedCore_flip_or_grow_im`
- `TypedMode4BothImOp11`: `tradeDispatch_bothIm`, `handleTrade_bothIm`, `dispatch_op11_bothIm`
- `TypedMode4BothImOp23`: `MatcherSettlementBothIm`, `handleTradeWithMatcher_bothIm`,
  `dispatch_op23_bothIm`
- `TypedMode4FlipWitness`: concrete kernel-verified mode-4 flip witness (`q = 7_000_000`
  rejects with `PErr.insufficientMargin`, `q = 6_000_000` accepts with BOTH buyer & seller
  satisfying `PortImOk`)
- `entrypoint_op11_bothIm` / `entrypoint_op23_bothIm`: full `Core.entrypoint` lifts.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedMode4BothImDispatch

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedTradeWire3
open Percolator.Verify.TypedMode4BothImOp11 Percolator.Verify.TypedMode4BothImOp23

private theorem dispatch_of_entrypoint {s sPost : SvmState}
    (hEntry : Core.entrypoint ACC_MEM_LO s = (0, sPost)) :
    Core.dispatch ACC_MEM_LO s = .ok () sPost := by
  unfold Core.entrypoint SolanaM.runEntry at hEntry
  cases hD : Core.dispatch ACC_MEM_LO s with
  | ok u s' =>
    rw [hD] at hEntry
    cases hEntry
    cases u
    rfl
  | err code s' =>
    rw [hD] at hEntry
    have hCode : (if code == 0 then Err.customBase else code) = 0 :=
      congrArg Prod.fst hEntry
    by_cases h0 : code = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte] at hCode
      exact absurd hCode (by decide)
    · have hNe : (code == 0) = false := beq_false_of_ne h0
      simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hCode
      exact absurd hCode h0

/-- **Compiled `Core.entrypoint` Op 11 (`IxOp.trade`) lift** (Issue #159). -/
theorem entrypoint_op11_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.trade)
    (hEntry : Core.entrypoint ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = (0, sPost)) :
    Op11BothImPost (fullBundle hB progId) sPost :=
  dispatch_op11_bothIm hB hOp (dispatch_of_entrypoint hEntry)

/-- **Compiled `Core.entrypoint` Op 23 (`IxOp.tradeWithMatcher`) lift** (Issue #159). -/
theorem entrypoint_op23_bothIm {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {sPost : SvmState}
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hOp : (serializeTxWithCpi c metas signers ix progId hCpi).readU8
      (afterAccsPtr ACC_MEM_LO (fullBundle hB progId).specs + 8) = IxOp.tradeWithMatcher)
    (hEntry : Core.entrypoint ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = (0, sPost)) :
    ∃ (k reqSeq : UInt64) (request args : Ptr) (beforeCpi afterCpi settlePre : SvmState),
      1 ≤ k ∧ k ≤ MAX_LEGS ∧
      ((∃ extra : AccountView,
          cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
            extra ((fullBundle hB progId).slotPtr 3) request (((32 + k * 48) <<< 8) ||| 3)
            beforeCpi = .ok () afterCpi) ∨
        cpiCallMatcher ((fullBundle hB progId).slotPtr 4) ((fullBundle hB progId).slotPtr 5)
          0 0 request (((32 + k * 48) <<< 8) ||| 1) beforeCpi = .ok () afterCpi) ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).magic = MAGIC_MRET ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).status = 0 ∧
      (MatcherRetHeader.read afterCpi ((fullBundle hB progId).dataPtr 5)).seq = reqSeq ∧
      MatcherSettlementBothIm ((fullBundle hB progId).dataPtr 0)
        ((fullBundle hB progId).dataPtr 1) ((fullBundle hB progId).dataPtr 3) args k 0
        settlePre sPost :=
  dispatch_op23_bothIm hB hPol hOp (dispatch_of_entrypoint hEntry)

end Percolator.Verify.TypedMode4BothImDispatch

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMode4BothImDispatch."
