import Percolator.Verify.TypedOutageExit
import LeanSVM.Verify.Hygiene

/-!
Structured compiled `Core.dispatch` trace predicates retaining exact account metas, signer lists,
instruction bytes, explicit opcode bytes, `Core.dispatch = .ok () t` equations, and committed
intermediate chains (`commitTx`), together with projections down to `ProgramAgaveTrace` (`AT`).
-/

namespace Percolator.Verify.TypedExactTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator
open Percolator.Verify.TypedOutageExit (AT agaveStep_of_dispatch_ok)

/-- One compiled `Core.dispatch` transaction step retaining exact account metas, signer list,
instruction bytes, explicit opcode byte, `Core.dispatch = .ok () t`, exact `commitTx`, and
the `ProgramAgaveStep` witness. -/
structure CompiledTxStep
    (pid : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) (op : UInt8)
    (c c' : Chain) : Prop where
  agave : ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners
    allowedInboundPdas matcherIxGuard c c' signers
  bounds : AgaveTxBounds c metas signers ix
  ixNonEmpty : 1 ≤ ix.size
  opcode : byteArrayRead ix 0 = op
  dispatched : ∃ t, Core.dispatch ACC_MEM_LO (serializeTx c metas signers ix pid) = .ok () t ∧
    c' = commitTx c metas signers t

/-- One slot-advancing `Chain` clock tick retaining monotonicity and account preservation. -/
structure CompiledTickStep
    (pid : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop)
    (c c' : Chain) : Prop where
  agave : ProgramAgaveStep pid Core.dispatch isOffCurve isProgPda allowedSigners
    allowedInboundPdas matcherIxGuard c c' []
  slotLe : c.slot ≤ c'.slot
  acctsEq : c'.accts = c.accts

/-- An ordered sequence of compiled `Core.dispatch` transactions retaining every step's exact
`(metas, signers, ix, op)`, intermediate committed chain, `Core.dispatch = .ok () t`, and
`ProgramAgaveStep`. -/
inductive CompiledTxSeq
    (pid : Pubkey) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) :
    List (List TxAccMeta × List Pubkey × ByteArray × UInt8) → Chain → Chain → Prop where
  | nil (c : Chain) :
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard [] c c
  | cons {metas signers ix op rest c c₁ c₂} :
      CompiledTxStep pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        metas signers ix op c c₁ →
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        rest c₁ c₂ →
      CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        ((metas, signers, ix, op) :: rest) c c₂

theorem CompiledTxStep.toAT
    {pid : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {op : UInt8}
    {c c' : Chain}
    (h : CompiledTxStep pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      metas signers ix op c c') :
    AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c' :=
  .single h.agave

theorem CompiledTickStep.toAT
    {pid : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop} {c c' : Chain}
    (h : CompiledTickStep pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      c c') :
    AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c' :=
  .single h.agave

theorem CompiledTxSeq.toAT
    {pid : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {steps : List (List TxAccMeta × List Pubkey × ByteArray × UInt8)} {c c' : Chain}
    (h : CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      steps c c') :
    AT pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c c' := by
  induction h with
  | nil c => exact .refl c
  | cons hStep _ ih => exact hStep.toAT.trans ih

theorem CompiledTxSeq.append
    {pid : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {xs ys : List (List TxAccMeta × List Pubkey × ByteArray × UInt8)} {a b c : Chain}
    (hx : CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      xs a b)
    (hy : CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      ys b c) :
    CompiledTxSeq pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (xs ++ ys) a c := by
  induction hx with
  | nil => exact hy
  | cons hStep _ ih => exact .cons hStep (ih hy)

theorem CompiledTxStep.ofPermissionless
    {pid : Pubkey} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {metas : List TxAccMeta} {ix : ByteArray} {op : UInt8} {c c' : Chain} {t : SvmState}
    (bounds : AgaveTxBounds c metas [] ix)
    (hDisp : Core.dispatch ACC_MEM_LO (serializeTx c metas [] ix pid) = .ok () t)
    (hComm : c' = commitTx c metas [] t)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = op) :
    CompiledTxStep pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      metas [] ix op c c' where
  agave := hComm ▸ agaveStep_of_dispatch_ok bounds hDisp (by simp)
  bounds := bounds
  ixNonEmpty := hLen
  opcode := hOp
  dispatched := ⟨t, hDisp, hComm⟩

#print axioms CompiledTxStep.toAT
#print axioms CompiledTxSeq.toAT
#print axioms CompiledTxStep.ofPermissionless

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedExactTrace."

end Percolator.Verify.TypedExactTrace
