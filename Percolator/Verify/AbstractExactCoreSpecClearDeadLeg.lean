import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import LeanSVM.Verify.Hygiene
/-!
# Exact factorization of `handleClearDeadLeg` (Op 13) (Issue #171, keystone)

`handleClearDeadLeg_run` steps the compiled handler ONCE: prefix context (`DMPCtx`), status check,
clock read, leg lookup, market-key check, the non-flat / positive-basis guard, and the optional
sibling-freshness block. It returns the found slot together with the exact kernel calls: the
`settleAndRefreshLeg … true` call from the post-clock state and the closing tail `o13Rest`
(`closeSingleLegSide`, flatten writes, `Market.sub_activeLegs`, `syncLegMargins`, `freeLegIfEmpty`).
Invariant towers consume `ClearRun` instead of re-running the handler byte by byte.
-/
namespace Percolator.Verify.AbstractExactCoreSpecClearDeadLeg
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition AbstractTradeWire1 AgaveAuto TxCommitFrame Classical
open AbstractExactCoreSpecRefreshLeg
local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

/-- Factorization of a successful `handleClearDeadLeg`: `sC` is the state after the prefix and the
    clock read (stack-only away from the CPI-staged input), `idx` the found leg slot. The body is
    the settle call from `sC`, a stack-only freshness block, and the closing tail `o13Rest` run with
    the leg's pre-settle `rawBasis` / `side` and the market's wind-down flag. -/
structure ClearRun (u : DMPCtx c metas signers ix w.progId) (hCpi : VerifyCpiHandler) (sPost : SvmState)
    (idx slot : UInt64) (sC : SvmState) : Prop where
  stack : MemStackOr (u.b.sPreCpi hCpi) sC (fun _ => False)
  room : StackRoom sC 2008
  hi : idx.toNat < 8
  status : (Market.read sC (u.b.dataPtr 1)).status = STATUS_ACTIVE ∨
    (Market.read sC (u.b.dataPtr 1)).status = STATUS_WINDDOWN
  find : findLegLoop (u.b.dataPtr 2) (Market.read sC (u.b.dataPtr 1)).marketId 0 sC = .ok idx sC
  active : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0
  market : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1
  side : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT
  raw : 0 < (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).rawBasis.toNat
  cert : TxCert (u.b.sPreCpi hCpi) sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)
  body : ∃ (sf : UInt64) (sMid s3 : SvmState),
    settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) idx slot true sC = .ok sf sMid ∧
    MemStackOr sMid s3 (fun _ => False) ∧ StackRoom s3 56 ∧
    o13Rest (u.b.dataPtr 1) (u.b.dataPtr 2) idx slot
      (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).rawBasis (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side
      ((Market.read sC (u.b.dataPtr 1)).status == STATUS_WINDDOWN) s3 = .ok () sPost

/-- Op 13 (`clearDeadLeg`), stepped once: every successful run factors as a `ClearRun`. -/
theorem handleClearDeadLeg_run (w : TypedWorld) (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.TradeAndLiqOps.handleClearDeadLeg ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ (u : DMPCtx c metas signers ix w.progId) (idx slot : UInt64) (sC : SvmState),
      ClearRun u hCpi sPost idx slot sC := by
  obtain ⟨u0, _, _, _, _, cert⟩ := handleClearDeadLeg_core_spec w bounds run
  unfold Core.TradeAndLiqOps.handleClearDeadLeg at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  have pf := u.pf
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by decide)
  svm_peel_step h
  have hSt0 := hg
  svm_peel_all h
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨clockMem, clockStep⟩ := o13_clock (room.mono (by decide)) clock
  have srC : StackRoom sC 2008 := StackStep.room_after room clockStep
  have hMktC : Market.read sC (u.b.dataPtr 1) = Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm clockMem fun _ _ hF => hF.elim
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hFirst⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hAct : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).active ≠ 0 := o10_first hFirst hi
  obtain ⟨_, sRm, hRm, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hEqMk, hEqRm⟩ := (requireKeyEq_ok_iff _ _ _ _ _).mp hRm
  subst sRm
  have hLegMk : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 :=
    hEqMk.trans (bundle_key_after_stackOnly 1 (u.hnd 1) clockMem)
  svm_peel_step h
  have hNeFlat : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side ≠ SIDE_FLAT := hg.1
  have hRawPos : 0 < (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).rawBasis.toNat :=
    UInt64.lt_iff_toNat_lt.mp hg.2
  obtain ⟨sf, mid, settle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, stack, _⟩ := o13_settle_cert pf hi (srC.mono (by decide)) hAct settle
  obtain ⟨s3, freshMem, freshStep, rest⟩ := o13_fresh_branch pf (input := ACC_MEM_LO)
    (mkt := u.b.slotPtr 1) (pfl := u.b.slotPtr 2) (progId := u.b.progIdPtr)
    (fData := AccountView.dataPtr (u.b.slotPtr 2)) (curSlot := slot)
    (o13_room srC stack (by decide)) h
  have sr3 : StackRoom s3 56 := o13_room srC (stack.trans freshStep) (by decide)
  have hStatus : (Market.read sC (u.b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read sC (u.b.dataPtr 1)).status = STATUS_WINDDOWN := by
    rw [hMktC]
    exact hSt0
  have hRest : o13Rest (u.b.dataPtr 1) (u.b.dataPtr 2) idx slot
      (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).rawBasis (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).side
      ((Market.read sC (u.b.dataPtr 1)).status == STATUS_WINDDOWN) s3 = .ok () sPost := by
    rw [hMktC]
    exact rest
  exact ⟨u, idx, slot, sC, ClearRun.mk clockMem srC hi hStatus find hAct hLegMk hNeFlat hRawPos cert
    ⟨sf, mid, s3, settle, freshMem, sr3, hRest⟩⟩

end Percolator.Verify.AbstractExactCoreSpecClearDeadLeg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecClearDeadLeg."
