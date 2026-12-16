import Percolator.Verify.AbstractExactCoreSpecLiqClose
import Percolator.Verify.AbstractExactCoreSpecLiqLeg
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of the `handleClearDeadLeg` tail and the `mode = 0` liquidation close (Issue #171)

`clearTail` is the compiled `handleClearDeadLeg` (`Op 13`) suffix after settlement, and
`handleClearDeadLeg_eq` factors the handler onto it by `rfl`. `clearTail_exact` pins its post-state
(the `#192` active cap-0 dust clear and the wind-down clear) and `mode0Phase_exact` pins the
`mode = 0` close of `handleLiquidate` (`Op 12`): wind-down close or active ADL, debit, slot release.
-/
namespace Percolator.Verify.AbstractExactCoreSpecLiqClear
open LeanSVM hiding getClockSlot
open LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecLiqClose
open Percolator.Verify.AbstractExactCoreSpecLiqLeg Percolator.Verify.TypedLiqPhases

/-- The `handleClearDeadLeg` suffix after settlement: side close, flatten, margin sync, slot release. -/
def clearTail (mData fData : Ptr) (slotIdx : UInt64) (side : UInt8) (rawB : UInt64) (wd : Bool)
    (curSlot : UInt64) : SolanaM Unit := do
  if side == SIDE_LONG then
    closeSingleLegSide mData Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd
  else
    closeSingleLegSide mData Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd
  Leg.set_side (legPtrAt fData slotIdx) SIDE_FLAT
  Leg.set_rawBasis (legPtrAt fData slotIdx) 0
  let _ ← Market.sub_activeLegs mData 1
  syncLegMargins mData fData slotIdx curSlot
  freeLegIfEmpty fData slotIdx

/-- Public restatement of the private dex / market / portfolio account gate of the Core handlers. -/
def checkDmp (dex mkt pfl : AccountView) (progId : Ptr) : SolanaM Unit := do
  requireWritable dex
  requireWritable mkt
  requireWritable pfl
  checkOwnedMagic dex progId Dex.size MAGIC_DEX PErr.invalidMagic
  checkOwnedMagic mkt progId Market.size MAGIC_MARKET PErr.invalidMagic
  checkOwnedMagic pfl progId PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic

/-- `handleClearDeadLeg` is its account prefix, settlement, and freshness check followed by `clearTail`. -/
theorem handleClearDeadLeg_eq (input : Ptr) : handleClearDeadLeg input = (do
    let (dex, mkt, pfl, _, progId) ← DexMarketPortfolioAccs.unpack input
    checkDmp dex mkt pfl progId
    let dData := AccountView.dataPtr dex
    let mData := AccountView.dataPtr mkt
    let fData := AccountView.dataPtr pfl
    Market.require_dex mData (AccountView.keyPtr dex) PErr.dexMismatch
    PortfolioHeader.require_dex fData (AccountView.keyPtr dex) PErr.dexMismatch
    let st ← Market.get_status mData
    SolanaM.require (st == STATUS_ACTIVE || st == STATUS_WINDDOWN) PErr.invalidStatus
    let curSlot ← getClockSlot
    let mid ← Market.get_marketId mData
    let slotIdx ← findLegLoop fData mid 0
    SolanaM.require (slotIdx < MAX_LEGS) PErr.legNotFound
    let lp := legPtrAt fData slotIdx
    Leg.require_market lp (AccountView.keyPtr mkt) PErr.marketMismatch
    let side ← Leg.get_side lp
    let rawB ← Leg.get_rawBasis lp
    SolanaM.require (side != SIDE_FLAT && rawB > 0) PErr.invalidSide
    let sf ← settleAndRefreshLeg dData mData fData slotIdx curSlot
    if sf > 0 then
      let n ← numAccounts input
      let mktArr ← stackAlloc 8
      storeU64 mktArr 0 mkt
      let tc := if n > 3 then n - 3 else 0
      let ts ← if tc > 0 then AccountView.nextCursor pfl else pure 0
      let freshCtx ← stackAlloc 40
      storeU64 freshCtx 0 progId
      storeU64 freshCtx 8 mktArr
      storeU64 freshCtx 16 1
      storeU64 freshCtx 24 ts
      storeU64 freshCtx 32 tc
      checkAllLegsFreshLoop fData freshCtx curSlot 0 false
    clearTail mData fData slotIdx side rawB (st == STATUS_WINDDOWN) curSlot) := rfl

variable {d m p : Ptr} {i : UInt64} {s0 s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- `closeSingleLegSide` never changes `activeLegs`. -/
theorem closeM_activeLegs (long wd : Bool) (N : Market) (rawB : UInt64) :
    (closeM long wd N rawB).activeLegs = N.activeLegs :=
  match long with
  | true => rfl
  | false => rfl

/-- `clearTail` refines `clearM` / `clearL`, the margin sync, and `freeL` exactly. -/
theorem clearTail_exact (pf : PFrame d m p) (hi : i.toNat < 8) (side : UInt8) (rawB : UInt64) (wd : Bool)
    (curSlot : UInt64) (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 56)
    (h : clearTail m p i side rawB wd curSlot s = .ok () s') :
    SlotPost d m p i s0 s' D (clearM (side == SIDE_LONG) wd M rawB)
      (syncH (clearM (side == SIDE_LONG) wd M rawB) H (clearL L))
      (freeL (syncL curSlot (clearM (side == SIDE_LONG) wd M rawB) H (clearL L))) ∧
    CloseOk (side == SIDE_LONG) wd M rawB ∧ 1 ≤ M.activeLegs.toNat := by
  have f := pf.leg hi
  unfold clearTail at h
  rw [← ite_bind_solana] at h
  bd
  obtain ⟨c, hsub, hcap, hred, st1⟩ := closeSingleLegSide_exact f (side == SIDE_LONG) wd rawB c
    (hSp.mono (by decide)) hk
  setL Leg.read_after_set_side
  have st1 := StackStep.of_sp st1 (storeU8_sp hk)
  setL Leg.read_after_set_rawBasis
  have st1 := StackStep.of_sp st1 (storeU64_sp hk)
  sbM Market.read_after_sub_activeLegs
  have st1 := StackStep.of_sp st1 (kSubU64At_sp hk)
  bd
  obtain ⟨c, -, -⟩ := syncLegMargins_exact pf hi curSlot c
    (MathSpecs.StackStep.room_after (need := 40) (k := 16) hSp st1) hk
  rw [closeM_activeLegs] at ro
  refine ⟨?_, ⟨hsub, hcap, hred⟩, ro⟩
  have q := (freeLegIfEmpty_exact pf hi (SlotPost.ofCtx pf hi c) h).1
  rw [closeM_activeLegs] at q
  exact q

/-- The `mode = 0` close of `handleLiquidate` refines `mode0M`, `debitM` / `debitL`, and `freeL` exactly. -/
theorem mode0Phase_exact (pf : PFrame d m p) (hi : i.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 128)
    (h : mode0Phase m p i side rawClose curSlot s = .ok () s') :
    SlotPost d m p i s0 s' D (debitM (mode0M side M rawClose) L rawClose)
      (syncH (debitM (mode0M side M rawClose) L rawClose) H (debitL L rawClose))
      (freeL (syncL curSlot (debitM (mode0M side M rawClose) L rawClose) H (debitL L rawClose))) ∧
    (if M.status = STATUS_WINDDOWN then CloseOk (side == SIDE_LONG) true M rawClose
      else AdlOk side M rawClose) ∧
    (L.rawBasis - rawClose = 0 → 1 ≤ (mode0M side M rawClose).activeLegs.toNat) := by
  have f := pf.leg hi
  unfold mode0Phase at h
  ctx_peel_step h
  rw [← ite_bind_solana, ← ite_bind_solana] at h
  bd
  have mid : ∃ st : SvmState, Ctx s0 st d m p (legPtrAt p i) D (mode0M side M rawClose) H L ∧
      (if M.status = STATUS_WINDDOWN then CloseOk (side == SIDE_LONG) true M rawClose
        else AdlOk side M rawClose) ∧ StackStep s st 40 ∧
      (debitLegRaw m p i rawClose curSlot >>= fun _ => freeLegIfEmpty p i) st = .ok () s' := by
    by_cases hw : M.status = STATUS_WINDDOWN
    · simp only [hw, beq_self_eq_true, ↓reduceIte, mode0M] at hk ⊢
      obtain ⟨c, hsub, hcap, hred, st1⟩ := closeSingleLegSide_exact f (side == SIDE_LONG) true rawClose c
        (hSp.mono (by decide)) hk
      exact ⟨_, c, ⟨hsub, hcap, hred⟩, st1.mono (by decide), h⟩
    · simp only [hw, beq_iff_eq, ↓reduceIte, mode0M] at hk ⊢
      obtain ⟨c, hL, hS, hno, hyes, st1⟩ := adlActive_exact f side rawClose c (hSp.mono (by decide)) hk
      exact ⟨_, c, ⟨hL, hS, hno, fun hb => ⟨(hyes hb).1, nofun, fun _ => (hyes hb).2⟩⟩, st1, h⟩
  obtain ⟨st, c, hg, st1, h⟩ := mid
  bd
  obtain ⟨c, hact, -⟩ := debitLegRaw_exact pf hi rawClose curSlot c
    (MathSpecs.StackStep.room_after (need := 40) (k := 40) (hSp.mono (by decide)) st1) hk
  exact ⟨(freeLegIfEmpty_exact pf hi (SlotPost.ofCtx pf hi c) h).1, hg, hact⟩

/-- The victim debit and slot release ending both `handleLiquidate` modes (`debitFreeK`) refine
    `debitM` / `debitL`, the margin sync, and `freeL` exactly. -/
theorem debitFreeK_exact (pf : PFrame d m p) (hi : i.toNat < 8) (rawClose curSlot : UInt64)
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (hSp : StackRoom s 40)
    (h : debitFreeK m p i rawClose curSlot s = .ok () s') :
    SlotPost d m p i s0 s' D (debitM M L rawClose) (syncH (debitM M L rawClose) H (debitL L rawClose))
      (freeL (syncL curSlot (debitM M L rawClose) H (debitL L rawClose))) ∧
    (L.rawBasis - rawClose = 0 → 1 ≤ M.activeLegs.toNat) := by
  unfold debitFreeK at h
  bd
  obtain ⟨c, hact, -⟩ := debitLegRaw_exact pf hi rawClose curSlot c hSp hk
  exact ⟨(freeLegIfEmpty_exact pf hi (SlotPost.ofCtx pf hi c) h).1, hact⟩

end Percolator.Verify.AbstractExactCoreSpecLiqClear

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecLiqClear."
