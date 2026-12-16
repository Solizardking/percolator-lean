import Percolator.Verify.AbstractOpenStepSettleMm
import Percolator.Verify.AbstractOpenStepLiqPrefix

namespace Percolator.Verify.AbstractOpenStepLiqTx
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math LeanSVM.Verify.TxCommitFrame
open LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire2 Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId
open Percolator.Verify.AbstractCoreExactRules Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.TypedOpenEquityKernels Percolator.Verify.TypedOpenSettleEquity
open Percolator.Verify.AbstractLiqMode1Helpers2 Percolator.Verify.AbstractLiqMode1HeadlineA
open Percolator.Verify.AbstractOpenStepFrames Percolator.Verify.AbstractOpenStepReadback
open Percolator.Verify.AbstractOpenStepMatcherLoop Percolator.Verify.AbstractOpenStepRefreshClaim
open Percolator.Verify.AbstractOpenStepLiqHelpers Percolator.Verify.AbstractOpenStepLiqTail
open Percolator.Verify.AbstractOpenStepSettleMm Percolator.Verify.AbstractOpenStepLiqPrefix

/-- Optional `UInt8` instruction byte read matching `loadOptU8` at byte offset `off`. -/
def ixOptU8 (ix : ByteArray) (off : Nat) : UInt8 :=
  if off + 1 ≤ ix.size then byteArrayRead ix off else 0

/-- Optional `UInt64` little-endian instruction read matching `loadOptU64` at byte offset `off`. -/
def ixOptU64 (ix : ByteArray) (off : Nat) : UInt64 :=
  if off + 8 ≤ ix.size then byteArrayReadU64 ix off else 0

/-- Deterministic data pointer of transaction account slot `j` under standard Agave serialization. -/
abbrev txDataPtr (c : AccountDb) (metas : List TxAccMeta) (signers : List Pubkey) (j : Nat) : Ptr :=
  AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) j)

theorem liqUnpack_ixSlice {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler}
    {dex mkt pfl tok mint vault spl : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (bounds : AgaveTxBounds c metas signers ix)
    (unpack : LiquidateBaseAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok (dex, mkt, pfl, tok, mint, vault, spl, slice, pid)
        (serializeTxWithCpi c metas signers ix progId cpi)) :
    slice.ptr = afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8 ∧
    slice.len = UInt64.ofNat ix.size := by
  have hv := serializeTxWithCpi_valid_input_of_bounds c metas signers ix progId cpi bounds
  unfold LiquidateBaseAccs.unpack unpack7 at unpack
  obtain ⟨⟨_, _, _, _, _, _, _, sl, _⟩, s1, hp7, hrest⟩ := (bind_ok_iff ..).mp unpack
  obtain ⟨rfl, _, _, _, _, _, _, _, _, hSl, _, _⟩ := hv.parseStrict7_ok hp7
  obtain ⟨⟨⟩, _⟩ := (pure_ok_iff ..).mp hrest
  exact ⟨congrArg ByteSlice.ptr hSl, congrArg ByteSlice.len hSl⟩

theorem loadOptU8_ix_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler} {off : Nat} {v : UInt8}
    (bounds : AgaveTxBounds c metas signers ix) (hOff : off + 1 < 2 ^ 64)
    (h : loadOptU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)
      (UInt64.ofNat ix.size) (UInt64.ofNat off)
      (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok v (serializeTxWithCpi c metas signers ix progId cpi)) :
    v = ixOptU8 ix off := by
  have hB2 := bounds.2.2
  have hLt : UInt64.ofNat ix.size > UInt64.ofNat off ↔ off + 1 ≤ ix.size := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    exact Iff.rfl
  unfold loadOptU8 at h
  unfold ixOptU8
  by_cases hLe : off + 1 ≤ ix.size
  · rw [ite_eq_left (hLt.mpr hLe)] at h
    rw [ite_eq_left hLe, ← ChainLiveness.serializeTx_ix_readU8 c metas signers ix progId bounds off (by omega),
      ← serializeTxWithCpi_readU8]
    exact ((loadU8_ok_iff ..).mp h).1
  · rw [ite_eq_right (hLe ∘ hLt.mp)] at h
    rw [ite_eq_right hLe]
    exact ((pure_ok_iff ..).mp h).1

theorem loadOptU64_ix_eq {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {cpi : VerifyCpiHandler} {off : Nat} {v : UInt64}
    (bounds : AgaveTxBounds c metas signers ix) (hOff : off + 8 < 2 ^ 64)
    (h : loadOptU64 (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas signers) + 8)
      (UInt64.ofNat ix.size) (UInt64.ofNat off)
      (serializeTxWithCpi c metas signers ix progId cpi) =
      .ok v (serializeTxWithCpi c metas signers ix progId cpi)) :
    v = ixOptU64 ix off := by
  have hB2 := bounds.2.2
  have hGe : UInt64.ofNat ix.size ≥ UInt64.ofNat off + 8 ↔ off + 8 ≤ ix.size := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_add, show (8 : UInt64).toNat = 8 from rfl,
      UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  unfold loadOptU64 at h
  unfold ixOptU64
  by_cases hLe : off + 8 ≤ ix.size
  · rw [ite_eq_left (hGe.mpr hLe)] at h
    rw [ite_eq_left hLe, ← serializeTx_ix_readU64 bounds (fun _ _ => rfl) hLe, ← serializeTxWithCpi_readU64]
    exact ((loadU64_ok_iff ..).mp h).1
  · rw [ite_eq_right (hLe ∘ hGe.mp)] at h
    rw [ite_eq_right hLe]
    exact ((pure_ok_iff ..).mp h).1

private theorem liqRawClose_le (sf cap lock req rawB : UInt64) :
    (liqRawClose sf cap lock req rawB).toNat ≤ rawB.toNat := by
  unfold liqRawClose
  split
  · exact Nat.le_refl _
  · next h =>
    refine Nat.le_of_not_lt fun hlt => h ?_
    simp [UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt hlt)]

private theorem sideEffQtyNat_congr {M1 M2 : Market} {side : UInt8} {raw : UInt64}
    (hm : MktTradeFieldsEq M1 M2) : sideEffQtyNat M1 side raw = sideEffQtyNat M2 side raw := by
  unfold sideEffQtyNat
  rw [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1]

section
attribute [local irreducible] MarkSettleEquityRule

/-- **Issue #132 (step-indexed compiled `handleLiquidate` value theorem):**
Indexed directly by the real step `(c, metas, signers, ix, w.progId, cpi)` with the market read
from `c` at `metas[1].key`. Non-target open portfolios have `owner` and `data` unchanged, and the
liquidated victim's mode (`ixOptU8 ix 1`), requested qty (`ixOptU64 ix 2`), settled state
(`sIn`, `sSettle`), close qty (`liqRawClose`), shortfall (`sf`), fee base (`capital + lockedMm`),
and exact fee (`liqFeeExact`) are all pinned directly to the compiled execution and instruction bytes. -/
theorem handleLiquidate_step_equity
    {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {ownerKey pKey : Pubkey} {pre : ChainAcct} {post : SvmState}
    {cpi : VerifyCpiHandler}
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pKey)
    (lookup : c.accts pKey = some pre) (hNoSign : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () post) :
    ∃ after : ChainAcct, (commitTx c metas signers post).accts pKey = some after ∧
      ((after.owner = pre.owner ∧ after.data = pre.data) ∨
        ∃ (hM7 : 7 ≤ metas.length) (slotIdx curSlot sf liqFee : UInt64) (sIn sSettle : SvmState),
          let mkt := mktOf (c.acctOrEmpty (metas.get ⟨1, by omega⟩).key)
          let mode := ixOptU8 ix 1
          let reqQty := ixOptU64 ix 2
          let rawClose := liqRawClose sf (PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital
            (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm
            reqQty (legOf pre slotIdx.toNat).rawBasis
          let eqSettle := portfolioEquityState sSettle (txDataPtr c metas signers 2)
          let legEqSettle := legEquityState sSettle (txDataPtr c metas signers 2) slotIdx
          let feeBase := (PortfolioHeader.read sSettle (txDataPtr c metas signers 2)).capital.toNat +
            (Leg.read sSettle (legPtrAt (txDataPtr c metas signers 2) slotIdx)).lockedMm.toNat
          slotIdx.toNat < 8 ∧
          pKey = (metas.get ⟨2, by omega⟩).key ∧
          Core.Kernels.getClockSlot (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok curSlot sIn ∧
          findLegLoop (txDataPtr c metas signers 2) mkt.marketId 0 sIn = .ok slotIdx sIn ∧
          settleAndRefreshLeg (txDataPtr c metas signers 0) (txDataPtr c metas signers 1)
            (txDataPtr c metas signers 2) slotIdx curSlot (mode == 0) sIn = .ok sf sSettle ∧
          (mode = 0 ∨ mode = 1) ∧
          sf.toNat ≤ markLossNat mkt (legOf pre slotIdx.toNat) ∧
          rawClose.toNat ≤ (legOf pre slotIdx.toNat).rawBasis.toNat ∧
          feeBase ≤ legEqSettle ∧
          MarkSettleEquityRule mkt (legOf pre slotIdx.toNat) sf (portfolioEquity pre) eqSettle ∧
          MarkSettleEquityRule mkt (legOf pre slotIdx.toNat) sf (legEquity pre slotIdx.toNat) legEqSettle ∧
          (0 < sf.toNat ∨ legEqSettle < newMarginNat (legOf pre slotIdx.toNat) mkt mkt.mmBps) ∧
          liqFee.toNat = liqFeeExact (sideEffQtyNat mkt (legOf pre slotIdx.toNat).side rawClose)
            mkt.markPrice.toNat mkt.liqFeeBps.toNat feeBase ∧
          portfolioEquity after + liqFee.toNat = eqSettle ∧
          legEquity after slotIdx.toNat + liqFee.toNat = legEqSettle ∧
          (mode = 1 → sf = 0 ∧ legEqSettle < newMarginNat (legOf pre slotIdx.toNat) mkt mkt.mmBps) ∧
          (PortfolioInactiveZeroPnl pre → PortfolioInactiveZeroPnl after)) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId cpi
    (k := 2048) (by decide)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, idx,
    cur, mid, sf, fresh, liqFee, sIn, sSettle, sFresh, feeIn, feeOut,
    unpack, num, hModeLd, hReqLd, checks, md, pd, vm, hModeLe, hi, hSideIn, hRawIn,
    hClock, hMidL, input, loc, settle, refresh, steps,
    feeStep, metadata, hTrig, hFeeEq, bound, feeRun, tailRun⟩ := liq_prefix_exact_mpq room0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
        (liquidation_accounts bounds cpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨hSlPtr, hSlLen⟩ := liqUnpack_ixSlice bounds unpack
  rw [hSlPtr, hSlLen] at hModeLd hReqLd
  obtain rfl : mode = ixOptU8 ix 1 := loadOptU8_ix_eq bounds (by decide) hModeLd
  obtain rfl : reqQty = ixOptU64 ix 2 := loadOptU64_ix_eq bounds (by decide) hReqLd
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds cpi unpack checks md pd
  have hd : ∀ i, AccountView.dataPtr (b.slotPtr i) = b.dataPtr i := fun _ => rfl
  simp only [hd] at pf hSideIn hRawIn settle hTrig hFeeEq
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active : (Leg.read sIn (legPtrAt (b.dataPtr 2) idx)).active ≠ 0 :=
    (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, hActEq⟩ := o13_settle_cert pf hi roomIn active settle
  have hSAct : (Leg.read sSettle (legPtrAt (b.dataPtr 2) idx)).active ≠ 0 := hActEq ▸ active
  have mem : MemStackOr sSettle feeIn (fun _ => False) := refresh.1.trans_same feeStep.2.1
  have hEFeeIn := equity_eq_of_memStackOr pf.vp hi mem (fun _ _ bad => bad)
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 1200 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨hFeeP, hFeeL, hFeeAct, hFeeCl, foot, roomOut, keep⟩ := liq_fee_stage_equity P pf hnd policy hi roomFee cert
    (congrArg PortfolioHeader.capital hEFeeIn.1) (congrArg Leg.lockedMm (hEFeeIn.2.1 idx hi)) metadata bound vm feeRun
  obtain ⟨hTailP, hTailL, hTailCl, hM1Sf, ex, tail, extra⟩ := liq_tail_equity hOpen hNoSign P pf hnd hi
    ((hFeeAct.trans (congrArg Leg.active (hEFeeIn.2.1 idx hi))) ▸ hSAct) num foot roomOut tailRun
  obtain ⟨old, oldLookup, live, _⟩ := id hOpen
  cases Option.some.inj (oldLookup.symm.trans lookup)
  have ne0 : pKey ≠ b.key 0 := fun eq =>
    (by decide : MAGIC_DEX ≠ MAGIC_PORTFOLIO)
      (P.magD.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hD) ▸ live.2.2))
  have ne1 : pKey ≠ b.key 1 := fun eq =>
    (by decide : MAGIC_MARKET ≠ MAGIC_PORTFOLIO)
      (P.magM.symm.trans (Option.some.inj ((eq ▸ lookup).symm.trans P.hM) ▸ live.2.2))
  by_cases hTgt : pKey = b.key 2
  · have hFitP : PflOff.size.toNat ≤ (b.acct 2).data.size :=
      Nat.le_of_eq ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hP)).trans P.szP).symm
    have hHdr : AccMemUnchanged b.sPre post (b.slotPtr 2) 88 := fun x hx =>
      ((mem_clean foot (Nat.lt_of_lt_of_le (by decide) b.hLen) (b.hNonDup 2 (hnd 2)) (by decide)
          (Or.inr rfl) (Nat.le_add_right _ _) hx).trans (congrFun (b.sPreCpi_mem cpi) x)).symm.trans
        (mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le (by decide) b.hLen)
          (b.hNonDup 2 (hnd 2)) nofun (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
    obtain ⟨after, hLk, _, _, _, _, hEqPost, hLegEqPost, hCleanPost⟩ := commit_portfolio_read b (hnd 2) P.wP hFitP hHdr
    have hB2 : b.dataPtr (2 : Fin 7).val = b.dataPtr 2 := rfl
    rw [hB2] at hEqPost hLegEqPost hCleanPost
    obtain ⟨_, hLegsPre, hEqPre, hLegEqPre, hCleanPre⟩ := pre_portfolio_read b (hnd 2) hFitP
    have hPreEq : b.acct 2 = pre := acctOrEmpty_eq_of_lookup (hTgt ▸ lookup)
    rw [hPreEq, hB2] at hLegsPre hEqPre hLegEqPre hCleanPre
    have hInPre : MemStackOr b.sPre sIn (fun _ => False) :=
      (show MemStackOr b.sPre (b.sPreCpi cpi) (fun _ => False) from fun x _ =>
        congrFun (b.sPreCpi_mem cpi) x).trans_same input.1
    have hPIn := equity_eq_of_memStackOr pf.vp hi hInPre (fun _ _ b => b)
    have hSEq := settleAndRefreshLeg_equity pf hi roomIn settle
    obtain ⟨hCachedMm, hBpsSet, hSfLe0⟩ := settleAndRefreshLeg_cachedMm pf hi roomIn settle
    have hIdxOf : UInt64.ofNat idx.toNat = idx := UInt64.ofNat_toNat
    let M := mktOf (c.acctOrEmpty (metas.get ⟨1, Nat.lt_of_lt_of_le (by decide) b.hLen⟩).key)
    have hMktEq : Market.read sIn (b.dataPtr 1) = M :=
      (Market.read_eq_of_memStackOr pf.vm hInPre (fun _ _ b => b)).trans (pre_market_read b (hnd 1)
        (Nat.le_of_eq ((congrArg (·.data.size) (acctOrEmpty_eq_of_lookup P.hM)).trans P.szM).symm)).symm
    obtain rfl : mid = M.marketId := by
      unfold Market.get_marketId at hMidL
      exact ((loadU64_ok_iff ..).mp hMidL).1.trans (congrArg Market.marketId hMktEq)
    have hLegEq : Leg.read sIn (legPtrAt (b.dataPtr 2) idx) = legOf pre idx.toNat := by
      rw [hLegsPre idx.toNat hi, hIdxOf, hPIn.2.1 idx hi]
    rw [hMktEq, hLegEq] at hCachedMm hSfLe0
    rw [hCachedMm] at hTrig
    rw [Market.read_eq_of_memStackOr pf.vm refresh.1 (fun _ _ b => b), sideEffQtyNat_congr hSEq.2.2.2.2.1,
      hSEq.2.2.2.2.1.2.2.2.2.2.2.2.2, hBpsSet, hMktEq, hSideIn, hRawIn, hLegEq] at hFeeEq
    exact ⟨after, hTgt ▸ hLk, Or.inr ⟨b.hLen, idx, cur, sf, liqFee, sIn, sSettle,
      hi, hTgt, hClock, loc, settle,
      (Nat.le_one_iff_eq_zero_or_eq_one.mp (UInt8.le_iff_toNat_le.mp hModeLe)).imp
        UInt8.toNat_inj.mp UInt8.toNat_inj.mp,
      hSfLe0, liqRawClose_le sf _ _ _ _,
      Nat.le_add_right _ _,
      markSettle_rw hMktEq hLegEq (hPIn.2.2.1.trans hEqPre.symm) rfl hSEq.1,
      markSettle_rw hMktEq hLegEq (by rw [hPIn.2.2.2, hLegEqPre idx.toNat hi, hIdxOf]) rfl hSEq.2.1,
      hTrig, hFeeEq,
      (show _ = portfolioEquityState sSettle (b.dataPtr 2) by rw [hEqPost, hTailP, hFeeP, hEFeeIn.2.2.1]),
      (show _ = legEquityState sSettle (b.dataPtr 2) idx by
        rw [hLegEqPost idx.toNat hi, hIdxOf, hTailL, hFeeL, hEFeeIn.2.2.2]),
      fun hm1 => ⟨hM1Sf hm1, hTrig.resolve_left (hM1Sf hm1 ▸ by decide)⟩,
      fun hc =>
        let hcIn := (hCleanPre.mp hc).of_legs_eq hPIn.2.1
        hCleanPost.mpr (hTailCl (hFeeCl ((inactiveZero_of_single_slot hSEq.2.2.2.2.2.2.2
          (fun ha => absurd ha hSAct)
          (fun _ hr => hSEq.2.2.2.2.2.1 ▸ hcIn.2 idx hi active (hSEq.2.2.2.2.2.2.1 ▸ hr))
          hcIn).of_legs_eq hEFeeIn.2.1)))⟩⟩
  · obtain ⟨after, hLk, hO, hD⟩ := liq_non_target_dataUnchanged hOpen lookup hnd ne0 ne1 hTgt foot keep tail extra
    exact ⟨after, hLk, Or.inl ⟨hO, hD⟩⟩

end

end Percolator.Verify.AbstractOpenStepLiqTx

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenStepLiqTx."
