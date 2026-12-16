import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtLiqFeeStage
import Percolator.Verify.AbstractResolveDebtLiqFinish0
import Percolator.Verify.AbstractResolveDebtLiqFinish1
import Percolator.Verify.AbstractResolveDebtLiqPrefix
import Percolator.Verify.AbstractResolveDebtSlot
import Percolator.Verify.TypedLiqCrossState
import LeanSVM.Verify.Hygiene
/-!
# Op 12 (`liquidate`) preserves `DebtChainInv`, over the keystone prefix (Issue #171)

Same statement as the legacy `AbstractResolveDebtLiq.liquidate_preserves_debtChainInv`. The handler is
entered through the keystone factorization (`AbstractResolveDebtLiqPrefix.liq_prefix_debt`), the
mode byte through `liq_mode_eq_ix`, the victim settle through the step-free
`AbstractResolveDebtSlot.settle_svmPflLegs_step`, and the fee stage and both mode tails through
the keystone-derived `AbstractResolveDebtLiqFeeStage` / `AbstractResolveDebtLiqFinish0` / `...Finish1`.
-/
namespace Percolator.Verify.AbstractResolveDebtLiq
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open AbstractKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtSlot
open AbstractExactCoreSpecRefreshLeg
open AbstractResolveDebtT2FeeA AbstractResolveDebtT2F0 AbstractResolveDebtLiqPrefix
open AbstractResolveDebtLiqFeeStage AbstractResolveDebtLiqFinish0 AbstractResolveDebtLiqFinish1
/-- Op 12 (`liquidate`) preserves `DebtChainInv` with exact deterministic uncovered & saturation debt. -/
theorem liquidate_preserves_debtChainInv {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {sPost : SvmState} {pKeys : List Pubkey} {U : Pubkey → Nat}
    (bounds : AgaveTxBounds c metas signers ix) (invW : w.Inv c)
    (inv : DebtChainInv w.progId c pKeys U)
    (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (signer : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.VaultSeedScope .liquidate metas)
    (run : LiveOp.liquidate.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    let stRec : DebtStepRec :=
      { kind := .live .liquidate, pre := c, post := commitTx c metas signers sPost,
        metas := metas, ix := ix }
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  intro stRec
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 2048) (by omega)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB, i,
      cur, mid, shortfall, fresh, sIn, sSettle, sFresh, parsed, hModeLoad, hMidEq, hLM, hSideEq, hRawEq⟩ :=
    liq_prefix_debt room0 (fun _ _ _ _ _ _ _ _ _ hu hc hm hp =>
      (liquidation_accounts bounds hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  obtain ⟨unpack, num, checks, md, pd, vm, _, hModeLe, hi, hSideNeFl, hRawPos, _, input, loc, settle, refresh,
    steps, _, liqFee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ :=
    liquidation_accounts bounds hCpi unpack checks md pd
  have hModeByte : mode = if 2 ≤ ix.size then byteArrayRead ix 1 else 0 :=
    TypedLiqCrossState.liq_mode_eq_ix bounds unpack hModeLoad
  have roomIn : StackRoom sIn 56 := input.2.room_after (need := 56) (room0.mono (by omega))
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, act2⟩ := o13_settle_cert pf hi roomIn active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have act : (Leg.read feeIn (legPtrAt (b.dataPtr 2) i)).active ≠ 0 := by
    have hLi : Leg.read feeIn (legPtrAt (b.dataPtr 2) i) = Leg.read sSettle (legPtrAt (b.dataPtr 2) i) := legs i hi
    rw [hLi]
    exact act2 ▸ active
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have roomFee : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨_, _, FS⟩ := fee_stage P pf hnd invW policy h22 signer scope hi roomFee cert act
    (congrArg PortfolioHeader.capital header) (congrArg Leg.lockedMm (legs i hi)) metadata bound vm feeRun
  obtain ⟨feeMktEq, feeLegPos, ds, FA⟩ := debt_fee_stage P pf hnd policy h22 hi roomFee cert metadata vm feeRun
  have hMktIn : Market.read sIn (b.dataPtr 1) = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm input.1 fun _ _ f => f
  have hPflIn := pfl_read_frame pf input.1 fun _ _ f => f
  have hMktFeeIn : Market.read feeIn (b.dataPtr 1) = Market.read sSettle (b.dataPtr 1) :=
    Market.read_eq_of_memStackOr pf.vm mem fun _ _ f => f
  have hPreM : mktOf P.oM = Market.read (b.sPreCpi hCpi) (b.dataPtr 1) :=
    P.rdM.trans (dmp_mkt_mem (b.sPreCpi_mem hCpi) _).symm
  have oldP : b.acct 2 = P.oP := acctOrEmpty_eq_of_lookup P.hP
  have hPreH : pflOf P.oP = PortfolioHeader.read (b.sPreCpi hCpi) (b.dataPtr 2) := by
    have h1 := (portfolioLayout.readBytes_pre b (i := 2) (hnd 2) (size_le P.hP P.szP)).1
    rw [oldP] at h1
    exact h1.trans (PortfolioHeader.read_eq_of_mem_agree (pf.vp.mono (by decide))
      (fun x _ => (congrFun (b.sPreCpi_mem hCpi) x).symm))
  have hPreLegs : ∀ j < 8, Leg.read (b.sPreCpi hCpi) (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legOf P.oP j :=
    fun j hj => by
      have h1 := (portfolioLayout.readBytes_pre b (i := 2) (hnd 2) (size_le P.hP P.szP)).2.1 j hj
      rw [oldP] at h1
      exact (AbstractExactCoreSpecRefreshLeg.leg_read_mem (b.sPreCpi_mem hCpi) _).trans h1.symm
  have hInLegs : ∀ j < 8, Leg.read sIn (legPtrAt (b.dataPtr 2) (UInt64.ofNat j)) = legOf P.oP j := fun j hj => by
    have hj64 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    exact (hPflIn.2 (UInt64.ofNat j) hj64).trans (hPreLegs j hj)
  have hKey1In : readPubkey sIn (AccountView.keyPtr (b.slotPtr 1)) = b.key 1 :=
    AbstractExactCoreSpecRefreshLeg.bundle_key_after_stackOnly (b := b) (hCpi := hCpi) (i := 1) (hnd 1) input.1
  have hLegMk : (Leg.read sIn (legPtrAt (b.dataPtr 2) i)).market = b.key 1 :=
    ((Leg.require_market_ok_iff ..).mp hLM).1.trans hKey1In
  have hMidEq' : mid = (Market.read sIn (b.dataPtr 1)).marketId := hMidEq
  have hFindIdx : findLegIdx P.oP (mktOf P.oM).marketId = some i.toNat := by
    rw [hPreM, ← hMktIn, ← hMidEq']
    exact findLegLoop_eq_findLegIdx loc hi hInLegs
  have hWfIn : ∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read sIn (legPtrAt (b.dataPtr 2) j)) := by
    intro j hj
    have hOf : UInt64.ofNat j.toNat = j := UInt64.ofNat_toNat
    have hE := hInLegs j.toNat hj
    rw [hOf] at hE
    rw [hE]
    exact inv.2.2.1 (b.key 2) P.oP P.hP ⟨P.ownP, P.szP, P.magP⟩ j.toNat hj
  have hSideOr : side = SIDE_LONG ∨ side = SIDE_SHORT :=
    (hSideEq ▸ (hWfIn i hi).1).elim Or.inl fun h2 => h2.elim Or.inr fun hF => absurd hF hSideNeFl
  have hSvmIn : ∀ mk', svmPflLegs mk' sIn (b.dataPtr 2) = svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2) := fun mk' => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj =>
      hPflIn.2 (UInt64.ofNat j) (by
        have hj8 : j < 8 := List.mem_range.mp hj
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj8))
  have hSvmFeeIn : ∀ mk', svmPflLegs mk' feeIn (b.dataPtr 2) = svmPflLegs mk' sSettle (b.dataPtr 2) := fun mk' => by
    unfold svmPflLegs
    exact congrArg (List.filter _) (List.map_congr_left fun j hj =>
      legs (UInt64.ofNat j) (by
        have hj8 : j < 8 := List.mem_range.mp hj
        rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        exact hj8))
  have hPreToFee : ∀ ext,
      MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++ ext) (U (b.key 1)) →
      MktDebtOk (Market.read feeOut (b.dataPtr 1)) (svmPflLegs (b.key 1) feeOut (b.dataPtr 2) ++ ext)
        (U (b.key 1) + (if mode == 0 then legUncoveredDebt (mktOf P.oM) (pflOf P.oP) (legOf P.oP i.toNat) else 0) +
          refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat)) ∧
      MktPosFieldsEq (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) (Market.read feeOut (b.dataPtr 1)) ∧
      LegPosFieldsEq (Leg.read sIn (legPtrAt (b.dataPtr 2) i)) (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)) ∧
      (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read feeOut (b.dataPtr 1)) side ∧
      (∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read feeOut (legPtrAt (b.dataPtr 2) j))) ∧
      (∀ mk' M', mk' ≠ b.key 1 →
        sideRaw SIDE_LONG (svmPflLegs mk' feeOut (b.dataPtr 2)) =
          sideRaw SIDE_LONG (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        sideRaw SIDE_SHORT (svmPflLegs mk' feeOut (b.dataPtr 2)) =
          sideRaw SIDE_SHORT (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        unrealLong M' (svmPflLegs mk' feeOut (b.dataPtr 2)) =
          unrealLong M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        unrealShort M' (svmPflLegs mk' feeOut (b.dataPtr 2)) =
          unrealShort M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2))) := by
    intro ext ok0
    have okIn : MktDebtOk (Market.read sIn (b.dataPtr 1)) (svmPflLegs (b.key 1) sIn (b.dataPtr 2) ++ ext)
        (U (b.key 1)) := by
      rw [hMktIn, hSvmIn]
      exact ok0
    obtain ⟨_, hOkS, hMPosS, _, hLPosS, hSetS, hOthS, hOtherS⟩ :=
      AbstractResolveDebtSlot.settle_svmPflLegs_step pf hi roomIn active hLegMk (hWfIn i hi).1 settle okIn
    have hLegInEq : Leg.read sIn (legPtrAt (b.dataPtr 2) i) = legOf P.oP i.toNat := by
      simpa only [UInt64.ofNat_toNat] using hInLegs i.toNat hi
    have hMktInEq : Market.read sIn (b.dataPtr 1) = mktOf P.oM := hMktIn.trans hPreM.symm
    have hHdrInEq : PortfolioHeader.read sIn (b.dataPtr 2) = pflOf P.oP := hPflIn.1.trans hPreH.symm
    have hOkS' : MktDebtOk (Market.read sSettle (b.dataPtr 1)) (svmPflLegs (b.key 1) sSettle (b.dataPtr 2) ++ ext)
        (U (b.key 1) + (if mode == 0 then legUncoveredDebt (mktOf P.oM) (pflOf P.oP) (legOf P.oP i.toNat) else 0) +
          refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat)) := by
      change MktDebtOk (Market.read sSettle (b.dataPtr 1)) (svmPflLegs (b.key 1) sSettle (b.dataPtr 2) ++ ext)
        (U (b.key 1) + (if mode == 0 then legUncoveredDebt (Market.read sIn (b.dataPtr 1))
            (PortfolioHeader.read sIn (b.dataPtr 2)) (Leg.read sIn (legPtrAt (b.dataPtr 2) i)) else 0) +
          refreshSatExcess (Market.read sIn (b.dataPtr 1)) (Leg.read sIn (legPtrAt (b.dataPtr 2) i))) at hOkS
      rwa [hMktInEq, hHdrInEq, hLegInEq] at hOkS
    have hFeeSums := svm_eq_of_legPos (mk := b.key 1) (M := Market.read feeIn (b.dataPtr 1)) feeLegPos
    have hOkFee : MktDebtOk (Market.read feeOut (b.dataPtr 1)) (svmPflLegs (b.key 1) feeOut (b.dataPtr 2) ++ ext)
        ((U (b.key 1) + if (mode == 0) = true then legUncoveredDebt (mktOf P.oM) (pflOf P.oP) (legOf P.oP i.toNat)
          else 0) + refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat)) := by
      rw [feeMktEq, hMktFeeIn]
      have hF1 := hFeeSums
      rw [hSvmFeeIn (b.key 1), hMktFeeIn] at hF1
      refine mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOkS'
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) hF1.1
      · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
        exact congrArg (· + _) hF1.2.1
      · simp only [unrealLong, sideUnreal_append]
        exact congrArg (· + _) hF1.2.2.1
      · simp only [unrealShort, sideUnreal_append]
        exact congrArg (· + _) hF1.2.2.2
    have hLPosFee : LegPosFieldsEq (Leg.read sIn (legPtrAt (b.dataPtr 2) i))
        (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)) :=
      hLPosS.trans ((legs i hi) ▸ (feeLegPos i hi).1)
    have hSetFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).entryK =
        Percolator.Core.Kernels.Specs.kSideOf (Market.read feeOut (b.dataPtr 1)) side := by
      have hLi : Leg.read feeIn (legPtrAt (b.dataPtr 2) i) = Leg.read sSettle (legPtrAt (b.dataPtr 2) i) := legs i hi
      rw [(feeLegPos i hi).2, hLi, feeMktEq, hMktFeeIn]
      have hNeF' : (Leg.read sSettle (legPtrAt (b.dataPtr 2) i)).side ≠ SIDE_FLAT := by
        have hS1 : (Leg.read sSettle (legPtrAt (b.dataPtr 2) i)).side =
            (Leg.read sIn (legPtrAt (b.dataPtr 2) i)).side := hLPosS.2.2.2.1
        have hSd : side = (Leg.read sIn (legPtrAt (b.dataPtr 2) i)).side := hSideEq
        rw [hS1, ← hSd]
        exact hSideNeFl
      have hPos' : 0 < (Leg.read sSettle (legPtrAt (b.dataPtr 2) i)).rawBasis.toNat := by
        have hR2 : (Leg.read sSettle (legPtrAt (b.dataPtr 2) i)).rawBasis =
            (Leg.read sIn (legPtrAt (b.dataPtr 2) i)).rawBasis := hLPosS.2.2.2.2
        have hRaw : rawB = (Leg.read sIn (legPtrAt (b.dataPtr 2) i)).rawBasis := hRawEq
        rw [hR2, ← hRaw]
        exact hRawPos
      have hS2 : (Leg.read sSettle (legPtrAt (b.dataPtr 2) i)).side = side := hLPosS.2.2.2.1.trans hSideEq.symm
      exact kSide_eq_of_toNat hSideOr (by
        rw [← hS2]
        exact hSetS hNeF' hPos')
    have hMPosFee : MktPosFieldsEq (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (Market.read feeOut (b.dataPtr 1)) := by
      rw [feeMktEq, hMktFeeIn, ← hMktIn]
      exact hMPosS
    refine ⟨hOkFee, hMPosFee, hLPosFee, hSetFee, ?_, ?_⟩
    · intro j hj
      have hFj := (feeLegPos j hj).1
      have hLj : Leg.read feeIn (legPtrAt (b.dataPtr 2) j) = Leg.read sSettle (legPtrAt (b.dataPtr 2) j) := legs j hj
      rw [hLj] at hFj
      by_cases hji : j = i
      · subst j
        have w0 := hWfIn i hi
        have hP0 := hLPosS.trans hFj
        exact ⟨hP0.2.2.2.1 ▸ w0.1,
          ⟨fun hf => hP0.2.2.2.2 ▸ w0.2.1.mp (hP0.2.2.2.1 ▸ hf),
           fun hz => hP0.2.2.2.1 ▸ w0.2.1.mpr (hP0.2.2.2.2 ▸ hz)⟩,
          fun ha => hP0.2.1 ▸ w0.2.2 (hP0.1 ▸ ha)⟩
      · have w0 := hWfIn j hj
        have hOj : Leg.read sSettle (legPtrAt (b.dataPtr 2) j) =
            Leg.read sIn (legPtrAt (b.dataPtr 2) j) := hOthS j hj hji
        rw [hOj] at hFj
        exact ⟨hFj.2.2.2.1 ▸ w0.1,
          ⟨fun hf => hFj.2.2.2.2 ▸ w0.2.1.mp (hFj.2.2.2.1 ▸ hf),
           fun hz => hFj.2.2.2.1 ▸ w0.2.1.mpr (hFj.2.2.2.2 ▸ hz)⟩,
          fun ha => hFj.2.1 ▸ w0.2.2 (hFj.1 ▸ ha)⟩
    · intro mk' M' hNe
      have h1 := svm_eq_of_legPos (mk := mk') (M := M') feeLegPos
      have hO : svmPflLegs mk' sSettle (b.dataPtr 2) = svmPflLegs mk' sIn (b.dataPtr 2) := hOtherS mk' hNe
      rw [hSvmFeeIn mk', hO, hSvmIn mk'] at h1
      exact h1
  have hOk0P := inv.2.2.2 (b.key 1) P.oM P.hM ⟨P.ownM, P.szM, P.magM⟩
  have hP1 := progMarketLegs_perm_split1 (mk := b.key 1) inv.1
    (inv.2.1 (b.key 2) P.oP P.hP ⟨P.ownP, P.szP, P.magP⟩) P.hP ⟨P.ownP, P.szP, P.magP⟩
  have hOkPre1 : MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++ progOtherLegs1 w.progId (b.key 1) c pKeys (b.key 2))
      (U (b.key 1)) := by
    have h0 := mktDebtOk_perm hP1 hOk0P
    rw [hPreM, ← svmPflLegs_eq_pflLegsFor hPreLegs] at h0
    exact h0
  obtain ⟨_, hMPosFee, hLPosFee, hSetFee, hWfFee, hOtherFee⟩ := hPreToFee _ hOkPre1
  have hCloseBounds := liqRawClose_bounds shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
    (Leg.read sSettle (legPtrAt (b.dataPtr 2) i)).lockedMm reqQty rawB hRawPos
  have hMkI : (legOf P.oP i.toNat).market = b.key 1 := by
    have hE := hInLegs i.toNat hi
    rw [UInt64.ofNat_toNat] at hE
    rw [← hE]
    exact hLegMk
  by_cases mode1 : mode = 1
  · subst mode1
    exact liq_mode1_finish (pf := pf) hnd inv hi hSideOr hModeByte num (FS.agree6 hnd) FS.room FS.id FA hPreM hPreLegs
      (by rw [hMidEq', hMktIn, ← hPreM]) hFindIdx hMkI
      (hLPosFee.1 ▸ active) (hLPosFee.2.1 ▸ hLegMk) (hLPosFee.2.2.2.1 ▸ hSideEq.symm)
      hCloseBounds.1 (hLPosFee.2.2.2.2 ▸ hRawEq ▸ hCloseBounds.2) hSetFee hMPosFee hWfFee hOtherFee
      (fun ext ok0 => by
        have hF := (hPreToFee ext ok0).1
        simpa only [show ((1 : UInt8) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using hF)
      tail
  · have hMode0 : mode = 0 := by
      have hLe : mode.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp hModeLe
      have hNe1 : mode.toNat ≠ 1 := fun h => mode1 (UInt8.toNat_inj.mp h)
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_zero]
      omega
    subst hMode0
    rw [liqTail_mode0 _ _ _ _ _ _ _ 0 _ _ _ _ _ i (by decide)] at tail
    exact liq_mode0_finish pf hnd inv hi hSideOr hModeByte (FS.room.mono (by omega)) FS.id FA hFindIdx hMkI
      (hLPosFee.1 ▸ active) (hLPosFee.2.1 ▸ hLegMk) (hLPosFee.2.2.2.1 ▸ hSideEq.symm)
      (hLPosFee.2.2.2.2 ▸ hRawEq ▸ hCloseBounds.2) hSetFee hWfFee hOtherFee hOkPre1
      (fun ext ok0 => by
        have hF := (hPreToFee ext ok0).1
        simpa only [beq_self_eq_true, ↓reduceIte] using hF) tail
end Percolator.Verify.AbstractResolveDebtLiq

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiq."
