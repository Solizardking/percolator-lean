import Percolator.Verify.TypedOp23LpGrowWitnessLock
import Percolator.Verify.AbstractVaultLpOracleAmmHandler

/-!
Generic single-offer `mode = 4` prefix runner, `Decidable` instances for `SyncFits` / `SettleFits`
/ `LpSettleFits`, and extraction bundle (`gPrefixProp`, `gExtractPrefix`, `gBuildTail`) shared
across Issue #157 concrete kernel-verified witnesses A, B, and C.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedOp23LpGrowWitnessStep

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.OracleAmmMatcher Percolator.Verify.AbstractReduceOnlyMatcherCpi
open Percolator.Verify.AbstractReduceOnlyMatcherFront Percolator.Verify.AbstractReduceOnlyMultiFresh
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.TypedGeneralLiveness (SyncFits)
open Percolator.Verify.TypedMatcherBatchLoop Percolator.Verify.AbstractOp23SettledMath
open Percolator.Verify.AbstractOp23SettledHyps Percolator.Verify.TypedOp23LpGrowModel
open Percolator.Verify.TypedOp23LpGrowMatcher Percolator.Verify.TypedOp23LpGrowWitnessFixture
open Percolator.Verify.TypedOp23LpGrowWitnessCommon Percolator.Verify.TypedOp23LpGrowWitnessLock

instance (L : Leg) (M : Market) (H : PortfolioHeader) : Decidable (SyncFits L M H) := by
  unfold SyncFits
  infer_instance
instance (D : Dex) (M : Market) (H : PortfolioHeader) (p : UInt64) : Decidable (RealizeFits D M H p) := by
  unfold RealizeFits
  infer_instance
instance (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) : Decidable (SettleFits D M H L) := by
  unfold SettleFits
  infer_instance
instance (kind : LpStartKind) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) :
    Decidable (LpSettleFits kind D M H L) := by
  cases kind
  · unfold LpSettleFits
    infer_instance
  · unfold LpSettleFits
    infer_instance
  · unfold LpSettleFits
    infer_instance

def gFrontOf (s0 : SvmState) : MatcherFront :=
  match matcherFront ACC_MEM_LO s0 with | .ok f _ => f | .err _ _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (0, 0, 0)⟩
def gStateMOf (s0 : SvmState) : SvmState :=
  match matcherFront ACC_MEM_LO s0 with | .ok _ sM => sM | .err _ sM => sM
def gStateCOf (s0 : SvmState) : SvmState :=
  let f := gFrontOf s0
  match sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 (gStateMOf s0) with | .ok _ sC => sC | .err _ sC => sC
def gStateLOf (s0 : SvmState) : SvmState :=
  match matcherBackSetup (gFrontOf s0) (gStateCOf s0) with | .ok _ sL => sL | .err _ sL => sL
def gStateCoreOf (s0 : SvmState) (off : MatcherOffer) (px fq : UInt64) : SvmState :=
  match matcherOfferWrite off px fq (gStateLOf s0) with | .ok _ s => s | .err _ s => s

/-- Pure `findLegLoop` hit at slot 0. -/
theorem gFindLeg0 {s : SvmState} {p : Ptr} {L : Leg}
    (hRd : Leg.read s (legPtrAt p 0) = L) (hAct : L.active = 1) (hMid : L.marketId = 1) :
    findLegLoop p 1 0 s = .ok 0 s := by
  unfold findLegLoop
  simp only [show ¬ ((0 : UInt64) ≥ MAX_LEGS) by decide, ↓reduceDIte]
  have hA : s.readU8 (legPtrAt p 0 + Leg.activeOff) = 1 := (congrArg Leg.active hRd).trans hAct
  have hM : s.readU64 (legPtrAt p 0 + Leg.marketIdOff) = 1 := (congrArg Leg.marketId hRd).trans hMid
  have ha : (s.readU8 (legPtrAt p 0 + Leg.activeOff) != 0) = true := by
    rw [hA]
    rfl
  have hm : (s.readU64 (legPtrAt p 0 + Leg.marketIdOff) == 1) = true := by
    rw [hM]
    rfl
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
  simp only [ha, ↓reduceIte]
  refine (bind_ok_iff ..).mpr ⟨_, s, rfl, ?_⟩
  simp only [hm, ↓reduceIte]
  rfl

/-- All concrete prefix + pre-Core state equalities verified in ONE `decide +kernel` call. -/
def gPrefixPropAux (s0 : SvmState) (off : MatcherOffer) (px fq : UInt64)
    (M0 : Market) (HT HL : PortfolioHeader) (LT LL : Leg)
    (f : MatcherFront) (sM sC sL sK : SvmState) : Prop :=
  ((match parseIxOnly ACC_MEM_LO s0 with
    | .ok (_, _, ix, _) _ => decide (1 ≤ ix.len.toNat) && (s0.readU8 ix.ptr == 23) | _ => false) = true) ∧
  ((match matcherFront ACC_MEM_LO s0 with | .ok _ _ => true | _ => false) = true) ∧
  ((match sysInvokeSignedC f.wire.1 f.wire.2.1 f.wire.2.2 0 0 sM with
    | .ok rc _ => rc == 0 | _ => false) = true) ∧
  (sC.readU32 (f.mcData + AmmOff.magic) = MAGIC_MRET ∧ sC.readU32 (f.mcData + AmmOff.status) = 0 ∧
    sC.readU64 (f.mcData + AmmOff.seq) = f.reqSeq ∧ sC.stackSp = 12884901056 ∧ sC.slot = 100) ∧
  ((match matcherBackSetup f sC with | .ok _ _ => true | _ => false) = true) ∧
  ((match matcherOfferWrite off px fq sL with | .ok _ _ => true | _ => false) = true) ∧
  (f.dData = gDDataV ∧ f.takerData = gTakerDataV ∧ f.lpData = gLpDataV ∧
    f.mcData = gMcDataV ∧ f.ctxBuf = gCtxBufV ∧ f.mktArr = gMktArrV ∧ f.k = 1) ∧
  (sL.stackSp = gArgsBufV ∧ sL.slot = 100 ∧
    sL.readU64 (gCtxBufV + 0) = gIxPtrV ∧ sL.readU64 (gCtxBufV + 8) = gMktArrV ∧
    sL.readU64 (gCtxBufV + 16) = gMcDataV ∧ sL.readU64 (gCtxBufV + 24) = 1 ∧
    sL.readU64 (gCtxBufV + 32) = gArgsBufV ∧ sL.readU64 (gMktArrV + 0 * 8) = gMkt1AccV ∧
    sL.readU8 (gIxPtrV + (2 + 0 * 18)) = off.mode ∧ sL.readU8 (gIxPtrV + (2 + 0 * 18 + 1)) = off.takerIsLong ∧
    sL.readU64 (gIxPtrV + (2 + 0 * 18 + 2)) = off.maxQty ∧ sL.readU64 (gIxPtrV + (2 + 0 * 18 + 10)) = off.limitPrice ∧
    sL.readU64 (gMcDataV + 16 + 0 * 16 + 0) = px ∧ sL.readU64 (gMcDataV + 16 + 0 * 16 + 8) = fq) ∧
  (sK.stackSp = gArgsBufV ∧ sK.slot = 100 ∧
    sK.readU64 (gArgsBufV + TradeArgs.mktKeyOff) = gMkt1KeyV ∧ sK.readU8 (gArgsBufV + TradeArgs.allowWideCloseOff) = 0 ∧
    sK.readU64 (gArgsBufV + TradeArgs.qtyOff) = fq ∧ sK.readU64 (gArgsBufV + TradeArgs.execPriceOff) = px ∧
    sK.readU64 (gArgsBufV + TradeArgs.freshCtxOff) = gFreshCtxV) ∧
  (Dex.read sK gDDataV = gD0Val ∧ Market.read sK gMkt1DataV = M0 ∧
    PortfolioHeader.read sK gTakerDataV = HT ∧ PortfolioHeader.read sK gLpDataV = HL ∧
    Leg.read sK (legPtrAt gTakerDataV 0) = LT ∧ Leg.read sK (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read s0 (legPtrAt gTakerDataV 1) = gSibVal ∧ Leg.read sK (legPtrAt gLpDataV 0) = LL) ∧
  ((Leg.read sK (legPtrAt gTakerDataV 2)).active = 0 ∧ (Leg.read sK (legPtrAt gTakerDataV 3)).active = 0 ∧
    (Leg.read sK (legPtrAt gTakerDataV 4)).active = 0 ∧ (Leg.read sK (legPtrAt gTakerDataV 5)).active = 0 ∧
    (Leg.read sK (legPtrAt gTakerDataV 6)).active = 0 ∧ (Leg.read sK (legPtrAt gTakerDataV 7)).active = 0) ∧
  ((Leg.read sK (legPtrAt gLpDataV 1)).active = 0 ∧ (Leg.read sK (legPtrAt gLpDataV 2)).active = 0 ∧
    (Leg.read sK (legPtrAt gLpDataV 3)).active = 0 ∧ (Leg.read sK (legPtrAt gLpDataV 4)).active = 0 ∧
    (Leg.read sK (legPtrAt gLpDataV 5)).active = 0 ∧ (Leg.read sK (legPtrAt gLpDataV 6)).active = 0 ∧
    (Leg.read sK (legPtrAt gLpDataV 7)).active = 0) ∧
  gStaticEnv sK ∧
  (sC.readU64 (gMcDataV + AmmOff.quotesBase) = px ∧ sC.readU64 (gMcDataV + AmmOff.quotesBase + 8) = fq)

def gPrefixProp (s0 : SvmState) (off : MatcherOffer) (px fq : UInt64)
    (M0 : Market) (HT HL : PortfolioHeader) (LT LL : Leg) : Prop :=
  gPrefixPropAux s0 off px fq M0 HT HL LT LL (gFrontOf s0) (gStateMOf s0) (gStateCOf s0)
    (gStateLOf s0) (gStateCoreOf s0 off px fq)

/-- Extracted Prop-only operational witnesses from `gPrefixProp`. -/
structure gPrefixBundle (s0 : SvmState) (off : MatcherOffer) (px fq : UInt64)
    (M0 : Market) (HT HL : PortfolioHeader) (LT LL : Leg) : Prop where
  parse : ∃ n acc ix pid, parseIxOnly ACC_MEM_LO s0 = .ok (n, acc, ix, pid) s0 ∧
    1 ≤ ix.len.toNat ∧ s0.readU8 ix.ptr = 23
  front : matcherFront ACC_MEM_LO s0 = .ok (gFrontOf s0) (gStateMOf s0)
  cpi : sysInvokeSignedC (gFrontOf s0).wire.1 (gFrontOf s0).wire.2.1
    (gFrontOf s0).wire.2.2 0 0 (gStateMOf s0) = .ok 0 (gStateCOf s0)
  hdr : validateMatcherHeader (gFrontOf s0).mcData (gFrontOf s0).reqSeq (gStateCOf s0) =
    .ok () (gStateCOf s0)
  setup : matcherBackSetup (gFrontOf s0) (gStateCOf s0) = .ok () (gStateLOf s0)
  read : matcherOfferRead (gFrontOf s0).ctxBuf 0 (gStateLOf s0) = .ok off (gStateLOf s0)
  leg : validateMatcherLeg (off.mcData + 16 + 0 * 16) off.maxQty off.limitPrice
    (if offerTakerBuys off.mode off.takerIsLong then 1 else 0) (gStateLOf s0) =
    .ok (px, fq) (gStateLOf s0)
  write : matcherOfferWrite off px fq (gStateLOf s0) = .ok () (gStateCoreOf s0 off px fq)
  fEq : (gFrontOf s0).dData = gDDataV ∧ (gFrontOf s0).takerData = gTakerDataV ∧
    (gFrontOf s0).lpData = gLpDataV ∧ (gFrontOf s0).mcData = gMcDataV ∧
    (gFrontOf s0).ctxBuf = gCtxBufV ∧ (gFrontOf s0).mktArr = gMktArrV ∧ (gFrontOf s0).k = 1
  spC : (gStateCOf s0).stackSp = 12884901056
  spL : (gStateLOf s0).stackSp = gArgsBufV
  slotC : (gStateCOf s0).slot = 100
  slotL : (gStateLOf s0).slot = 100
  spK : (gStateCoreOf s0 off px fq).stackSp = gArgsBufV
  slotK : (gStateCoreOf s0 off px fq).slot = 100
  args : (gStateCoreOf s0 off px fq).readU64 (gArgsBufV + TradeArgs.mktKeyOff) = gMkt1KeyV ∧
    (gStateCoreOf s0 off px fq).readU8 (gArgsBufV + TradeArgs.allowWideCloseOff) = 0 ∧
    (gStateCoreOf s0 off px fq).readU64 (gArgsBufV + TradeArgs.qtyOff) = fq ∧
    (gStateCoreOf s0 off px fq).readU64 (gArgsBufV + TradeArgs.execPriceOff) = px ∧
    (gStateCoreOf s0 off px fq).readU64 (gArgsBufV + TradeArgs.freshCtxOff) = gFreshCtxV
  reads : Dex.read (gStateCoreOf s0 off px fq) gDDataV = gD0Val ∧
    Market.read (gStateCoreOf s0 off px fq) gMkt1DataV = M0 ∧
    PortfolioHeader.read (gStateCoreOf s0 off px fq) gTakerDataV = HT ∧
    PortfolioHeader.read (gStateCoreOf s0 off px fq) gLpDataV = HL ∧
    Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gTakerDataV 0) = LT ∧
    Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read s0 (legPtrAt gTakerDataV 1) = gSibVal ∧
    Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gLpDataV 0) = LL
  inTk : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 → j ≠ 1 →
    (Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gTakerDataV j)).active = 0
  inLp : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
    (Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gLpDataV j)).active = 0
  env : gStaticEnv (gStateCoreOf s0 off px fq)
  quotes : (gStateCOf s0).readU64 (gMcDataV + AmmOff.quotesBase) = px ∧
    (gStateCOf s0).readU64 (gMcDataV + AmmOff.quotesBase + 8) = fq

private theorem inact_tail {f : UInt64 → UInt8}
    (h : f 2 = 0 ∧ f 3 = 0 ∧ f 4 = 0 ∧ f 5 = 0 ∧ f 6 = 0 ∧ f 7 = 0)
    (j : UInt64) (hj : j.toNat < 8) (h0 : j ≠ 0) (h1 : j ≠ 1) : f j = 0 := by
  have hJ : j.toNat = 0 ∨ j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨
      j.toNat = 4 ∨ j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by omega
  rcases hJ with a | a | a | a | a | a | a | a
  · exact absurd (UInt64.toNat_inj.mp a) h0
  · exact absurd (UInt64.toNat_inj.mp a) h1
  · exact (show j = 2 from UInt64.toNat_inj.mp a) ▸ h.1
  · exact (show j = 3 from UInt64.toNat_inj.mp a) ▸ h.2.1
  · exact (show j = 4 from UInt64.toNat_inj.mp a) ▸ h.2.2.1
  · exact (show j = 5 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.1
  · exact (show j = 6 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.1
  · exact (show j = 7 from UInt64.toNat_inj.mp a) ▸ h.2.2.2.2.2

theorem gExtractPrefix {s0 : SvmState} {off : MatcherOffer} {px fq : UInt64}
    {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
    (h : gPrefixProp s0 off px fq M0 HT HL LT LL)
    (hOff : off = ⟨1, gIxPtrV, gMktArrV, gMcDataV, gArgsBufV, gMkt1AccV, off.mode,
      off.takerIsLong, off.maxQty, off.limitPrice⟩)
    (hPx : 0 < px.toNat ∧ px.toNat ≤ MAX_PRICE.toNat) (hFq : 0 < fq.toNat ∧ fq.toNat ≤ off.maxQty.toNat)
    (hLim : offerLimitOk px off.limitPrice off.mode off.takerIsLong) :
    gPrefixBundle s0 off px fq M0 HT HL LT LL := by
  obtain ⟨hP, hF, hC, hHdrV, hS, hW, hFEq, hLV, hKV, hRds, hIT, hIL, hEnv, hQ⟩ := h
  have hFront : matcherFront ACC_MEM_LO s0 = .ok (gFrontOf s0) (gStateMOf s0) := by
    unfold gFrontOf gStateMOf
    cases hm : matcherFront ACC_MEM_LO s0 with
    | ok _ _ => rfl
    | err _ _ =>
      rw [hm] at hF
      exact Bool.noConfusion hF
  have hCpi : sysInvokeSignedC (gFrontOf s0).wire.1 (gFrontOf s0).wire.2.1
      (gFrontOf s0).wire.2.2 0 0 (gStateMOf s0) = .ok 0 (gStateCOf s0) := by
    unfold gStateCOf
    dsimp only
    cases hc : sysInvokeSignedC (gFrontOf s0).wire.1 (gFrontOf s0).wire.2.1
        (gFrontOf s0).wire.2.2 0 0 (gStateMOf s0) with
    | ok rc _ =>
      rw [hc] at hC
      have h0 : rc = 0 := beq_iff_eq.mp hC
      subst h0
      rfl
    | err _ _ =>
      rw [hc] at hC
      exact Bool.noConfusion hC
  have hSetup : matcherBackSetup (gFrontOf s0) (gStateCOf s0) = .ok () (gStateLOf s0) := by
    unfold gStateLOf
    cases hs : matcherBackSetup (gFrontOf s0) (gStateCOf s0) with
    | ok u _ =>
      cases u
      rfl
    | err _ _ =>
      rw [hs] at hS
      exact Bool.noConfusion hS
  have hRead : matcherOfferRead (gFrontOf s0).ctxBuf 0 (gStateLOf s0) = .ok off (gStateLOf s0) := by
    obtain ⟨_, _, c0, c8, c16, c24, c32, ma0, ix0, ix1, ix2, ix10, _, _⟩ := hLV
    rw [hOff]
    unfold matcherOfferRead loadU64 loadU8 rawLoadU64 rawLoadU8
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure,
      hFEq.2.2.2.2.1, c0, c8, c16, c24, c32, ma0, ix0, ix1, ix2, ix10]
  have hLeg : validateMatcherLeg (off.mcData + 16 + 0 * 16) off.maxQty off.limitPrice
      (if offerTakerBuys off.mode off.takerIsLong then 1 else 0) (gStateLOf s0) =
      .ok (px, fq) (gStateLOf s0) := by
    have hMc : off.mcData = gMcDataV := congrArg MatcherOffer.mcData hOff
    have h1 := hLV.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := hLV.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [u64_add_0] at h1
    have hRun := validateMatcherLeg_general (mcData := gMcDataV) (i := 0)
      (maxQty := off.maxQty) (limitPrice := off.limitPrice) (mode := off.mode)
      (takerIsLong := off.takerIsLong) (s := gStateLOf s0)
      ⟨h1.symm ▸ hPx.1, h1.symm ▸ hPx.2⟩ ⟨h2.symm ▸ hFq.1, h2.symm ▸ hFq.2⟩ (h1.symm ▸ hLim)
    rw [h1, h2] at hRun
    rw [hMc]
    exact hRun
  have hWrite : matcherOfferWrite off px fq (gStateLOf s0) = .ok () (gStateCoreOf s0 off px fq) := by
    unfold gStateCoreOf
    cases hw : matcherOfferWrite off px fq (gStateLOf s0) with
    | ok u _ =>
      cases u
      rfl
    | err _ _ =>
      rw [hw] at hW
      exact Bool.noConfusion hW
  have hParse : ∃ n acc ix pid, parseIxOnly ACC_MEM_LO s0 = .ok (n, acc, ix, pid) s0 ∧
      1 ≤ ix.len.toNat ∧ s0.readU8 ix.ptr = 23 := by
    cases hp : parseIxOnly ACC_MEM_LO s0 with
    | err _ _ =>
      rw [hp] at hP
      exact Bool.noConfusion hP
    | ok v s' =>
      rw [hp] at hP
      have hs' := PureM.parseIxOnly ACC_MEM_LO s0 v s' hp
      subst hs'
      rcases v with ⟨n, acc, ix, pid⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
      exact ⟨n, acc, ix, pid, rfl, hP.1, hP.2⟩
  exact ⟨hParse, hFront, hCpi, validateMatcherHeader_of_oracleAmm hHdrV.1 hHdrV.2.1 hHdrV.2.2.1,
    hSetup, hRead, hLeg, hWrite, hFEq, hHdrV.2.2.2.1, hLV.1, hHdrV.2.2.2.2, hLV.2.1,
    hKV.1, hKV.2.1, hKV.2.2, hRds,
    inact_tail (f := fun j => (Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gTakerDataV j)).active) hIT,
    fun j hj h0 => if h1 : j = 1 then h1 ▸ hIL.1 else
      inact_tail (f := fun j => (Leg.read (gStateCoreOf s0 off px fq) (legPtrAt gLpDataV j)).active)
        hIL.2 j hj h0 h1, hEnv, hQ⟩

def gBuildTail {needRoom : Nat} {s0 : SvmState} {off : MatcherOffer} {px fq : UInt64}
    {M0 : Market} {HT HL : PortfolioHeader} {LT LL : Leg}
    (B : gPrefixBundle s0 off px fq M0 HT HL LT LL)
    (hCnt : off.k = 1) (hMode : off.mode = 4) (hMc : off.mcData = gMcDataV)
    (hMkt : off.mkt = gMkt1AccV) (hArgs : off.argsBuf = gArgsBufV)
    (hRoom : needRoom ≤ gArgsBufV.toNat) :
    LpGrowTailReady needRoom (gFrontOf s0) (gStateCOf s0) px fq :=
  { sLoop := gStateLOf s0, sCore := gStateCoreOf s0 off px fq, offer := off, setup := B.setup
    frame := fun x hx =>
      (AbstractVaultLpOracleAmmHandler.matcherBackSetup_above_stack_mem
        (B.spC.symm ▸ by decide) (B.spC.symm ▸ by decide)
        (B.fEq.2.2.2.2.1.symm ▸ by decide) B.setup).1 x
        (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
    read := B.read, count := hCnt, modeEq := hMode, context := hMc.trans B.fEq.2.2.2.1.symm
    write := B.write
    quad := by
      rw [B.fEq.1, B.fEq.2.1, B.fEq.2.2.1, hMkt]
      exact gQuadFrame_tkLp
    stackLe := B.spL.symm ▸ B.spC.symm ▸ by decide
    room := ⟨B.spL.symm ▸ hRoom, B.spL.symm ▸ by decide⟩
    align := B.spL.symm ▸ by decide
    slot := B.slotL.trans B.slotC.symm
    argsBound := hArgs.symm ▸ B.spC.symm ▸ by decide
    argsBase := hArgs.symm ▸ B.spC.symm ▸ by decide
    ctxAbove := B.spC.symm ▸ B.fEq.2.2.2.2.1.symm ▸ by decide
    ctxHi := B.fEq.2.2.2.2.1.symm ▸ by decide }

end Percolator.Verify.TypedOp23LpGrowWitnessStep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOp23LpGrowWitnessStep."
