import Percolator.Verify.TypedWinnerFrontedWitnessVals
import Percolator.Verify.TypedTradeCloseStep
import LeanSVM.Verify.Hygiene

/-!
Constructs `SettledMultiHyps`, `WinnerFrontedSplPre`, `hPost1`, and `hWdr` for the Issue #162
fronting-enabled concrete witness (`maxFrontBps = 5000`, `insFronted = 10_000 > 0`,
`execPrice = 999_500`, `fillQty = 1_000_000`, `payout = 254_500`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedWitnessHyps

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch
open Percolator.Verify.TypedTradeCloseStep (findLegLoop_slot0)
open Percolator.Verify.TypedOp23SettledDeltas Percolator.Verify.TypedOp23SettledMath
open Percolator.Verify.TypedOp23SettledHyps
open Percolator.Verify.TypedWinnerFrontedSetup
open Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedWitnessStep
open Percolator.Verify.TypedWinnerFrontedWitnessVals
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedChainComposition

/-- Complete `SettledMultiHyps` for the fronting-enabled concrete witness. -/
def fCoreHyps :
    SettledMultiHyps 752 1 fFront.dData (AccountView.dataPtr fOffer0.mkt)
      fFront.takerData fFront.lpData fOffer0.argsBuf fStateCore where
  D := fD0Val
  M := fM0Val
  HL := fHL0Val
  HS := fHS0Val
  LL := fLL0Val
  LS := fLS0Val
  slotL := 0
  slotS := 0
  mktKey := AccountView.keyPtr fOffer0.mkt
  qty := 1000000
  execPrice := 999500
  freshCtx := fStateC.stackSp - 40
  allowWide := 0
  hiL := by decide
  hiS := by decide
  room := ⟨fWriteFacts.2.1.symm ▸ fTailReady.room.1, fWriteFacts.2.1.symm ▸ fTailReady.room.2⟩
  align := fWriteFacts.2.1.symm ▸ fTailReady.align
  modeRead := fun _ => fWriteFacts.2.2.2.2.1.trans fPtrs_eq.2.2.2.2.2.1
  argsRead := ⟨fWriteFacts.2.2.2.1,
    fWriteFacts.2.2.2.2.2.1.trans (by
      rw [fPtrs_eq.2.2.2.2.2.2.2.2]
      rfl),
    fWriteFacts.2.2.2.2.2.2.1, fWriteFacts.2.2.2.2.2.2.2.1, fFreshCtx_eq⟩
  cL := ⟨fCore_reads.1, fCore_reads.2.1, fCore_reads.2.2.1, fCore_reads.2.2.2.2.1,
    MemStackOr.refl _ _⟩
  cS := ⟨fCore_reads.1, fCore_reads.2.1, fCore_reads.2.2.2.1, fCore_reads.2.2.2.2.2.1,
    MemStackOr.refl _ _⟩
  statusOk := Or.inl rfl
  findL := findLegLoop_slot0 fCore_reads.2.2.2.2.1 (by decide) rfl
  findS := findLegLoop_slot0 fCore_reads.2.2.2.2.2.1 (by decide) rfl
  mktKeyL := fCore_reads.2.2.2.2.2.2.1.symm
  mktKeyS := fCore_reads.2.2.2.2.2.2.1.symm
  mktKeyValid := by
    rw [fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    decide
  mktKeyNotStack := by
    rw [fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
    intro x hx
    have hHi : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 65976).toNat := by decide
    unfold inSpan at hx
    omega
  actL := by decide
  actS := by decide
  sideL := rfl
  sideS := rfl
  oiLPos := by decide
  oiSPos := by decide
  adlL := by decide
  adlS := by decide
  mktL := by decide
  mktS := by decide
  qtyPos := by decide
  leL := by decide
  leS := by decide
  remPosL := by decide
  remPosS := by decide
  cntL := by decide
  cntS := by decide
  settleL := by
    refine ⟨by decide, ⟨by decide, fun _ => ⟨by decide, fun h => absurd h (by decide), by decide⟩⟩, ?_⟩
    unfold TypedGeneralLiveness.SyncFits
    decide
  settleS := by
    refine ⟨by decide, ⟨by decide, fun h => absurd h (by decide)⟩, ?_⟩
    unfold TypedGeneralLiveness.SyncFits
    decide
  fullMmL := by
    rw [fStateCore_slot]
    decide
  fullImL := by
    rw [fStateCore_slot]
    decide
  fullMmS := by
    rw [fStateCore_slot]
    decide
  fullImS := by
    rw [fStateCore_slot]
    decide
  fitsRedL := by
    rw [fStateCore_slot]
    unfold TypedGeneralLiveness.SyncFits
    decide
  fitsRedS := by
    rw [fStateCore_slot]
    unfold TypedGeneralLiveness.SyncFits
    decide
  clampOk := by decide
  sprBound := by decide
  payS := by decide
  recvL := by decide
  payL := by
    rw [fStateCore_slot]
    decide
  recvS := by
    rw [fStateCore_slot]
    decide
  freshNz := fun _ _ h0 => by
    have hSp := fTailVals.1
    have h40n : (40 : UInt64).toNat = 40 := rfl
    have h40 : (40 : UInt64) ≤ fStateC.stackSp := UInt64.le_iff_toNat_le.mpr (by omega)
    have hSub : (fStateC.stackSp - 40).toNat = fStateC.stackSp.toNat - 40 :=
      UInt64.toNat_sub_of_le _ _ h40
    have hZ : (fStateC.stackSp - 40).toNat = 0 := congrArg UInt64.toNat h0
    omega
  multiGateL := fun _ _ t hBel _ hL0 _ hSib => by
    rw [fStateCore_slot] at hL0 ⊢
    refine ⟨by decide, by decide, ?_⟩
    have hTsp : t.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_trans hBel.2 (fWriteFacts.2.1.symm ▸ fTailReady.room.2)
    refine ⟨hTsp, ?_⟩
    intro u hU j hj
    dsimp only
    intro hAct hSide
    have hLegU : Leg.read u (legPtrAt fFront.takerData j) =
        Leg.read t (legPtrAt fFront.takerData j) := by
      rw [fTakerData_eq]
      have hBase := fLegBase_toNat hj
      have hLo : (ACC_MEM_LO + 10568).toNat = 0x400002948 := by decide
      have hHi : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 10568).toNat := by decide
      have hLs : Leg.size.toNat = 104 := by decide
      refine Leg.read_eq_of_mem_agree (by
        unfold SpanValid
        omega) fun x hx => ?_
      unfold inSpan at hx
      exact (hU.1 x (fun h => h.elim (fun hlt => by omega) False.elim)).symm
    rw [hLegU] at hAct hSide
    by_cases h0 : j = 0
    · subst h0
      rw [hL0] at hSide
      exact absurd (by decide) hSide
    · rw [hSib j hj h0] at hAct
      exact absurd (fCore_reads.2.2.2.2.2.2.2 j hj h0) hAct
  multiGateS := fun _ hGt => absurd hGt (by decide)

theorem fSplPre : WinnerFrontedSplPre fKeys fDexAcct fTokWAcct fMintAcct fVaultAcct where
  tokId := rfl
  splOwn := ⟨rfl, rfl, rfl⟩
  splSz := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  mintInit := by decide +kernel
  mintDec := by decide +kernel
  vaultSt := by decide +kernel
  destSt := by decide +kernel
  vaultMint := by decide +kernel
  destMint := by decide +kernel
  destOwner := by decide +kernel
  vaultNN := by decide +kernel
  destNN := by decide +kernel
  vaultAuth := by decide +kernel
  pda := by
    have hB : (Dex.readBytes fDexAcct.data).vaultBump = 255 := by decide +kernel
    rw [hB]
    exact concreteTypedWorld.hVaultDerived
  offCurve := concreteTypedWorld.hVaultOff
  vaultDelegate := fun h => absurd h (by decide +kernel)

theorem fPost1 :
    let D1 := postTradeDex fD0Val fM0Val fHL0Val fHS0Val fLL0Val fLS0Val
    let M1 := postTradeMkt fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000
    let H1 := postTradeHdrL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000 999500 100
    let L1 := postTradeLegL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000 100
    L1.active ≠ 0 ∧ L1.marketId = M1.marketId ∧ L1.market = fKeys.mktKey ∧
    L1.side = SIDE_FLAT ∧ L1.rawBasis = 0 ∧ L1.cachedMm = 0 ∧ L1.cachedIm = 0 ∧ L1.lockedMm = 0 ∧
    0 < L1.posPnl.toNat ∧ 0 < M1.maxFrontBps.toNat ∧
    M1.realizedPool.toNat < L1.posPnl.toNat ∧
    M1.totalPosPnl.toNat ≤ M1.realizedPool.toNat + (frontAvail M1).toNat ∧
    PayoutFits D1 M1 H1 L1.posPnl := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide,
      by decide, by decide, by decide, by decide⟩⟩

theorem fWdr :
    let D1 := postTradeDex fD0Val fM0Val fHL0Val fHS0Val fLL0Val fLS0Val
    let M1 := postTradeMkt fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000
    let H1 := postTradeHdrL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000 999500 100
    let L1 := postTradeLegL fM0Val fHL0Val fHS0Val fLL0Val fLS0Val 1000000 100
    let D2 := TypedLiveWinnerRealize.realizeD D1 M1 L1.posPnl
    let payout := H1.capital + L1.posPnl
    H1.totalIm.toNat ≤ H1.totalLockedMm.toNat ∧
    payout.toNat ≤ D2.totalCapital.toNat ∧ payout.toNat ≤ D2.vaultBalance.toNat ∧
    payout.toNat ≤ fVaultAcct.splAmount.toNat ∧
    fTokWAcct.splAmount.toNat + payout.toNat < 2 ^ 64 := by
  have hV : fVaultAcct.splAmount = 620000 := by decide +kernel
  have hT : fTokWAcct.splAmount = 500000 := by decide +kernel
  rw [hV, hT]
  decide

/-- Concrete global invariant (`concreteTypedWorld.Inv fChain0`), including exact five-bucket
    conservation (`600_000 + 10_000 = 610_000 = vaultBalance ≤ 620_000 = vlt0.splAmount`). -/
theorem fChain0_inv : concreteTypedWorld.Inv fChain0 := by
  refine ⟨fDexAcct, fVaultAcct, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel,
    (by
      unfold DexBucketsConserved
      decide +kernel), rfl,
    (by
      unfold ChainAcct.isInitSplTokenV1
      decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro k a ha hMkt _
    change fAccts.find? (fun x => x.key == k) = some a at ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [fAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.2.1 (by decide +kernel)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
        Or.inl (by decide +kernel), fun h => absurd h (by decide +kernel),
        fun h => absurd h (by decide +kernel)⟩
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
    · exact absurd hMkt.1 (by decide)
  · intro k a ha hPfl _
    change fAccts.find? (fun x => x.key == k) = some a at ha
    have hMem := List.mem_of_find?_eq_some ha
    simp only [fAccts, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hPfl.2.1 (by decide +kernel)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · unfold PflMmExact TypedChainComposition.legSum
      decide +kernel
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.2.1 (by decide +kernel)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)
    · exact absurd hPfl.1 (by decide)

#print axioms fCoreHyps
#print axioms fSplPre
#print axioms fChain0_inv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedWitnessHyps."

end Percolator.Verify.TypedWinnerFrontedWitnessHyps
