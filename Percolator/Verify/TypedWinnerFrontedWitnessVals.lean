import Percolator.Verify.TypedWinnerFrontedWitnessStep
import LeanSVM.Verify.Hygiene

/-!
Concrete record values (`fD0Val`, `fM0Val`, `fHL0Val`, `fHS0Val`, `fLL0Val`, `fLS0Val`) and
algebraic `fStateCore` memory-frame / readback lemmas for the Issue #162 fronting-enabled witness.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedWinnerFrontedWitnessVals

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep
open LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WitnessAuto LeanSVM.Verify.HandlerAuto
open Percolator Percolator.OracleAmmMatcher Percolator.Core Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedReduceOnlyMultiLegDispatch Percolator.Verify.TypedMatcherBatchLoop
open Percolator.Verify.TypedWinnerFrontedFixture
open Percolator.Verify.TypedWinnerFrontedWitnessStep

def fD0Val : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 255, decimals := 0, allowFreeze := 0
    quoteMint := fMintKey, vaultPda := fVaultKey, nextMarketId := 2, nextPortfolioId := 3
    vaultBalance := 610000, totalCapital := 600000, totalInsurance := 10000
    totalResidual := 0, totalRewards := 0, totalBuffer := 0 }

def fM0Val : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 5000, marketId := 1
    dex := fDexKey, oracleAuth := fOracleKey, markPrice := 1000000, lastOracleSlot := 99
    windDownSlot := 0, exitWindow := 100, maxStaleness := 1000, imBps := 1000, mmBps := 500
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 1000, maxOi := 10000000
    realizedPool := 0, insurance := 10000, totalPosPnl := 0, totalInsShares := 0
    oiLong := 1000000, oiShort := 1000000, rawBasisLong := 1000000, rawBasisShort := 1000000
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_ZERO + 50000000, kShort := K_ZERO - 50000000
    resolvedNum := 0, resolvedDen := 0, activeLegs := 2, minMm := 1000, rewardAccrued := 0
    rewardRecipient := fRewardRecip, fundingCfg := 0, premiumEwma := 0, insFronted := 10000
    insuranceAuth := Pubkey.zero, buffer := 0, bufferAuth := Pubkey.zero, cumFronted := 10000
    cumRepaid := 0, cumBadDebtPaid := 0 }

def fHL0Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 1, totalLockedMm := 50000
    dex := fDexKey, owner := fOwnerWKey, capital := 200000, totalMm := 50000
    totalIm := 100000, matcherCtx := Pubkey.zero }

def fHS0Val : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 1, portfolioId := 2, totalLockedMm := 50000
    dex := fDexKey, owner := fLpOwnerKey, capital := 300000, totalMm := 50000
    totalIm := 100000, matcherCtx := fMatcherCtxKey }

def fLegVal (side : UInt8) : Leg :=
  { active := 1, side := side, bankruptMark := 0, postOracle := 0, marketId := 1
    market := fMktKey, rawBasis := 1000000, entryK := K_ZERO, posPnl := 0
    cachedMm := 50000, cachedIm := 100000, lastRefreshSlot := 100, lockedMm := 50000 }

def fLL0Val : Leg := fLegVal SIDE_LONG
def fLS0Val : Leg := fLegVal SIDE_SHORT

theorem fWriteFacts :
    MemBelowBoundOr STACK_MEM_HI.toNat fStateLoop fStateCore (fun _ => False) ∧
    fStateCore.stackSp = fStateLoop.stackSp ∧ fStateCore.slot = fStateLoop.slot ∧
    fStateCore.readU64 (fOffer0.argsBuf + TradeArgs.mktKeyOff) = AccountView.keyPtr fOffer0.mkt ∧
    fStateCore.readU8 (fOffer0.argsBuf + TradeArgs.modeOff) = fOffer0.mode ∧
    fStateCore.readU8 (fOffer0.argsBuf + TradeArgs.allowWideCloseOff) =
      (if fOffer0.limitPrice != 0 then 1 else 0) ∧
    fStateCore.readU64 (fOffer0.argsBuf + TradeArgs.qtyOff) = 1000000 ∧
    fStateCore.readU64 (fOffer0.argsBuf + TradeArgs.execPriceOff) = 999500 ∧
    fStateCore.readU64 (fOffer0.argsBuf + TradeArgs.freshCtxOff) =
      fStateLoop.readU64 (fOffer0.argsBuf + TradeArgs.freshCtxOff) :=
  matcherOfferWrite_facts_general (bound := STACK_MEM_HI.toNat)
    (Nat.le_trans fTailReady.argsBound fTailVals.2.1) (Nat.le_refl _) fWrite_ok

theorem fStateCore_slot : fStateCore.slot = 100 :=
  fWriteFacts.2.2.1.trans (fTailReady.slot.trans fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)

theorem fTakerData_eq : fFront.takerData = ACC_MEM_LO + 10568 := by
  have h1 := fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [fPtrs_eq.2.2.2.2.2.1, fPtrs_eq.2.2.2.2.2.2.1] at h1
  exact h1

theorem fLpData_eq : fFront.lpData = ACC_MEM_LO + 32216 := by
  have h1 := fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [fPtrs_eq.2.2.2.2.2.1, fPtrs_eq.2.2.2.2.2.2.1] at h1
  exact h1

private theorem fPreCoreFrame :
    MemStackOr fFastState0 fStateCore (dirtyData fBundle [⟨5, by decide⟩]) := by
  have hFrontMem : MemStackOr fFastState0 fStateM (fun _ => False) := by
    have hW := (TypedVaultLpOracleAmmFront.matcherFront_wire fBundle.hB (by decide)
      (fSerialize_eq_fast.symm ▸ fFront_ok)).2.2.2.2.2.2.2.2.2.2.2.1
    rw [fSerialize_eq_fast] at hW
    intro x hx
    exact hW x (Nat.le_of_not_lt fun hlt => hx (Or.inl hlt))
  have hWrMem : MemStackOr fStateLoop fStateCore (fun _ => False) := fun x hx =>
    fWriteFacts.1 x (fun h => h.elim (fun hlt => hx (Or.inl hlt)) False.elim)
  exact (hFrontMem.weaken (fun _ h => False.elim h)).trans_same
    (fCpiFrame.trans_same ((fTailReady.frame.trans_same hWrMem).weaken (fun _ h => False.elim h)))

private theorem fMemEq_of_span {p : Ptr} {sz : UInt64} {x : Ptr}
    (hHi : STACK_MEM_HI.toNat ≤ p.toNat)
    (hOut : p.toNat + sz.toNat ≤ (ACC_MEM_LO + 53864).toNat ∨
      (ACC_MEM_LO + 53864).toNat + 1856 + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat)
    (hx : inSpan p sz x) :
    fStateCore.mem x = fFastState0.mem x := by
  have hB5 : fBundle.dataPtr 5 = ACC_MEM_LO + 53864 := by decide +kernel
  have hSz5 : (fBundle.acct ⟨5, by decide⟩).data.size = 1856 := by decide +kernel
  unfold inSpan at hx
  refine fPreCoreFrame x ?_
  intro h
  rcases h with hlt | ⟨j, hj, _, hIn⟩
  · omega
  · have hj5 : j = ⟨5, by decide⟩ := Fin.ext (List.mem_singleton.mp hj)
    subst hj5
    unfold inSpanNat at hIn
    rw [hB5, hSz5] at hIn
    omega

private theorem fRead0_fast :
    Dex.read fFastState0 (ACC_MEM_LO + 96) = fD0Val ∧
    Market.read fFastState0 (ACC_MEM_LO + 66056) = fM0Val ∧
    PortfolioHeader.read fFastState0 (ACC_MEM_LO + 10568) = fHL0Val ∧
    PortfolioHeader.read fFastState0 (ACC_MEM_LO + 32216) = fHS0Val ∧
    Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 0) = fLL0Val ∧
    Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 32216) 0) = fLS0Val ∧
    readPubkey fFastState0 (ACC_MEM_LO + 65976) = fMktKey ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) j)).active = 0) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have h1 : (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 1)).active = 0 := by decide +kernel
  have h2 : (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 2)).active = 0 := by decide +kernel
  have h3 : (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 3)).active = 0 := by decide +kernel
  have h4 : (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 4)).active = 0 := by decide +kernel
  have h5 : (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 5)).active = 0 := by decide +kernel
  have h6 : (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 6)).active = 0 := by decide +kernel
  have h7 : (Leg.read fFastState0 (legPtrAt (ACC_MEM_LO + 10568) 7)).active = 0 := by decide +kernel
  intro j hj hNe
  have hCases : j.toNat = 1 ∨ j.toNat = 2 ∨ j.toNat = 3 ∨ j.toNat = 4 ∨
      j.toNat = 5 ∨ j.toNat = 6 ∨ j.toNat = 7 := by
    have : j.toNat ≠ 0 := fun h0 => hNe (UInt64.toNat_inj.mp h0)
    omega
  rcases hCases with h | h | h | h | h | h | h
  · exact (UInt64.toNat_inj.mp h : j = 1) ▸ h1
  · exact (UInt64.toNat_inj.mp h : j = 2) ▸ h2
  · exact (UInt64.toNat_inj.mp h : j = 3) ▸ h3
  · exact (UInt64.toNat_inj.mp h : j = 4) ▸ h4
  · exact (UInt64.toNat_inj.mp h : j = 5) ▸ h5
  · exact (UInt64.toNat_inj.mp h : j = 6) ▸ h6
  · exact (UInt64.toNat_inj.mp h : j = 7) ▸ h7

theorem fLegBase_toNat {j : UInt64} (hj : j.toNat < 8) :
    (legPtrAt (ACC_MEM_LO + 10568) j).toNat =
      (ACC_MEM_LO + 10568).toNat + 144 + j.toNat * 104 := by
  have h1 : (ACC_MEM_LO + 10568).toNat = 0x400002948 := by decide
  have h2 : PortfolioHeader.size.toNat = 144 := by decide
  have h3 : Leg.size.toNat = 104 := by decide
  unfold legPtrAt slotAddr
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h1, h2, h3]
  omega

private theorem fCore_reads_aux {s s0 : SvmState}
    (hMem : ∀ {p : Ptr} {sz : UInt64} {x : Ptr},
      STACK_MEM_HI.toNat ≤ p.toNat →
      (p.toNat + sz.toNat ≤ (ACC_MEM_LO + 53864).toNat ∨
        (ACC_MEM_LO + 53864).toNat + 1856 + ABI.maxPermittedDataIncrease.toNat ≤ p.toNat) →
      inSpan p sz x → s.mem x = s0.mem x) :
    Dex.read s (ACC_MEM_LO + 96) = Dex.read s0 (ACC_MEM_LO + 96) ∧
    Market.read s (ACC_MEM_LO + 66056) = Market.read s0 (ACC_MEM_LO + 66056) ∧
    PortfolioHeader.read s (ACC_MEM_LO + 10568) = PortfolioHeader.read s0 (ACC_MEM_LO + 10568) ∧
    PortfolioHeader.read s (ACC_MEM_LO + 32216) = PortfolioHeader.read s0 (ACC_MEM_LO + 32216) ∧
    Leg.read s (legPtrAt (ACC_MEM_LO + 10568) 0) = Leg.read s0 (legPtrAt (ACC_MEM_LO + 10568) 0) ∧
    Leg.read s (legPtrAt (ACC_MEM_LO + 32216) 0) = Leg.read s0 (legPtrAt (ACC_MEM_LO + 32216) 0) ∧
    readPubkey s (ACC_MEM_LO + 65976) = readPubkey s0 (ACC_MEM_LO + 65976) ∧
    (∀ j : UInt64, j.toNat < 8 →
      Leg.read s (legPtrAt (ACC_MEM_LO + 10568) j) = Leg.read s0 (legPtrAt (ACC_MEM_LO + 10568) j)) := by
  refine ⟨
    Dex.read_eq_of_mem_agree (by decide) fun _ hx => (hMem (by decide) (Or.inl (by decide)) hx).symm,
    Market.read_eq_of_mem_agree (by decide) fun _ hx => (hMem (by decide) (Or.inr (by decide)) hx).symm,
    PortfolioHeader.read_eq_of_mem_agree (by decide) fun _ hx =>
      (hMem (by decide) (Or.inl (by decide)) hx).symm,
    PortfolioHeader.read_eq_of_mem_agree (by decide) fun _ hx =>
      (hMem (by decide) (Or.inl (by decide)) hx).symm,
    Leg.read_eq_of_mem_agree (by decide) fun _ hx => (hMem (by decide) (Or.inl (by decide)) hx).symm,
    Leg.read_eq_of_mem_agree (by decide) fun _ hx => (hMem (by decide) (Or.inl (by decide)) hx).symm,
    readPubkey_eq_of_mem_agree (by decide) fun _ hx =>
      hMem (p := ACC_MEM_LO + 65976) (sz := 32) (by decide) (Or.inr (by decide)) hx,
    ?_⟩
  intro j hj
  have hBase := fLegBase_toNat hj
  have hLo : (ACC_MEM_LO + 10568).toNat = 0x400002948 := by decide
  have hHi : STACK_MEM_HI.toNat ≤ (ACC_MEM_LO + 10568).toNat := by decide
  have hMc : (ACC_MEM_LO + 53864).toNat = 0x40000d268 := by decide
  have hLs : Leg.size.toNat = 104 := by decide
  exact Leg.read_eq_of_mem_agree (by
    unfold SpanValid
    omega)
    fun _ hx => (hMem (by omega) (Or.inl (by omega)) hx).symm

theorem fCore_reads :
    Dex.read fStateCore fFront.dData = fD0Val ∧
    Market.read fStateCore (AccountView.dataPtr fOffer0.mkt) = fM0Val ∧
    PortfolioHeader.read fStateCore fFront.takerData = fHL0Val ∧
    PortfolioHeader.read fStateCore fFront.lpData = fHS0Val ∧
    Leg.read fStateCore (legPtrAt fFront.takerData 0) = fLL0Val ∧
    Leg.read fStateCore (legPtrAt fFront.lpData 0) = fLS0Val ∧
    readPubkey fStateCore (AccountView.keyPtr fOffer0.mkt) = fMktKey ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      (Leg.read fStateCore (legPtrAt fFront.takerData j)).active = 0) := by
  rw [fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.1, fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fTakerData_eq, fLpData_eq, fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have hA := fCore_reads_aux (s := fStateCore) (s0 := fFastState0) (fun h1 h2 hx => fMemEq_of_span h1 h2 hx)
  exact ⟨hA.1.trans fRead0_fast.1, hA.2.1.trans fRead0_fast.2.1, hA.2.2.1.trans fRead0_fast.2.2.1,
    hA.2.2.2.1.trans fRead0_fast.2.2.2.1, hA.2.2.2.2.1.trans fRead0_fast.2.2.2.2.1,
    hA.2.2.2.2.2.1.trans fRead0_fast.2.2.2.2.2.1, hA.2.2.2.2.2.2.1.trans fRead0_fast.2.2.2.2.2.2.1,
    fun j hj hNe => (congrArg Leg.active (hA.2.2.2.2.2.2.2 j hj)).trans (fRead0_fast.2.2.2.2.2.2.2 j hj hNe)⟩

theorem fFreshCtx_eq :
    fStateCore.readU64 (fOffer0.argsBuf + TradeArgs.freshCtxOff) = fStateC.stackSp - 40 := by
  rw [fWriteFacts.2.2.2.2.2.2.2.2, fTailVals.2.2.2.2.2.2.2.2.2.2.2.2.1, TradeArgs.freshCtxOff]
  exact matcherBackSetup_fresh ⟨fTailVals.1, fTailVals.2.1⟩ fTailReady.ctxAbove
    (Nat.le_trans fTailReady.ctxHi (by decide)) fSetup_ok

#print axioms fCore_reads
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerFrontedWitnessVals."

end Percolator.Verify.TypedWinnerFrontedWitnessVals
