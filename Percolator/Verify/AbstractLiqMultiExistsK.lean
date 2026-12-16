import Percolator.Verify.AbstractLiqMultiExistsJ

namespace Percolator.Verify.AbstractLiqMultiExistsK
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxForward Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.ConstructiveChainAuto AbstractLiqMultiExistsB
  AbstractLiqMultiExistsI AbstractLiqMultiExistsJ
open LeanSVM.Verify.FrameAuto (slotSize)

/-- Generic `SiblingMarketAt` for a 2-leg witness whose sibling leg 1 lives on trailing slot `sIdx`. -/
def twoLeg_siblingMarketAt {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    (nd : ∀ j : Fin n, b.nonDup j = true) (facts : ∀ j : Fin n, SlotFacts b j.val j.isLt)
    (sIdx : Fin n) (hsGe : 3 ≤ sIdx.val) (hnLt : 3 ≤ n)
    {clk : SvmState} {slot : UInt64} {D : Dex} {M1 : Market} {H : PortfolioHeader} {L1 : Leg}
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)) (clockFrame : MemStackOr b.sPre clk (fun _ => False))
    (wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x →
      b.inDirtyDataSlots [0, 1, 2] x)
    (rd : Dex.read clk (b.dataPtr 0) = D) (rh : PortfolioHeader.read clk (b.dataPtr 2) = H)
    (leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = L1)
    (legZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat → Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg)
    (mkt1Clk : Market.read clk (b.dataPtr sIdx.val) = M1) (ms1 : Market.size.toNat ≤ (b.acct sIdx).data.size)
    (hSzS : (b.acct sIdx).data.size = Market.size.toNat) (hOwnS : (b.acct sIdx).owner = pid)
    (hKey1 : L1.market = b.key sIdx) (hKeyNe : b.key sIdx ≠ b.key ⟨1, by omega⟩) (hSideNe : L1.side ≠ SIDE_FLAT)
    (hMktMagic : M1.magic = MAGIC_MARKET) (hBk : L1.bankruptMark = 0)
    (hFresh : (if slot ≥ M1.lastOracleSlot then slot - M1.lastOracleSlot else 0) ≤ M1.maxStaleness)
    (hRefresh : L1.lastRefreshSlot = slot) (hEntry : L1.entryK = TypedGeneralLiveness.kSideOf L1 M1)
    (hPostOracle : L1.postOracle = if M1.lastOracleSlot == slot then 1 else 0) (hRaw : 0 < L1.rawBasis.toNat)
    (hMm : L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps) (hIm : L1.cachedIm.toNat = newMarginNat L1 M1 M1.imBps)
    (hFits : SyncFits L1 M1 H) :
    ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      let lj := Leg.read clk (legPtrAt (b.dataPtr 2) j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.slotPtr 1) b.progIdPtr slot (b.slotPtr sIdx.val)
        1 0 j clk := by
  intro j hj hne lj hact _
  by_cases h0 : j = 0
  · exact absurd h0 hne
  by_cases h1 : j = 1
  · subst h1
    have aboveS := (facts sIdx).above
    have fitsS := (facts sIdx).fits
    have hInc : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hnzS : b.slotPtr sIdx.val ≠ 0 := fun e => by
      have : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
      rw [e] at aboveS
      omega
    have liftClk : MemStackOr b.sPre clk (b.inDirtyDataSlots [0, 1, 2]) := clockFrame.weaken fun _ hf => hf.elim
    have hdrI (k : Fin n) := b.slot_hdr_info_of_unchanged (nd k) (b.hdr_unchanged_of_inDirtyDataSlots liftClk (nd k))
    have hkEq1 : readPubkey clk (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) = b.key sIdx :=
      (congrArg Leg.market leg1Eq).trans hKey1
    have hkM0 : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = b.key ⟨1, by omega⟩ := (hdrI ⟨1, by omega⟩).1
    have hkMS : readPubkey clk (AccountView.keyPtr (b.slotPtr sIdx.val)) = b.key sIdx := (hdrI sIdx).1
    have hFind1 : findMktInTrailLoop (b.slotPtr sIdx.val)
        (legPtrAt (b.dataPtr 2) 1 + Leg.marketOff) 1 clk = .ok (b.slotPtr sIdx.val) clk := by
      unfold findMktInTrailLoop
      simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
      have hmS : clk.mem (b.slotPtr sIdx.val) = ABI.nonDupMarker := (clockFrame (b.slotPtr sIdx.val)
        (not_or_intro (Nat.not_lt.mpr aboveS) (fun hf => hf))).trans (facts sIdx).marker
      refine bind_step (congrArg (fun x => SvmStep.ok x clk) hmS) ?_
      simp only [beq_self_eq_true, ↓reduceIte]
      exact bind_step (fwd_pubkeyEq_true _ _ clk (hkMS.trans hkEq1.symm)).run rfl
    have hSafe1 : TrailCursorsSafe clk (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))
        (b.slotPtr sIdx.val) 1 :=
      ⟨aboveS, by omega, fun x hx hwl => bundle_dirty_disj_slotField b (nd sIdx) (off := 0) (w := 88) (by decide)
        (by rwa [u64_add_0]) (wall012 hwl), b.slotPtr (sIdx.val + 1), nextCursor_congr clockFrame aboveS (by omega)
        (fun _ _ hf => hf) ((nextCursor_chain_ok b).1 sIdx.val sIdx.isLt), trivial⟩
    have hDisjS : ∀ x, (inSpan (AccountView.dataPtr (b.slotPtr sIdx.val)) Market.size x ∨
      inSpan (AccountView.keyPtr (b.slotPtr sIdx.val)) 32 x ∨ inSpan (AccountView.ownerPtr (b.slotPtr sIdx.val)) 32 x ∨
        inSpan (b.slotPtr sIdx.val + ABI.accDataLenOffset) 8 x) →
        ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x := by
      rintro x (hdS | hkS | hoS | hlS) hwl
      · exact bundle_dirty_disj_data b (nd sIdx) (dirty := [0, 1, 2])
          (by simp only [List.mem_cons, List.not_mem_nil, or_false]
              omega) ms1 hdS (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd sIdx) (off := ABI.accKeyOffset) (w := 32) (by decide) hkS (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd sIdx) (off := ABI.accOwnerOffset) (w := 32) (by decide) hoS
          (wall012 hwl)
      · exact bundle_dirty_disj_slotField b (nd sIdx) (off := ABI.accDataLenOffset) (w := 8) (by decide) hlS
          (wall012 hwl)
    have spM1 : SpanValid (b.dataPtr sIdx.val) Market.size := (facts sIdx).dataSpan.mono (by
      change Market.size.toNat ≤ (UInt64.ofNat (b.acct sIdx).data.size).toNat
      rw [hSzS, show Market.size.toNat = 464 from rfl]
      decide)
    have hLenS : clk.readU64 (b.slotPtr sIdx.val + ABI.accDataLenOffset) = Market.size :=
      (hdrI sIdx).2.2.1.trans (hSzS ▸ rfl)
    have hPidClk : readPubkey clk b.progIdPtr = pid := bundle_progId_stable b liftClk (nd sIdx)
    have hFacts1 : LiveMarketFacts (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 1) (b.slotPtr sIdx.val) b.progIdPtr slot clk :=
      liveFacts ⟨rd, mkt1Clk, rh, leg1Eq, MemStackOr.refl _ _⟩ (pf.leg (by decide)).vl
        (((hdrI sIdx).2.1).trans (hOwnS.trans hPidClk.symm))
        hLenS hMktMagic hSideNe hRaw hBk hEntry hPostOracle hFresh hMm hFits
    refine ⟨b.slotPtr sIdx.val, hnzS, Or.inr ⟨fun e => hKeyNe ((hkMS.symm.trans (congrArg (fun p =>
          readPubkey clk (AccountView.keyPtr p)) e)).trans hkM0),
        fun e => hKeyNe ((hkEq1.symm.trans e.symm).trans hkM0), by decide, hFind1, hSafe1, hDisjS⟩,
      spM1, slotHdrSpan b facts sIdx (off := ABI.accKeyOffset) (w := 32) (by decide),
      slotHdrSpan b facts sIdx (off := ABI.accOwnerOffset) (w := 32) (by decide),
      slotHdrSpan b facts sIdx (off := ABI.accDataLenOffset) (w := 8) (by decide), leg1Eq.symm ▸ hRefresh, hFacts1, by
        change (Leg.read clk (legPtrAt (b.dataPtr 2) 1)).cachedIm.toNat = newMarginNat
          (Leg.read clk (legPtrAt (b.dataPtr 2) 1)) (Market.read clk (b.dataPtr sIdx.val))
          (Market.read clk (b.dataPtr sIdx.val)).imBps
        rw [leg1Eq, mkt1Clk]
        exact hIm⟩
  · exfalso
    have hj2 : 2 ≤ j.toNat := by
      have : j.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have : j.toNat ≠ 1 := fun e => h1 (UInt64.toNat_inj.mp e)
      omega
    exact (legZ j hj hj2 ▸ hact : zeroLeg.active ≠ 0) rfl
def witDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0, quoteMint := witMintKey,
    vaultPda := witVaultKey, nextMarketId := 0, nextPortfolioId := 0, vaultBalance := 0, totalCapital := 200,
    totalInsurance := 0, totalResidual := 0, totalRewards := 0, totalBuffer := 10 }
def witMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid, dex := witDexKey,
    oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 10000, lastOracleSlot := witSlot, windDownSlot := 0, exitWindow := 0,
    maxStaleness := 10, imBps := 200, mmBps := 100, liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0,
    realizedPool := 0, insurance := 0, totalPosPnl := 0, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE, adlLong := ADL_ONE,
    adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE, resolvedNum := 0, resolvedDen := 0, activeLegs := 1,
    minMm := 100, rewardAccrued := 0, rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0,
    insFronted := 0, insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩, cumFronted := 0,
    cumRepaid := 0, cumBadDebtPaid := 0 }
def witHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 150, dex := witDexKey,
    owner := witOwnerKey, capital := 0, totalMm := 200, totalIm := 400, matcherCtx := ⟨0, 0, 0, 0⟩ }
def witL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1, market := witM0Key,
    rawBasis := POS_SCALE, entryK := 1001 * K_SCALE, posPnl := 0, cachedMm := 100, cachedIm := 200,
    lastRefreshSlot := witSlot, lockedMm := 50 }
def witL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2,
    market := witM1Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := witSlot, lockedMm := 100 }
theorem witDex_read_eq : Dex.readBytes witDexData = witDVal := by decide +kernel
theorem witM0_read_eq : Market.readBytes (witMktData 1) = witMVal 1 := by decide +kernel
theorem witM1_read_eq : Market.readBytes (witMktData 2) = witMVal 2 := by decide +kernel
theorem witH_read_eq : PortfolioHeader.readBytes witPflData = witHVal := by decide +kernel
theorem witL0_read_eq : portfolioLayout.readSlotBytes witPflData 0 = witL0Val := by decide +kernel
theorem witL1_read_eq : portfolioLayout.readSlotBytes witPflData 1 = witL1Val := by decide +kernel
theorem witLZ_read_eq : ∀ j : Nat, j < 8 → 2 ≤ j → portfolioLayout.readSlotBytes witPflData j = zeroLeg := by
  decide +kernel
theorem market_get_status_of_read {p : Ptr} {s : SvmState} {M : Market} (hr : Market.read s p = M) :
    Market.get_status p s = .ok M.status s := fieldRun Market.status hr (action := Market.get_status p)

end Percolator.Verify.AbstractLiqMultiExistsK

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsK."
