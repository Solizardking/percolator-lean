/-
  Percolator.Verify.AbstractKernelSpecsRealize
  Leg freshness against a market, `MktRel`, fronted / winner PnL realization and shortfall write-off.
-/
import Percolator.Verify.AbstractKernelSpecsLegs
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)
def kSideOf (M : Market) (side : UInt8) : UInt64 := if side == SIDE_LONG then M.kLong else M.kShort
private theorem rd_ite (s : SvmState) (m a b : UInt64) (c : Bool) :
    s.readU64 (m + if c = true then a else b) = if c then s.readU64 (m + a) else s.readU64 (m + b) := by
  cases c
  all_goals rfl
theorem verifyLegFreshAgainstMkt_spec (pfl lp mkt progId cur : UInt64) (rl : Bool) (s s' : SvmState)
    (h : verifyLegFreshAgainstMkt pfl lp mkt progId cur rl s = .ok () s') :
    let M := Market.read s (AccountView.dataPtr mkt)
    let L := Leg.read s lp
    (L.bankruptMark = 0 ∧ L.entryK = kSideOf M L.side ∧ (M.lastOracleSlot ≠ cur ∨ L.postOracle = 1) ∧
      let oiSide := if L.side == SIDE_LONG then M.oiLong else M.oiShort
      let rawSide := if L.side == SIDE_LONG then M.rawBasisLong else M.rawBasisShort
      ∃ s1 effRaw s2 expMm0, effQtyCeil L.rawBasis oiSide rawSide s = .ok effRaw s1 ∧
        computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.mmBps M.minMm s1 = .ok expMm0 s2 ∧
        (Leg.read s2 lp).cachedMm = (if L.rawBasis > 0 && expMm0 < M.minMm then M.minMm else expMm0) ∧
        (rl = true → ∃ s3 expIm0, computeMarginWithAdlFloor effRaw oiSide rawSide M.markPrice M.imBps M.minMm s2 =
            .ok expIm0 s3 ∧
          (Leg.read s3 lp).cachedIm = (if L.rawBasis > 0 && expIm0 < M.minMm then M.minMm else expIm0))) ∨
    (L.bankruptMark ≠ 0 ∧ rl = false ∧ kSideOf M L.side < L.entryK ∧ ∃ s1 loss,
      mulDiv64CeilSat L.rawBasis (L.entryK - kSideOf M L.side) (POS_SCALE * K_SCALE) s = .ok loss s1 ∧
      (Leg.read s1 lp).posPnl.toNat + (PortfolioHeader.read s1 pfl).capital.toNat +
        (Leg.read s1 lp).lockedMm.toNat < loss.toNat) := by
  intro M L
  unfold verifyLegFreshAgainstMkt at h
  svm_peel_branches h
  · simp only [rd_ite] at h hreq_3
    bdn eff sA hA
    bdn e0 sB hB
    svm_peel_body h
    refine Or.inl ⟨hreq_2, hreq_3, by simpa [bne_iff_ne] using hreq_4,
      sA, eff, sB, e0, hA, hB, by assumption, fun hrl => ?_⟩
    rw [ite_eq_left hrl] at h
    bdn i0 sC hC
    svm_symexec h
    exact ⟨sC, i0, hC, hreq_6.trans (by simp only [Bool.and_eq_true, decide_eq_true_eq, L, M])⟩
  · simp only [rd_ite] at h hreq_2
    bdn loss sL hL
    svm_symexec h
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hbranch
    refine Or.inr ⟨hbranch.1, by simpa using hbranch.2, hreq_2, _, loss, hL, ?_⟩
    exact toNat_add_eq hadd ▸ toNat_add_eq hadd_1 ▸ UInt64.lt_iff_toNat_lt.mp hreq_3
/-! ### 9. Winner realization, shortfall & `writeOffShortfall` -/
def MktPnlSolvent (M : Market) : Prop := M.totalPosPnl.toNat + M.insFronted.toNat ≤ M.realizedPool.toNat
/-- Fields preserved by settlement, including the identifiers used at transaction commit. -/
def settlementKeys (D : Dex) (M : Market) :=
  (D.magic, D.quoteMint, D.vaultPda, M.magic, M.dex, M.maxFrontBps, M.resolvedNum, M.resolvedDen, mktFrozenFields M)

structure MktRel (D D' : Dex) (M M' : Market) (stable : Prop := True) : Prop where
  inv : MktGlobalInv M → MktGlobalInv M'
  keys : settlementKeys D' M' = settlementKeys D M
  status : stable → M'.status = M.status
  badDebt : ∃ sf : UInt64, (stable → sf = 0) ∧
    M'.buffer = M.buffer - minU sf M.buffer ∧
    M'.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer

theorem minU_zero_left (x : UInt64) : minU 0 x = 0 := by simp [minU]
theorem MktRel.refl {D : Dex} {M : Market} {stable : Prop} : MktRel D D M M stable :=
  ⟨id, rfl, fun _ => rfl, 0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩
theorem MktRel.trans {D D1 D2 : Dex} {M M1 M2 : Market} {stable : Prop}
    (a : MktRel D D1 M M1 stable) (b : MktRel D1 D2 M1 M2) : MktRel D D2 M M2 stable := by
  obtain ⟨sf, hsf, hb1, hc1⟩ := a.badDebt
  obtain ⟨sf2, hsf2, hb2, hc2⟩ := b.badDebt
  exact ⟨b.inv ∘ a.inv, b.keys.trans a.keys, fun hs => (b.status trivial).trans (a.status hs),
    sf, hsf, by grind [minU_zero_left], by grind [minU_zero_left]⟩

set_option hygiene false in
local notation "frontedMkt% " M:max pos:max rPool:max =>
    { M with realizedPool := M.realizedPool - minU pos rPool,
             insurance := M.insurance - (pos - minU pos rPool),
             insFronted := M.insFronted + (pos - minU pos rPool),
             cumFronted := M.cumFronted + (pos - minU pos rPool),
             totalPosPnl := M.totalPosPnl - pos }
theorem credit_mkt_inv_spec {M : Market} {capDeb : UInt64} (hI : MktGlobalInv M) :
    MktGlobalInv { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                          insurance := M.insurance + minU capDeb M.insFronted,
                          cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                          realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } := by
  obtain ⟨h1, h2, h3, hmx, hz, h6⟩ := hI
  exact ⟨h1, h2, h3, by grind [minU], fun hb => by simp [hz hb, minU], h6⟩
theorem realizeFrontedPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rPool totPnl availIns ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : realizeFrontedPnl d m p posPnl rPool totPnl availIns s = .ok ret s') : rPool.toNat + availIns.toNat < 2 ^ 64 ∧
    ((ret = posPnl ∧ s' = s ∧ ¬ (totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat)) ∨
     (ret = 0 ∧ totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ posPnl.toNat ≤ totPnl.toNat ∧
      ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧
        D' = { D with totalResidual := D.totalResidual - minU posPnl rPool,
                      totalInsurance := D.totalInsurance - (posPnl - minU posPnl rPool),
                      totalCapital := D.totalCapital + posPnl } ∧
        M' = frontedMkt% M posPnl rPool ∧
        H' = { H with capital := H.capital + posPnl } ∧ posPnl.toNat ≤ M.totalPosPnl.toNat ∧
        H'.capital.toNat = H.capital.toNat + posPnl.toNat ∧ bucketSum D' = bucketSum D ∧
        D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M'))) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeFrontedPnl at h
  ctx_peel h
  refine ⟨hn, ?_⟩
  by_cases hc : (decide (rPool + availIns ≥ totPnl) && decide (posPnl ≤ totPnl)) = true
  all_goals
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, toNat_add_eq hn] at hc
  · have hRn := minU_toNat posPnl rPool
    unfold minU at hRn ⊢
    generalize (if posPnl < rPool then posPnl else rPool) = fromR at h hRn ⊢
    have hsub := toNat_sub_eq (show fromR.toNat ≤ posPnl.toNat by omega)
    generalize posPnl - fromR = fromIns at h hsub ⊢
    by_cases h1 : fromR > 0
    all_goals
      by_cases h2 : fromIns > 0
      all_goals simp only [h1, h2, ↓reduceIte] at h
    all_goals
      ctx_peel h
      obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
      try obtain rfl := u64_eq_zero_of_not_pos h1
      try obtain rfl := u64_eq_zero_of_not_pos h2
      try simp only at *
      refine Or.inr ⟨hr0, hc.1, hc.2, _, _, _, by simpa using c, rfl, rfl, rfl, by omega, ?_, ?_, rfl, ?_⟩
      all_goals
        simp (disch := assumption) only [bucketSum, MktPnlSolvent, toNat_sub_eq, toNat_add_eq, UInt64.sub_zero,
          UInt64.add_zero, UInt64.toNat_zero] at hsub ⊢
        try omega
  · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨rfl, rfl, hc⟩
def WinnerOut (s s' : SvmState) (d m p lp : Ptr) (D : Dex) (M : Market) (H : PortfolioHeader)
    (L : Leg) (pos ret : UInt64) : Prop :=
  (ret = pos ∧ Ctx s s' d m p lp D M H L) ∨ (ret = 0 ∧ pos.toNat ≤ M.totalPosPnl.toNat ∧
    ∃ D' M' H', Ctx s s' d m p lp D' M' H' L ∧ H'.capital.toNat = H.capital.toNat + pos.toNat ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      ((M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∧
        D' = { D with totalResidual := D.totalResidual - pos, totalCapital := D.totalCapital + pos } ∧
        M' = { M with realizedPool := M.realizedPool - pos, totalPosPnl := M.totalPosPnl - pos } ∧
        H' = { H with capital := H.capital + pos }) ∨
       (D' = { D with totalResidual := D.totalResidual - minU pos M.realizedPool,
                      totalInsurance := D.totalInsurance - (pos - minU pos M.realizedPool),
                      totalCapital := D.totalCapital + pos } ∧
        M' = frontedMkt% M pos M.realizedPool ∧ H' = { H with capital := H.capital + pos })))
theorem frontedFinish {s s1 s' : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pos ret avail : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s s1 d m p lp D M H L)
    (h : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
    WinnerOut s s' d m p lp D M H L pos ret := by
  obtain ⟨-, ⟨hr0, rfl, -⟩ | ⟨hr0, -, -, D', M', H', c', hD, hM, hH, hpos, hcap, hb, hv, hsol⟩⟩ :=
    realizeFrontedPnl_spec f pos M.realizedPool M.totalPosPnl avail ret s1 s' c.rd c.rm c.rh c.rl h
  · exact Or.inl ⟨hr0, c⟩
  · exact Or.inr ⟨hr0, hpos, D', M', H', c.trans c', hcap, hb, hv, hsol, Or.inr ⟨hD, hM, hH⟩⟩
theorem realizeWinnerPnl_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl ret : UInt64)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p posPnl s = .ok ret s') :
    WinnerOut s s' d m p lp D M H L posPnl ret := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeWinnerPnl at h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0.trans (eq_of_beq (by assumption)).symm, c⟩
  ctx_peel h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0, c⟩
  split at h
  · ctx_peel h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inr ⟨hr0, by assumption, _, _, _, c, toNat_add_eq (by assumption), by grind [bucketSum], rfl,
      by grind [MktPnlSolvent], Or.inl ⟨by grind, rfl, rfl, rfl⟩⟩
  ctx_peel h
  split at h
  · ctx_peel h
    split at h
    all_goals bd
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
      exact frontedFinish f posPnl ret _ c h
    · exact frontedFinish f posPnl ret _ (c.stackOnly f (mulDiv64_step hSp hk).2.2.2.1) h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact Or.inl ⟨hr0, c⟩
theorem realizeWinnerPnl_mf0 {d m p posPnl ret : UInt64} {s s' : SvmState}
    (h : realizeWinnerPnl d m p posPnl s = .ok ret s') (hr : ret = 0)
    (hm : (Market.read s m).maxFrontBps = 0) :
    (Market.read s m).totalPosPnl.toNat ≤ (Market.read s m).realizedPool.toNat ∨ posPnl = 0 := by
  have hm' : s.readU16 (m + Market.maxFrontBpsOff) = 0 := hm
  unfold realizeWinnerPnl at h
  svm_symexec +split h
  all_goals first
    | grind
    | exact Or.inl (UInt64.le_iff_toNat_le.mp hc_2.1)
theorem creditMarketFromLoser_bounds {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditMarketFromLoser d m capDeb s = .ok () s') :
    M.realizedPool.toNat + (capDeb.toNat - (minU capDeb M.insFronted).toNat) < 2 ^ 64 ∧
    M.insurance.toNat + (minU capDeb M.insFronted).toNat < 2 ^ 64 :=
  (creditMarketFromLoser_core f capDeb s s' hD hM hH hL h).2
theorem creditLoss_solv (rPool insF totPnl cap : UInt64)
    (hbR : rPool.toNat + (cap.toNat - (minU cap insF).toNat) < 2 ^ 64)
    (hs : totPnl.toNat + insF.toNat ≤ rPool.toNat) :
    totPnl.toNat + (insF - minU cap insF).toNat ≤ (rPool + (cap - minU cap insF)).toNat := by
  grind [minU]
theorem writeOffShortfall_spec {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s') :
    ret = sf ∧ ((sf = 0 ∧ Ctx s s' d m p lp D M H L) ∨ (sf ≠ 0 ∧ allowBankrupt = true ∧
    ∃ D' M', Ctx s s' d m p lp D' M' H L ∧
    D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                  totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                  totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    M' = { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                  insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                  insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                  cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                  realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M'))) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold writeOffShortfall at h
  split at h
  · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact ⟨hr0.trans (eq_of_beq ‹_›).symm, Or.inl ⟨eq_of_beq ‹_›, c⟩⟩
  · cases allowBankrupt
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      have hne : sf ≠ 0 := fun hz => ‹¬_› (by simp [hz])
      rw [show (if sf < M.buffer then sf else M.buffer) = minU sf M.buffer from rfl] at h
      split at h
      · ctx_peel h
        bd
        obtain ⟨⟨D2, M2, c2, rfl, rfl, -, hsum⟩, hbR, -⟩ := creditMarketFromLoser_core f _ _ _ c.rd c.rm c.rh c.rl hk
        obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        exact ⟨hr0, Or.inr ⟨hne, rfl, _, _, c.trans c2, rfl, rfl, by grind [bucketSum], rfl,
          fun hs => creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs⟩⟩
      · obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
        have hz : minU sf M.buffer = 0 := u64_eq_zero_of_not_pos ‹_›
        exact ⟨hr0, Or.inr ⟨hne, rfl, D, M, c, by simp [hz, minU_zero_left]⟩⟩
/-! ### 10. `syncLegMargins` and exact `Σ` invariants -/
end Percolator.Core.Kernels.Specs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
