import Percolator.Verify.AbstractCoreInsWinner

/-!
Compiled `writeOffShortfall`, firewall and `settleAndRefreshLeg` insurance and buffer bridges.
Post-markets come from the exact specs. Only the insurance no-wrap facts are re-derived from the runs.
-/
namespace Percolator.Verify.AbstractCoreInsBufLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.AbstractBufferNavAndBounty
open Percolator.Verify.TypedChainComposition (LiveOp mktOf HandlerPres TypedWorld)
open Percolator.Core.Kernels.Specs (Frame PFrame Ctx minU minU_toNat u64_add_toNat)
open Percolator.Verify.AbstractExactCoreSpecSettleModel (creditMkt writeOffMkt firewallQ fwBurn fwFree
  fwLock u64_eq_ofNat)
open Percolator.Verify.AbstractExactCoreSpecSettle (settlePre settlePre_cases lossOf flipMkt settleQ tailQ syncQ)

open Percolator.Core.Kernels.Specs in
private theorem writeOff_insurance_noWrap {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (allowBankrupt : Bool) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : Percolator.Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok ret s') :
    M.insurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64 := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold Percolator.Core.Kernels.writeOffShortfall at h
  by_cases hz : (sf == 0) = true
  · have he := eq_of_beq hz
    rw [he, minU_zero_left, minU_zero_left]
    simpa using M.insurance.toNat_lt
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at h
    cases allowBankrupt
    · simp [bind_ok_iff, fail_ok_iff] at h
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      ctx_peel h
      generalize he : (if sf < M.buffer then sf else M.buffer) = charge at h
      have he' : minU sf M.buffer = charge := he
      rw [he']
      by_cases hc : charge > 0
      · simp only [hc, ↓reduceIte] at h
        ctx_peel h
        bd
        exact (creditMarketFromLoser_bounds f charge _ _ c.rd c.rm c.rh c.rl hk).2
      · have hzero := u64_eq_zero_of_not_pos hc
        rw [hzero, minU_zero_left]
        simpa using M.insurance.toNat_lt

/-- A loser credit with a non-wrapping insurance add is a senior repayment. -/
private theorem creditMkt_effect {M : Market} {c : UInt64}
    (hNW : M.insurance.toNat + (minU c M.insFronted).toNat < 2 ^ 64) :
    SettleEffect M (creditMkt M c) := by
  have hmin := minU_toNat c M.insFronted
  refine ⟨⟨(minU c M.insFronted).toNat, 0, u64_add_toNat hNW, ?_, Or.inl rfl, rfl,
    fun _ => rfl, Or.inl rfl⟩, Nat.le_refl _⟩
  show (M.insFronted - minU c M.insFronted).toNat + _ = _
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  omega

/-- The exact `writeOffShortfall` post-market charges the buffer and repays senior fronting. -/
private theorem writeOffMkt_effect {M : Market} {sf : UInt64}
    (hNW : M.insurance.toNat + (minU (minU sf M.buffer) M.insFronted).toNat < 2 ^ 64) :
    SettleEffect M (writeOffMkt M sf) ∧
      (writeOffMkt M sf).buffer.toNat + (minU sf M.buffer).toNat = M.buffer.toNat := by
  have hB : (M.buffer - minU sf M.buffer).toNat + (minU sf M.buffer).toNat = M.buffer.toNat := by
    have hmin := minU_toNat sf M.buffer
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    omega
  have e1 : SettleEffect M
      { M with buffer := M.buffer - minU sf M.buffer,
               cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer } :=
    ⟨⟨0, 0, rfl, rfl, Or.inl rfl, rfl, fun _ => rfl, Or.inl rfl⟩, Nat.le.intro hB⟩
  exact ⟨effect_trans e1 (creditMkt_effect hNW), hB⟩

/-- Compiled `writeOffShortfall` charges `minU sf buffer` from the buffer
and repays `minU chg insFronted` senior from fronted back into insurance
(`InsSettleShape` repay), preserving status and bps, from the compiled spec
`writeOff_unified`. -/
theorem compiled_writeOffShortfall_insBufShape {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (allowBankrupt : Bool) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (run : Percolator.Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok ret s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 ∧ ret = sf ∧
      (acctMktBuffer m2).toNat + (minU sf M.buffer).toNat = (acctMktBuffer m1).toNat ∧
      acctMktStatus m2 = acctMktStatus m1 := by
  have hNW := writeOff_insurance_noWrap f sf ret allowBankrupt hD hM hH hL run
  obtain ⟨hret, -, D', M', c, -, hMp, -⟩ := Percolator.Core.Kernels.Specs.writeOff_unified f sf ret
    allowBankrupt (⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩ : Ctx s s d m p lp D M H L) run
  have e2 : mktOf m2 = writeOffMkt M sf := hm2.trans (c.rm.trans hMp)
  obtain ⟨eff, hB⟩ := writeOffMkt_effect hNW
  obtain ⟨hIns, hBuf⟩ := effect_shapes eff hm1 e2
  refine ⟨hIns, hBuf, hret, ?_, ?_⟩
  · show (mktOf m2).buffer.toNat + _ = (mktOf m1).buffer.toNat
    rw [e2, hm1]
    exact hB
  · show (mktOf m2).status = (mktOf m1).status
    rw [e2, hm1]
    rfl

/-- Compiled `writeOffShortfall` satisfies both step laws. -/
theorem compiled_writeOffShortfall_laws {pid : Pubkey} {sg : List Pubkey} {d m p lp : Ptr}
    (f : Frame d m p lp) (sf ret : UInt64) (allowBankrupt : Bool) {s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L)
    (run : Percolator.Core.Kernels.writeOffShortfall d m sf allowBankrupt s = .ok ret s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 := by
  obtain ⟨hIns, hBuf, -⟩ :=
    compiled_writeOffShortfall_insBufShape f sf ret allowBankrupt hD hM hH hL run hm1 hm2
  exact ⟨mktInsStepLaw_of_insSettleShape hIns, mktBufStepLaw_of_settleChargeRecord hIns hBuf⟩

open Percolator.Core.Kernels.Specs in
private theorem capStep_noWrap {d m p lp : Ptr} (f : Frame d m p lp) (cap : UInt64)
    {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (c : Ctx s0 s d m p lp D M H L) (h : capStep d m cap s = .ok () t) :
    M.insurance.toNat + (minU cap M.insFronted).toNat < 2 ^ 64 := by
  unfold capStep at h
  by_cases hq : cap > 0
  all_goals simp only [hq, ↓reduceIte] at h
  · ctx_peel h
    exact (creditMarketFromLoser_bounds f cap _ _ c.rd c.rm c.rh c.rl h).2
  · rw [u64_eq_zero_of_not_pos hq, minU_zero_left]
    simpa using M.insurance.toNat_lt

open Percolator.Core.Kernels.Specs in
/-- The exact firewall post-market `firewallQ` is a settlement effect: the insurance adds of
its buffer write-off and loser credit do not wrap on an actual compiled run. -/
private theorem firewallQ_effect {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) (ab : Bool) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (h : Percolator.Core.Kernels.settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    SettleEffect M (firewallQ ⟨D, M, H, L⟩ pos loss).mkt := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pos then loss else pos) = fwBurn pos loss from rfl] at h
  bd
  obtain ⟨M1, c, rfl, -⟩ := burnStep_spec f _ c hk
  ctx_peel h
  simp only [show (if loss - fwBurn pos loss < H.capital then loss - fwBurn pos loss else H.capital) =
    fwFree ⟨D, M, H, L⟩ pos loss from rfl] at h
  bd
  obtain ⟨H2, c, -⟩ := freeStep_spec f _ _ c rfl hk
  ctx_peel h
  simp only [show (if loss - fwBurn pos loss - fwFree ⟨D, M, H, L⟩ pos loss < L.lockedMm
    then loss - fwBurn pos loss - fwFree ⟨D, M, H, L⟩ pos loss else L.lockedMm) =
    fwLock ⟨D, M, H, L⟩ pos loss from rfl] at h
  bd
  obtain ⟨H3, L3, c, -⟩ := lockStep_spec f _ _ c rfl hk
  bd
  have hW := writeOff_insurance_noWrap f _ _ ab c.rd c.rm c.rh c.rl hk
  obtain ⟨-, -, D2, M2, c, -, rfl, -⟩ := writeOff_unified f _ _ ab c hk
  bd
  exact effect_trans (effect_trans (effect_keep rfl rfl rfl rfl rfl) (writeOffMkt_effect hW).1)
    (creditMkt_effect (capStep_noWrap f _ c hk))

open Percolator.Core.Kernels.Specs in
theorem settle_effect {d m p : Ptr} (pf : PFrame d m p) {i : UInt64} (hi : i.toNat < 8)
    (cur : UInt64) (ab : Bool) {s t : SvmState} {ret : UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (Percolator.Core.Kernels.legPtrAt p i) = L) (room : StackRoom s 56)
    (h : Percolator.Core.Kernels.settleAndRefreshLeg d m p i cur ab s = .ok ret t) :
    SettleEffect M (Market.read t m) := by
  obtain ⟨-, -, cE, -, -⟩ := Percolator.Verify.AbstractExactCoreSpecSettle.settleAndRefreshLeg_exact
    pf hi cur ab ret hD hM hH hL room h
  rw [cE.rm]
  simp only [settleQ, tailQ, syncQ]
  refine effect_trans ?_ (winnerQ_effect (settlePre ⟨D, M, H, L⟩).1 (settlePre ⟨D, M, H, L⟩).2.1).1
  refine settlePre_cases ⟨D, M, H, L⟩ (fun r => SettleEffect M r.1.mkt)
    (fun _ _ => effect_keep (N := { M with totalPosPnl := _ }) rfl rfl rfl rfl rfl) (fun hc hl => ?_)
    (fun _ _ => effect_keep (N := M) rfl rfl rfl rfl rfl) (fun _ => effect_keep (N := M) rfl rfl rfl rfl rfl)
  dsimp only at hc hl
  have hg : ¬ kSideOf M L.side > L.entryK := fun hx =>
    Nat.lt_asymm (UInt64.lt_iff_toNat_lt.mp hx) (UInt64.lt_iff_toNat_lt.mp hl)
  have fw : SettleEffect M (firewallQ ⟨D, M, H, L⟩ L.posPnl (lossOf L (kSideOf M L.side))).mkt := by
    have f := pf.leg hi
    have c : Ctx s s d m p (Percolator.Core.Kernels.legPtrAt p i) D M H L :=
      ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
    have hks : s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff
        else Market.kShortOff) = kSideOf (Market.read s m) L.side := by
      unfold kSideOf
      cases L.side == SIDE_LONG
      all_goals rfl
    unfold Percolator.Core.Kernels.settleAndRefreshLeg at h
    ctx_peel h
    simp only [hc, ↓reduceIte] at h
    ctx_peel h
    rw [hks, hM] at h
    simp only [hg, hl, ↓reduceIte] at h
    bdn loss sA hk1
    obtain ⟨hq, hstep⟩ := mulDiv64CeilSat_spec (by decide) (room.mono (by omega)) hk1
    obtain rfl : loss = lossOf L (kSideOf M L.side) := u64_eq_ofNat hq
    have c := c.stackOnly f hstep.2.1
    bdn x sB hk2
    exact firewallQ_effect f L.posPnl _ ab c.rd c.rm c.rh c.rl hk2
  refine effect_trans fw ?_
  show SettleEffect _ (flipMkt _ _)
  unfold flipMkt
  split
  · rename_i hf
    have ha := hf.2
    simp only [Bool.and_eq_true, beq_iff_eq] at ha
    exact effect_flip _ ha.1
  · exact effect_keep rfl rfl rfl rfl rfl

/-- Both settlement shapes and laws, derived from the actual compiled stages.
The firewall charges shortfall before crediting loser payments. The optional wind-down
flip precedes winner realization. Margin synchronization preserves market fields. -/
theorem compiled_settleAndRefreshLeg_insBufShape {pid : Pubkey} {sg : List Pubkey}
    {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s s' : SvmState} {rr : UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (Percolator.Core.Kernels.legPtrAt p slotIdx) = L)
    (hSp : StackRoom s (40 + 8 + 8))
    (run : Percolator.Core.Kernels.settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s')
    {m1 m2 : ChainAcct} (hm1 : mktOf m1 = M) (hm2 : mktOf m2 = Market.read s' m) :
    InsSettleShape m1 m2 ∧ BufChargeShape m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      ∃ M', Market.read s' m = M' ∧ mktOf m2 = M' := by
  have eff := settle_effect pf hi curSlot ab hD hM hH hL hSp run
  obtain ⟨hIns, hBuf⟩ := effect_shapes eff hm1 hm2
  exact ⟨hIns, hBuf, mktInsStepLaw_of_insSettleShape hIns,
    mktBufStepLaw_of_settleChargeRecord hIns hBuf, Market.read s' m, rfl, hm2⟩

end Percolator.Verify.AbstractCoreInsBufLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreInsBufLink."
