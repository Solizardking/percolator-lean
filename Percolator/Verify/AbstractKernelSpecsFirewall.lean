/-
  Percolator.Verify.AbstractKernelSpecsFirewall
  `settleFirewallLoss` step model, firewall accounting, saturating gain credit and winner normalization.
-/
import Percolator.Verify.AbstractKernelSpecsSync
namespace Percolator.Core.Kernels.Specs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedChainComposition (MktGlobalInv mktFrozenFields)
theorem ite_bind_unit {β : Type} (c : Prop) [Decidable c] (A : SolanaM Unit) (k : Unit → SolanaM β) :
    ((if c then A else pure ()) >>= k) = (if c then A >>= k else k ()) := by
  grind
def burnStep (m : Ptr) (pb : UInt64) : SolanaM Unit :=
  if pb > 0 then (Market.sub_totalPosPnl m pb >>= fun _ => pure ()) else pure ()
def freeStep (p : Ptr) (freeCap fd : UInt64) : SolanaM Unit :=
  if fd > 0 then PortfolioHeader.set_capital p (freeCap - fd) else pure ()
def lockStep (p lp : Ptr) (legLock ld : UInt64) : SolanaM Unit :=
  if ld > 0 then
    (Leg.set_lockedMm lp (legLock - ld) >>= fun _ =>
      PortfolioHeader.sub_totalLockedMm p ld >>= fun _ => pure ())
  else pure ()
def capStep (d m : Ptr) (capDeb : UInt64) : SolanaM Unit :=
  if capDeb > 0 then (Dex.sub_totalCapital d capDeb >>= fun _ => creditMarketFromLoser d m capDeb) else pure ()
def sflModel (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) : SolanaM (UInt64 × UInt64) := do
  let pb := if loss < posPnl then loss else posPnl
  burnStep m pb
  let freeCap ← PortfolioHeader.get_capital p
  let fd := if loss - pb < freeCap then loss - pb else freeCap
  freeStep p freeCap fd
  let legLock ← Leg.get_lockedMm lp
  let ld := if (loss - pb) - fd < legLock then (loss - pb) - fd else legLock
  lockStep p lp legLock ld
  let sf ← writeOffShortfall d m (((loss - pb) - fd) - ld) ab
  capStep d m (fd + ld)
  return (posPnl - pb, sf)
theorem sfl_eq_model (d m p lp : Ptr) (posPnl loss : UInt64) (ab : Bool) :
    settleFirewallLoss d m p lp posPnl loss ab = sflModel d m p lp posPnl loss ab := by
  unfold settleFirewallLoss sflModel burnStep freeStep lockStep capStep
  simp only [ite_bind_unit, bind_assoc, pure_bind]
theorem burnStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (pb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : burnStep m pb s = .ok () s1) :
    ∃ M', Ctx s0 s1 d m p lp D M' H L ∧ M' = { M with totalPosPnl := M.totalPosPnl - pb } ∧
      pb.toNat ≤ M.totalPosPnl.toNat := by
  unfold burnStep at h
  split at h
  all_goals
    ctx_peel h
    fin
  · exact ⟨_, c, rfl, by omega⟩
  · exact ⟨M, c, by simp [u64_eq_zero_of_not_pos ‹_›]⟩
theorem freeStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (freeCap fd : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hfc : freeCap = H.capital) (h : freeStep p freeCap fd s = .ok () s1) :
    ∃ H', Ctx s0 s1 d m p lp D M H' L ∧ H' = { H with capital := H.capital - fd } := by
  unfold freeStep at h
  subst hfc
  split at h
  · obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital _ _ _ _ f.vp h
    exact ⟨_, c.wH f (by decide) (by decide) (c.rh ▸ r) w, rfl⟩
  · fin
    exact ⟨_, c, by simp [u64_eq_zero_of_not_pos ‹_›]⟩
theorem lockStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (legLock ld : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (hll : legLock = L.lockedMm) (h : lockStep p lp legLock ld s = .ok () s1) :
    ∃ H' L', Ctx s0 s1 d m p lp D M H' L' ∧ H' = { H with totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ (ld > 0 → ld.toNat ≤ H.totalLockedMm.toNat) := by
  unfold lockStep at h
  subst hll
  split at h
  all_goals
    ctx_peel h
    fin
  · exact ⟨_, _, c, rfl, rfl, fun _ => by omega⟩
  · exact ⟨_, _, c, by simp [u64_eq_zero_of_not_pos ‹_›], by simp [u64_eq_zero_of_not_pos ‹_›], (absurd · ‹_›)⟩
theorem capStep_spec {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (capDeb : UInt64)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : capStep d m capDeb s = .ok () s1) :
    ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧ capDeb.toNat ≤ D.totalCapital.toNat ∧
      D' = { D with totalCapital := D.totalCapital - capDeb,
                    totalInsurance := D.totalInsurance + minU capDeb M.insFronted,
                    totalResidual := D.totalResidual + (capDeb - minU capDeb M.insFronted) } ∧
      M' = { M with insFronted := M.insFronted - minU capDeb M.insFronted,
                    insurance := M.insurance + minU capDeb M.insFronted,
                    cumRepaid := M.cumRepaid + minU capDeb M.insFronted,
                    realizedPool := M.realizedPool + (capDeb - minU capDeb M.insFronted) } ∧
      bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') := by
  unfold capStep at h
  split at h
  · ctx_peel h
    obtain ⟨⟨D2, M2, c2, rfl, rfl, -, hsum⟩, hbR, -⟩ := creditMarketFromLoser_core f capDeb _ _ c.rd c.rm c.rh c.rl h
    exact ⟨_, _, c.trans c2, by assumption, rfl, rfl, by grind [bucketSum], rfl,
      fun hs => creditLoss_solv M.realizedPool M.insFronted M.totalPosPnl _ hbR hs⟩
  · fin
    obtain rfl := u64_eq_zero_of_not_pos ‹_›
    exact ⟨D, M, c, by simp [minU_zero_left]⟩
theorem writeOff_unified {s0 s s1 : SvmState} {d m p lp : Ptr} (f : Frame d m p lp) (sf ret : UInt64)
    (allowBankrupt : Bool) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L)
    (h : writeOffShortfall d m sf allowBankrupt s = .ok ret s1) :
    ret = sf ∧ (sf ≠ 0 → allowBankrupt = true) ∧ ∃ D' M', Ctx s0 s1 d m p lp D' M' H L ∧
    D' = { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
                  totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
                  totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    M' = { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
                  insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
                  insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
                  cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
                  realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) } ∧
    bucketSum D' = bucketSum D ∧ D'.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M') := by
  obtain ⟨hr, ⟨rfl, c2⟩ | ⟨hne, hab, D', M', c2, hD, hM, hb, hv, hs⟩⟩ :=
    writeOffShortfall_spec f sf ret allowBankrupt s s1 c.rd c.rm c.rh c.rl h
  · exact ⟨hr, fun h => absurd rfl h, D, M, c.trans c2, by simp [minU_zero_left]⟩
  · exact ⟨hr, fun _ => hab, _, _, c.trans c2, hD, hM, hb, hv, hs⟩
section Firewall
variable {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (allowBankrupt : Bool)
    (s s' : SvmState) (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss allowBankrupt s = .ok ret s')
include f hD hM hH hL h
set_option hygiene false in
local notation "FirewallAccounting" =>
    let pb := minU loss posPnl
    let fd := minU (loss - pb) H.capital
    let ld := minU ((loss - pb) - fd) L.lockedMm
    ret.1 = posPnl - pb ∧ ret.2 = ((loss - pb) - fd) - ld ∧ (ret.2 ≠ 0 → allowBankrupt = true) ∧
    pb.toNat ≤ M.totalPosPnl.toNat ∧ ∃ D' M' H' L', Ctx s s' d m p lp D' M' H' L' ∧
      H' = { H with capital := H.capital - fd, totalLockedMm := H.totalLockedMm - ld } ∧
      L' = { L with lockedMm := L.lockedMm - ld } ∧ D'.totalCapital = D.totalCapital - (fd + ld) ∧
      D'.vaultBalance = D.vaultBalance ∧ D'.totalRewards = D.totalRewards ∧ M'.totalPosPnl = M.totalPosPnl - pb ∧
      bucketSum D' = bucketSum D ∧ (Cons5 D → Cons5 D') ∧ (MktPnlSolvent M → MktPnlSolvent M') ∧
      (ret.2 ≠ 0 → H'.capital = 0 ∧ L'.lockedMm = 0)

theorem firewall_outcome : FirewallAccounting ∧ MktRel D (Dex.read s' d) M (Market.read s' m) (ret.2 = 0) := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model, sflModel] at h
  bd
  obtain ⟨M1, c, rfl, hpbLe⟩ := burnStep_spec f _ c hk
  ctx_peel h
  bd
  obtain ⟨H2, c, rfl⟩ := freeStep_spec f _ _ c rfl hk
  ctx_peel h
  bd
  obtain ⟨H3, L3, c, rfl, rfl, _⟩ := lockStep_spec f _ _ c rfl hk
  bd
  obtain ⟨rfl, hab, D2, M2, c, rfl, rfl, hb2, hv2, hs2⟩ := writeOff_unified f _ _ allowBankrupt c hk
  bd
  obtain ⟨D3, M3, c, _, rfl, rfl, hb3, hv3, hs3⟩ := capStep_spec f _ c hk
  obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨⟨rfl, rfl, hab, hpbLe, _, _, _, _, c, rfl, rfl, rfl, rfl, rfl, rfl, hb3.trans hb2,
      fun h5 => (hb3.trans hb2).trans (h5.trans (congrArg UInt64.toNat (hv3.trans hv2)).symm),
      fun hs => hs3 (hs2 (by grind [MktPnlSolvent])), fun hne => by grind [minU]⟩,
    c.rd ▸ c.rm ▸ ⟨fun hI => credit_mkt_inv_spec (credit_mkt_inv_spec hI), rfl, fun _ => rfl, _, id, rfl, rfl⟩⟩

theorem settleFirewallLoss_spec : FirewallAccounting :=
  (firewall_outcome f posPnl loss allowBankrupt s s' ret hD hM hH hL h).1
end Firewall
/-! ### 12. `settleAndRefreshLeg` -/
theorem storeU8_sp {q o : UInt64} {v : UInt8} {s s' : SvmState} (h : storeU8 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU8_stackSp h
theorem storeU64_sp {q o v : UInt64} {s s' : SvmState} (h : storeU64 q o v s = .ok () s') :
    s'.stackSp = s.stackSp := storeU64_stackSp h
theorem StackStep.of_sp {s s1 s2 : SvmState} {k : Nat} (h : StackStep s s1 k) (e : s2.stackSp = s1.stackSp) :
    StackStep s s2 k := PeelFrameAuto.StackStep.trans_sp_eq h e
theorem satAddGain_toNat (a pp tp : UInt64) :
    (satAddGain a pp tp).toNat + tp.toNat ≤ 2 ^ 64 - 1 ∧ (satAddGain a pp tp).toNat ≤ a.toNat := by
  grind [satAddGain]
theorem creditSatGain_spec {d m p lp : Ptr} (f : Frame d m p lp) (posPnl rawGain r : UInt64) (s s' : SvmState)
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L) (h : creditSatGain m posPnl rawGain s = .ok r s') :
    let gain := satAddGain rawGain posPnl M.totalPosPnl
    r = posPnl + gain ∧ s'.stackSp = s.stackSp ∧ gain.toNat + M.totalPosPnl.toNat ≤ 2 ^ 64 - 1 ∧
    Ctx s s' d m p lp D { M with totalPosPnl := M.totalPosPnl + gain } H L := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold creditSatGain at h
  getM Market.get_totalPosPnl_ok_iff
  setM Market.read_after_set_totalPosPnl
  obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  exact ⟨hr, storeU64_sp hk, (satAddGain_toNat rawGain posPnl M.totalPosPnl).1, c⟩
theorem fronted_mkt_inv_s {M : Market} {pos rPool totPnl availIns : UInt64} (hI : MktGlobalInv M)
    (hRP : rPool = M.realizedPool) (hAv : M.maxFrontBps = 0 → availIns = 0)
    (hg : totPnl.toNat ≤ rPool.toNat + availIns.toNat ∧ pos.toNat ≤ totPnl.toNat) :
    MktGlobalInv { M with realizedPool := M.realizedPool - minU pos rPool,
                          insurance := M.insurance - (pos - minU pos rPool),
                          insFronted := M.insFronted + (pos - minU pos rPool),
                          cumFronted := M.cumFronted + (pos - minU pos rPool),
                          totalPosPnl := M.totalPosPnl - pos } := by
  rw [hRP] at hg ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  exact ⟨h1, h2, h3, by grind [minU], fun hb => by grind [minU], h6⟩
theorem winner_norm_rel {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret)
    (hm : ret = 0 → M.maxFrontBps = 0 → M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∨ pos = 0) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) ∧
      MktRel D D2 M M2 ∧ (H2.magic, H2.dex) = (H.magic, H.dex) := by
  rcases wo with ⟨-, c⟩ | ⟨hr0, hp, D2, M2, H2, c, -, hb, hV, hsol, ⟨hle, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id, MktRel.refl, rfl⟩
  all_goals refine ⟨_, _, _, c, rfl, hb, hV, hsol, ⟨fun hI => ?_, rfl, fun _ => rfl,
    0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hI
    exact ⟨h1, h2, h3, by grind, h5⟩
  · by_cases hmb : M.maxFrontBps = 0
    · rcases hm hr0 hmb with hle | rfl
      · exact fronted_mkt_inv_s hI rfl (fun _ => rfl) ⟨by simpa using Nat.le_trans hp hle, Nat.le_refl _⟩
      · simpa [minU_zero_left] using hI
    · exact fronted_mkt_inv_s (totPnl := pos) (availIns := pos) hI rfl (fun h => absurd h hmb)
        ⟨by omega, Nat.le_refl _⟩
theorem winner_norm {s s2 : SvmState} {d m p lp : Ptr} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    {pos ret : UInt64} (wo : WinnerOut s s2 d m p lp D M H L pos ret) :
    ∃ D2 M2 H2, Ctx s s2 d m p lp D2 M2 H2 L ∧ H2.totalLockedMm = H.totalLockedMm ∧
      bucketSum D2 = bucketSum D ∧ D2.vaultBalance = D.vaultBalance ∧ (MktPnlSolvent M → MktPnlSolvent M2) := by
  rcases wo with ⟨-, c⟩ | ⟨-, -, D2, M2, H2, c, -, hb, hV, hsol, hf⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, id⟩
  · rcases hf with ⟨-, -, -, rfl⟩ | ⟨-, -, rfl⟩
    all_goals exact ⟨D2, M2, _, c, rfl, hb, hV, hsol⟩
end Percolator.Core.Kernels.Specs

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Core.Kernels.Specs."
