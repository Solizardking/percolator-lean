import Percolator.Verify.AbstractKernelSpecs
import LeanSVM.Verify.Hygiene
/-!
# Exact functional model of the settlement sub-kernels (Issue #171, keystone)

Pure record-level functions (`creditMkt`, `writeOffMkt`, `firewallQ`, `winnerQ`) that pin the
exact post-state `Dex`, `Market`, `PortfolioHeader`, and `Leg` of the compiled Core kernels
`settleFirewallLoss` and `realizeWinnerPnl`, each proved once against the compiled kernel.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleModel
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-- The four typed records a per-leg Core kernel reads and writes. -/
structure Quad where
  dex : Dex
  mkt : Market
  hdr : PortfolioHeader
  leg : Leg

/-- A `UInt64` is pinned by its `toNat` value. -/
theorem u64_eq_ofNat {x : UInt64} {n : Nat} (h : x.toNat = n) : x = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (h ▸ x.toNat_lt)]
  exact h

/-- Exact market after `creditMarketFromLoser` routes `c` (repaying `insFronted` first). -/
def creditMkt (M : Market) (c : UInt64) : Market :=
  { M with insFronted := M.insFronted - minU c M.insFronted,
           insurance := M.insurance + minU c M.insFronted,
           cumRepaid := M.cumRepaid + minU c M.insFronted,
           realizedPool := M.realizedPool + (c - minU c M.insFronted) }

/-- Exact dex after `creditMarketFromLoser` routes `c` into market `M`. -/
def creditDex (D : Dex) (M : Market) (c : UInt64) : Dex :=
  { D with totalInsurance := D.totalInsurance + minU c M.insFronted,
           totalResidual := D.totalResidual + (c - minU c M.insFronted) }

/-- Exact market after `writeOffShortfall` charges `min sf buffer` (identity when `sf = 0`). -/
def writeOffMkt (M : Market) (sf : UInt64) : Market :=
  { M with buffer := M.buffer - minU sf M.buffer, cumBadDebtPaid := M.cumBadDebtPaid + minU sf M.buffer,
           insFronted := M.insFronted - minU (minU sf M.buffer) M.insFronted,
           insurance := M.insurance + minU (minU sf M.buffer) M.insFronted,
           cumRepaid := M.cumRepaid + minU (minU sf M.buffer) M.insFronted,
           realizedPool := M.realizedPool + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) }

/-- Exact dex after `writeOffShortfall` charges `min sf buffer` from market `M`. -/
def writeOffDex (D : Dex) (M : Market) (sf : UInt64) : Dex :=
  { D with totalBuffer := D.totalBuffer - minU sf M.buffer,
           totalInsurance := D.totalInsurance + minU (minU sf M.buffer) M.insFronted,
           totalResidual := D.totalResidual + (minU sf M.buffer - minU (minU sf M.buffer) M.insFronted) }

/-- Burned `posPnl` of the firewall waterfall. -/
def fwBurn (posPnl loss : UInt64) : UInt64 := minU loss posPnl
/-- Free-capital debit of the firewall waterfall. -/
def fwFree (q : Quad) (posPnl loss : UInt64) : UInt64 := minU (loss - fwBurn posPnl loss) q.hdr.capital
/-- Isolated `lockedMm` debit of the firewall waterfall. -/
def fwLock (q : Quad) (posPnl loss : UInt64) : UInt64 :=
  minU (loss - fwBurn posPnl loss - fwFree q posPnl loss) q.leg.lockedMm
/-- Gross shortfall left after `posPnl`, free capital, and the leg's own `lockedMm`. -/
def fwShortfall (q : Quad) (posPnl loss : UInt64) : UInt64 :=
  loss - fwBurn posPnl loss - fwFree q posPnl loss - fwLock q posPnl loss

/-- Exact post-state of `settleFirewallLoss`. -/
def firewallQ (q : Quad) (posPnl loss : UInt64) : Quad :=
  let cap := fwFree q posPnl loss + fwLock q posPnl loss
  let M1 : Market := { q.mkt with totalPosPnl := q.mkt.totalPosPnl - fwBurn posPnl loss }
  let M2 := writeOffMkt M1 (fwShortfall q posPnl loss)
  let D2 := writeOffDex q.dex M1 (fwShortfall q posPnl loss)
  { dex := { D2 with totalCapital := D2.totalCapital - cap,
                     totalInsurance := D2.totalInsurance + minU cap M2.insFronted,
                     totalResidual := D2.totalResidual + (cap - minU cap M2.insFronted) },
    mkt := creditMkt M2 cap,
    hdr := { q.hdr with capital := q.hdr.capital - fwFree q posPnl loss,
                        totalLockedMm := q.hdr.totalLockedMm - fwLock q posPnl loss },
    leg := { q.leg with lockedMm := q.leg.lockedMm - fwLock q posPnl loss } }

/-- `settleFirewallLoss` refines `firewallQ` exactly, returning `(posPnl - burn, shortfall)`. -/
theorem settleFirewallLoss_exact {d m p lp : Ptr} (f : Frame d m p lp) (posPnl loss : UInt64) (ab : Bool)
    {s s' : SvmState} (ret : UInt64 × UInt64) {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp posPnl loss ab s = .ok ret s') :
    ret = (posPnl - fwBurn posPnl loss, fwShortfall ⟨D, M, H, L⟩ posPnl loss) ∧
    (ret.2 ≠ 0 → ab = true) ∧ (fwBurn posPnl loss).toNat ≤ M.totalPosPnl.toNat ∧
    Ctx s s' d m p lp (firewallQ ⟨D, M, H, L⟩ posPnl loss).dex (firewallQ ⟨D, M, H, L⟩ posPnl loss).mkt
      (firewallQ ⟨D, M, H, L⟩ posPnl loss).hdr (firewallQ ⟨D, M, H, L⟩ posPnl loss).leg := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < posPnl then loss else posPnl) = fwBurn posPnl loss from rfl] at h
  bd
  obtain ⟨M1, c, hM1, hpbLe⟩ := burnStep_spec f _ c hk
  ctx_peel h
  simp only [show (if loss - fwBurn posPnl loss < H.capital then loss - fwBurn posPnl loss else H.capital) =
    fwFree ⟨D, M, H, L⟩ posPnl loss from rfl] at h
  bd
  obtain ⟨H2, c, hH2⟩ := freeStep_spec f _ _ c rfl hk
  ctx_peel h
  simp only [show (if loss - fwBurn posPnl loss - fwFree ⟨D, M, H, L⟩ posPnl loss < L.lockedMm
    then loss - fwBurn posPnl loss - fwFree ⟨D, M, H, L⟩ posPnl loss else L.lockedMm) =
    fwLock ⟨D, M, H, L⟩ posPnl loss from rfl] at h
  bd
  obtain ⟨H3, L3, c, hH3, hL3, _⟩ := lockStep_spec f _ _ c rfl hk
  bd
  obtain ⟨hret, hab, D2, M2, c, hD2, hM2, _, _, _⟩ := writeOff_unified f _ _ ab c hk
  bd
  obtain ⟨D3, M3, c, _, hD3, hM3, _, _, _⟩ := capStep_spec f _ c hk
  obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  subst hr0 hret hD2 hM2 hD3 hM3 hM1 hH2 hH3 hL3
  exact ⟨rfl, hab, hpbLe, c⟩

/-- Insurance available for fronting under the cumulative `maxFrontBps` cap. -/
def winnerAvail (M : Market) : UInt64 :=
  let nav := if M.insurance > 0xFFFFFFFFFFFFFFFF - M.insFronted then 0xFFFFFFFFFFFFFFFF
    else M.insurance + M.insFronted
  let capIns := if (M.maxFrontBps.toUInt64 == BPS_DEN) = true then nav
    else UInt64.ofNat (nav.toNat * M.maxFrontBps.toUInt64.toNat / BPS_DEN.toNat)
  if capIns > M.insFronted then
    (if capIns - M.insFronted < M.insurance then capIns - M.insFronted else M.insurance)
  else 0

/-- Which realization path `realizeWinnerPnl` takes: `0` none, `1` pool-backed, `2` fronted. -/
def winnerPath (M : Market) (pos : UInt64) : Nat :=
  if pos = 0 ∨ M.status ≠ STATUS_ACTIVE then 0
  else if M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∧ 0 < M.totalPosPnl.toNat then 1
  else if 0 < M.maxFrontBps.toNat ∧ 0 < M.totalPosPnl.toNat ∧
      M.totalPosPnl.toNat ≤ M.realizedPool.toNat + (winnerAvail M).toNat ∧
      pos.toNat ≤ M.totalPosPnl.toNat then 2
  else 0

/-- Exact post-state of `realizeWinnerPnl` (the leg record is untouched). -/
def winnerQ (q : Quad) (pos : UInt64) : Quad :=
  if winnerPath q.mkt pos = 1 then
    { q with dex := { q.dex with totalResidual := q.dex.totalResidual - pos,
                                 totalCapital := q.dex.totalCapital + pos },
             mkt := { q.mkt with realizedPool := q.mkt.realizedPool - pos,
                                 totalPosPnl := q.mkt.totalPosPnl - pos },
             hdr := { q.hdr with capital := q.hdr.capital + pos } }
  else if winnerPath q.mkt pos = 2 then
    { q with dex := { q.dex with totalResidual := q.dex.totalResidual - minU pos q.mkt.realizedPool,
                                 totalInsurance := q.dex.totalInsurance - (pos - minU pos q.mkt.realizedPool),
                                 totalCapital := q.dex.totalCapital + pos },
             mkt := { q.mkt with realizedPool := q.mkt.realizedPool - minU pos q.mkt.realizedPool,
                                 insurance := q.mkt.insurance - (pos - minU pos q.mkt.realizedPool),
                                 insFronted := q.mkt.insFronted + (pos - minU pos q.mkt.realizedPool),
                                 cumFronted := q.mkt.cumFronted + (pos - minU pos q.mkt.realizedPool),
                                 totalPosPnl := q.mkt.totalPosPnl - pos },
             hdr := { q.hdr with capital := q.hdr.capital + pos } }
  else q

/-- Pending `posPnl` returned by `realizeWinnerPnl`: `0` once realized, else unchanged. -/
def winnerRet (M : Market) (pos : UInt64) : UInt64 := if winnerPath M pos = 0 then pos else 0

/-- `realizeWinnerPnl` refines `winnerQ` / `winnerRet` exactly. -/
theorem realizeWinnerPnl_exact {d m p lp : Ptr} (f : Frame d m p lp) (pos ret : UInt64)
    {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D)
    (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H) (hL : Leg.read s lp = L)
    (hSp : StackRoom s 8) (h : realizeWinnerPnl d m p pos s = .ok ret s') :
    ret = winnerRet M pos ∧
    Ctx s s' d m p lp (winnerQ ⟨D, M, H, L⟩ pos).dex (winnerQ ⟨D, M, H, L⟩ pos).mkt
      (winnerQ ⟨D, M, H, L⟩ pos).hdr L := by
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  unfold realizeWinnerPnl at h
  split at h
  · rename_i hz
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hp : winnerPath M pos = 0 := by
      unfold winnerPath
      simp only [eq_of_beq hz, true_or, ↓reduceIte]
    simp only [winnerRet, winnerQ, hp, ↓reduceIte]
    exact ⟨hr0.trans (eq_of_beq hz).symm, c⟩
  rename_i hnz
  ctx_peel h
  split at h
  · rename_i hst
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hp : winnerPath M pos = 0 := by
      unfold winnerPath
      simp only [ne_eq, bne_iff_ne.mp hst, not_false_eq_true, or_true, ↓reduceIte]
    simp only [winnerRet, winnerQ, hp, ↓reduceIte]
    exact ⟨hr0, c⟩
  rename_i hact
  have hA : M.status = STATUS_ACTIVE := by simpa using hact
  have hP : pos ≠ 0 := by simpa using hnz
  split at h
  · rename_i hc
    ctx_peel h
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le] at hc
    have hp : winnerPath M pos = 1 := by
      unfold winnerPath
      simp only [hP, hA, ne_eq, not_true_eq_false, or_self, ↓reduceIte, UInt64.le_iff_toNat_le.mp hc.1,
        u64_pos_iff.mp hc.2, and_self]
    simp only [winnerRet, winnerQ, hp, ↓reduceIte, Nat.one_ne_zero]
    exact ⟨hr0, by simpa using c⟩
  rename_i hnc
  have hnc' : ¬ (M.totalPosPnl.toNat ≤ M.realizedPool.toNat ∧ 0 < M.totalPosPnl.toNat) := by
    simpa [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] using hnc
  have path0 (hno : ¬ (0 < M.maxFrontBps.toNat ∧ 0 < M.totalPosPnl.toNat ∧
      M.totalPosPnl.toNat ≤ M.realizedPool.toNat + (winnerAvail M).toNat ∧ pos.toNat ≤ M.totalPosPnl.toNat)) :
      winnerPath M pos = 0 := by
    unfold winnerPath
    simp only [hP, hA, ne_eq, not_true_eq_false, or_self, ↓reduceIte, hnc', hno]
  have fin {s1 : SvmState} {avail : UInt64} (c1 : Ctx s s1 d m p lp D M H L) (hav : avail = winnerAvail M)
      (hmf : 0 < M.maxFrontBps.toNat ∧ 0 < M.totalPosPnl.toNat)
      (hf : realizeFrontedPnl d m p pos M.realizedPool M.totalPosPnl avail s1 = .ok ret s') :
      ret = winnerRet M pos ∧
      Ctx s s' d m p lp (winnerQ ⟨D, M, H, L⟩ pos).dex (winnerQ ⟨D, M, H, L⟩ pos).mkt
        (winnerQ ⟨D, M, H, L⟩ pos).hdr L := by
    subst hav
    obtain ⟨-, ⟨hr0, rfl, hno⟩ | ⟨hr0, h1, h2, D', M', H', c', hD', hM', hH', -⟩⟩ :=
      realizeFrontedPnl_spec f pos _ _ _ ret s1 s' c1.rd c1.rm c1.rh c1.rl hf
    · have hp := path0 (fun hx => hno ⟨hx.2.2.1, hx.2.2.2⟩)
      simp only [winnerRet, winnerQ, hp, ↓reduceIte]
      exact ⟨hr0, c1⟩
    · have hle : ¬ M.totalPosPnl.toNat ≤ M.realizedPool.toNat := fun hx => hnc' ⟨hx, hmf.2⟩
      have hp : winnerPath M pos = 2 := by
        unfold winnerPath
        simp only [hP, hA, ne_eq, not_true_eq_false, or_self, ↓reduceIte, hmf, h1, h2, and_self, hle, false_and]
      subst hD' hM' hH'
      simp only [winnerRet, winnerQ, hp, ↓reduceIte]
      exact ⟨hr0, c1.trans c'⟩
  ctx_peel h
  split at h
  · rename_i hmf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmf
    have hmf' : 0 < M.maxFrontBps.toNat ∧ 0 < M.totalPosPnl.toNat :=
      ⟨UInt16.lt_iff_toNat_lt.mp hmf.1, u64_pos_iff.mp hmf.2⟩
    ctx_peel h
    by_cases hb : (M.maxFrontBps.toUInt64 == BPS_DEN) = true
    all_goals simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    all_goals bd
    · obtain ⟨rfl, rfl⟩ := (pure_ok_iff _ _ _ _).mp hk
      refine fin c ?_ hmf' h
      unfold winnerAvail
      simp only [hb, ↓reduceIte]
    · obtain ⟨-, hq, hstep⟩ := mulDiv64_step hSp hk
      refine fin (c.stackOnly f hstep.2.1) ?_ hmf' h
      unfold winnerAvail
      simp only [hb, Bool.false_eq_true, ↓reduceIte, u64_eq_ofNat hq]
  · rename_i hmf
    obtain ⟨hr0, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    have hp := path0 (fun hx => hmf (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨UInt16.lt_iff_toNat_lt.mpr hx.1, u64_pos_iff.mpr hx.2.1⟩))
    simp only [winnerRet, winnerQ, hp, ↓reduceIte]
    exact ⟨hr0, c⟩

end Percolator.Verify.AbstractExactCoreSpecSettleModel

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleModel."
