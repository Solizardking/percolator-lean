/-
  Percolator.Verify.AbstractBufferShortfallKernels
  Compiled kernel-level buffer shortfall waterfall (`writeOffShortfall`,
  `settleFirewallLoss`, `settleAndRefreshLeg`), non-bankrupt zero-charge frame,
  and cross-market sibling isolation with kernel-checked 2-market order witness.
-/
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.TypedCommitAndSplBridge
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractBufferShortfallKernels

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs

/-! ## 1. Exact Collateral Waterfall & Compiled Settlement Kernels -/

/-- Saturating natural subtraction expressing the genuine shortfall after own PnL,
    free portfolio capital, and target-leg locked margin. -/
def genuineShortfall (loss posPnl freeCapital lockedMm : Nat) : Nat :=
  loss - posPnl - freeCapital - lockedMm

private theorem toNat_sub_minU (a b : UInt64) : (a - minU a b).toNat = a.toNat - min a.toNat b.toNat := by
  have hm := minU_toNat a b
  rw [UInt64.toNat_sub_of_le a (minU a b) (UInt64.le_iff_toNat_le.mpr (hm ▸ Nat.min_le_left _ _)), hm]

/-- No arithmetic in the 3-step `minU` collateral waterfall wraps. -/
theorem waterfall_shortfall_toNat (loss pos cap lock : UInt64) :
    let pb := minU loss pos
    let fd := minU (loss - pb) cap
    let ld := minU (loss - pb - fd) lock
    (loss - pb - fd - ld).toNat = genuineShortfall loss.toNat pos.toNat cap.toNat lock.toNat := by
  dsimp only [genuineShortfall]
  rw [toNat_sub_minU, toNat_sub_minU, toNat_sub_minU]
  omega

/-- Exact endpoint accounting for a compiled settlement's capped buffer charge. -/
def ChargeEffect (M N : Market) (sf : UInt64) : Prop :=
  N.buffer = M.buffer - minU sf M.buffer ∧
  N.cumBadDebtPaid = M.cumBadDebtPaid + minU sf M.buffer

/-- Exact saturated ceiling loss computed by the compiled settlement kernel. -/
def settlementLoss (M : Market) (L : Leg) : UInt64 :=
  let k := if L.side == SIDE_LONG then M.kLong else M.kShort
  if (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true ∧ L.entryK > k then
    UInt64.ofNat (min (2 ^ 64 - 1)
      ((L.rawBasis.toNat * (L.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
        (POS_SCALE * K_SCALE).toNat))
  else 0

/-- The returned shortfall equals the input leg's exact waterfall genuine shortfall. -/
def SettlementExact (M : Market) (H : PortfolioHeader) (L : Leg) (ret : UInt64) : Prop :=
  ret.toNat = genuineShortfall (settlementLoss M L).toNat L.posPnl.toNat H.capital.toNat L.lockedMm.toNat

/-- Compiled `writeOffShortfall` charges `minU sf M.buffer` and rejects positive shortfall when `ab = false`. -/
theorem compiled_writeOff_counter {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) (ab : Bool) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (run : writeOffShortfall d m sf ab s = .ok ret t) :
    ∃ D' N, Ctx s t d m p lp D' N H L ∧ ret = sf ∧ ChargeEffect M N sf ∧ (sf ≠ 0 → ab = true) := by
  obtain ⟨hr, cases⟩ := writeOffShortfall_spec f sf ret ab s t hD hM hH hL run
  rcases cases with ⟨hz, c⟩ | ⟨_, ha, D', N, c, _, hN, _⟩
  · exact ⟨D, M, c, hr, ⟨by rw [hz, minU_zero_left, UInt64.sub_zero],
      by rw [hz, minU_zero_left, UInt64.add_zero]⟩, fun h => (h hz).elim⟩
  · exact ⟨D', N, c, hr, ⟨by rw [hN], by rw [hN]⟩, fun _ => ha⟩

/-- Compiled `writeOffShortfall` with `ab = false` forces `sf = 0` and leaves `Market` unchanged. -/
theorem nonbankrupt_writeOff_never_charges {d m p lp : Ptr} (f : Frame d m p lp)
    (sf ret : UInt64) {s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (run : writeOffShortfall d m sf false s = .ok ret t) :
    sf = 0 ∧ ret = 0 ∧ Market.read t m = M := by
  obtain ⟨hr, cases⟩ := writeOffShortfall_spec f sf ret false s t hD hM hH hL run
  rcases cases with ⟨hz, c⟩ | ⟨_, bad, _⟩
  · exact ⟨hz, hr.trans hz, c.rm⟩
  · cases bad

private theorem compiled_firewall_counter {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) (ab : Bool) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (h : settleFirewallLoss d m p lp pos loss ab s = .ok ret t) :
    ChargeEffect M (Market.read t m) ret.2 := by
  let pb := minU loss pos
  let fd := minU (loss - pb) H.capital
  let ld := minU (loss - pb - fd) L.lockedMm
  have c : Ctx s s d m p lp D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pos then loss else pos) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, _⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < H.capital then loss - pb else H.capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, _⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < L.lockedMm then loss - pb - fd else L.lockedMm) = ld from rfl] at h
  bd
  obtain ⟨H3, L3, c, _⟩ := lockStep_spec f _ ld c rfl hk
  bd
  obtain ⟨D2, M2, c2, hr, hEff, _⟩ := compiled_writeOff_counter f _ _ ab c.rd c.rm c.rh c.rl hk
  have c := c.trans c2
  bd
  obtain ⟨D3, M3, c, _, _, hM3, _⟩ := capStep_spec f (fd + ld) c hk
  obtain ⟨he, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  cases he
  rw [c.rm, hM3, hr, hEff.1, hEff.2, hM1]
  exact ⟨rfl, rfl⟩

/-- Compiled bankruptcy firewall charges exactly `min sf M.buffer` and adds it mod `2^64` to `cumBadDebtPaid`. -/
theorem compiled_bankruptcy_firewall_buffer_charge_exact {d m p lp : Ptr} (f : Frame d m p lp)
    (pos loss : UInt64) {s t : SvmState} {ret : UInt64 × UInt64}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s lp = L) (run : settleFirewallLoss d m p lp pos loss true s = .ok ret t) :
    let sf := genuineShortfall loss.toNat pos.toNat H.capital.toNat L.lockedMm.toNat
    let charge := min sf M.buffer.toNat
    let uncovered := sf - charge
    ret.2.toNat = sf ∧ charge + uncovered = sf ∧
      (Market.read t m).buffer.toNat + charge = M.buffer.toNat ∧
      (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid + minU ret.2 M.buffer ∧
      (Market.read t m).cumBadDebtPaid.toNat = (M.cumBadDebtPaid.toNat + charge) % 2 ^ 64 := by
  dsimp only
  obtain ⟨_, hs, _⟩ := settleFirewallLoss_spec f pos loss true s t ret hD hM hH hL run
  have hsNat := (congrArg UInt64.toNat hs).trans (waterfall_shortfall_toNat ..)
  obtain ⟨hb, hc⟩ := compiled_firewall_counter f pos loss true hD hM hH hL run
  have ch := (minU_toNat ret.2 M.buffer).trans (by rw [hsNat])
  refine ⟨hsNat, by omega, ?_, hc, by rw [hc, UInt64.toNat_add, ch]⟩
  rw [hb, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (ch ▸ Nat.min_le_right _ _)), ch]
  omega

/-- Full compiled `settleAndRefreshLeg` satisfies exact `ChargeEffect` and `SettlementExact`. -/
theorem compiled_settle_charge_effect {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64) (ab : Bool)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok ret t) :
    ChargeEffect M (Market.read t m) ret ∧ SettlementExact M H L ret := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i ab
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p i) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  have zeroOut (h0 : settlementLoss M L = 0) (hr : ret = 0)
      (hE : (Market.read t m).buffer = M.buffer ∧ (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid) :
      ChargeEffect M (Market.read t m) ret ∧ SettlementExact M H L ret := by
    rw [hr]
    exact ⟨⟨by simpa [minU_zero_left] using hE.1, by simpa [minU_zero_left] using hE.2⟩,
      by simp [SettlementExact, h0, genuineShortfall]⟩
  have finBD {sC : SvmState} {DC : Dex} {MC : Market} {HC : PortfolioHeader} {LC : Leg} {k pp sf : UInt64}
      (cC : Ctx s sC d m p (legPtrAt p i) DC MC HC LC) (rC : StackRoom sC 48)
      (hF : finK d m p i cur k pp sf sC = .ok ret t) :
      ret = sf ∧ (Market.read t m).buffer = MC.buffer ∧ (Market.read t m).cumBadDebtPaid = MC.cumBadDebtPaid := by
    obtain ⟨hr, _, _, _, _, c2, _, _, _, _, _, _, _, sf2, hsf2, hb2, hc2⟩ :=
      finK_spec pf hi cur k pp sf ret sC t cC.rd cC.rm cC.rh cC.rl rC hRW hF
    have hz : sf2 = 0 := hsf2 trivial
    exact ⟨hr, by rw [c2.rm, hb2, hz, minU_zero_left, UInt64.sub_zero],
      by rw [c2.rm, hc2, hz, minU_zero_left, UInt64.add_zero]⟩
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases active : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  · simp only [active, ↓reduceIte] at h
    ctx_peel h
    have hd : 0 < (POS_SCALE * K_SCALE).toNat := by decide
    generalize hks :
      s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) = k at h
    have keq : k = if L.side == SIDE_LONG then M.kLong else M.kShort := by
      refine hks.symm.trans ?_
      split
      · exact congrArg Market.kLong hM
      · exact congrArg Market.kShort hM
    by_cases gain : k > L.entryK
    · simp only [gain, ↓reduceIte] at h
      bdn rg sA hk1
      obtain ⟨_, step⟩ := mulDiv64Sat_spec hd (room.mono (by omega)) hk1
      have c := c.stackOnly f step.2.1
      bdn pn sB hk2
      obtain ⟨_, spB, _, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      obtain ⟨hr, hb, hc⟩ := finBD c (StackStep.room_after room (StackStep.of_sp step.1 spB)) h
      have noLoss : ¬ L.entryK > k := fun loss => by
        have := UInt64.lt_iff_toNat_lt.mp gain
        have := UInt64.lt_iff_toNat_lt.mp loss
        omega
      refine zeroOut ?_ hr ⟨hb, hc⟩
      unfold settlementLoss
      rw [← keq]
      simp [noLoss]
    · simp only [gain, ↓reduceIte] at h
      by_cases lossBranch : L.entryK > k
      · simp only [lossBranch, ↓reduceIte] at h
        bdn loss sA hk1
        obtain ⟨lossNat, step⟩ := mulDiv64CeilSat_spec hd (room.mono (by omega)) hk1
        have lossEq : settlementLoss M L = loss := by
          apply UInt64.toNat_inj.mp
          have bound : min (2 ^ 64 - 1)
              ((L.rawBasis.toNat * (L.entryK - k).toNat + (POS_SCALE * K_SCALE).toNat - 1) /
                (POS_SCALE * K_SCALE).toNat) < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
          simpa only [settlementLoss, ← keq, active, lossBranch, and_self, ↓reduceIte,
            UInt64.toNat_ofNat', Nat.mod_eq_of_lt bound] using lossNat.symm
        have c := c.stackOnly f step.2.1
        bdn x sB hk2
        have eff := compiled_firewall_counter f L.posPnl loss ab c.rd c.rm c.rh c.rl hk2
        obtain ⟨_, sfEq, _, _, D1, M1, H1, L1, cB, _⟩ :=
          settleFirewallLoss_spec f L.posPnl loss ab _ sB x c.rd c.rm c.rh c.rl hk2
        rw [cB.rm] at eff
        have c := c.trans cB
        have st : StackStep s sB 8 := StackStep.of_sp step.1 (hSF _ _ _ _ _ hk2)
        have finish {sC : SvmState} {N : Market} (cC : Ctx s sC d m p (legPtrAt p i) D1 N H1 L1)
            (fr : N.buffer = M1.buffer ∧ N.cumBadDebtPaid = M1.cumBadDebtPaid)
            (rC : StackRoom sC 48) (run : finK d m p i cur k x.1 x.2 sC = .ok ret t) :
            ChargeEffect M (Market.read t m) ret ∧ SettlementExact M H L ret := by
          obtain ⟨hr, hb, hc⟩ := finBD cC rC run
          rw [hr]
          refine ⟨⟨hb.trans (fr.1.trans eff.1), hc.trans (fr.2.trans eff.2)⟩, ?_⟩
          unfold SettlementExact
          rw [lossEq, sfEq, waterfall_shortfall_toNat]
        by_cases positive : x.2 > 0
        · simp only [positive, ↓reduceIte] at h
          ctx_peel h
          by_cases flip : (M1.status == STATUS_ACTIVE && M1.buffer == 0) = true
          · simp only [flip, ↓reduceIte] at h
            setM Market.read_after_set_status
            exact finish c ⟨rfl, rfl⟩ (StackStep.room_after room (StackStep.of_sp st (storeU8_sp hk))) h
          · simp only [flip, Bool.false_eq_true, ↓reduceIte] at h
            exact finish c ⟨rfl, rfl⟩ (StackStep.room_after room st) h
        · simp only [positive, ↓reduceIte] at h
          exact finish c ⟨rfl, rfl⟩ (StackStep.room_after room st) h
      · simp only [lossBranch, ↓reduceIte] at h
        obtain ⟨hr, hb, hc⟩ := finBD c (room.mono (by omega)) h
        refine zeroOut ?_ hr ⟨hb, hc⟩
        unfold settlementLoss
        rw [← keq]
        simp [lossBranch]
  · simp only [active, Bool.false_eq_true, ↓reduceIte] at h
    bdn v s1 hk
    have wspec := realizeWinnerPnl_spec f L.posPnl v s s1 hD hM hH hL (room.mono (by omega)) hk
    have hWBD : (Market.read s1 m).buffer = M.buffer ∧ (Market.read s1 m).cumBadDebtPaid = M.cumBadDebtPaid := by
      rcases wspec with ⟨_, c0⟩ | ⟨_, _, _, _, _, c0, _, _, _, _, ⟨_, _, he, _⟩ | ⟨_, he, _⟩⟩
      · exact c0.rm ▸ ⟨rfl, rfl⟩
      · exact c0.rm ▸ he ▸ ⟨rfl, rfl⟩
      · exact c0.rm ▸ he ▸ ⟨rfl, rfl⟩
    obtain ⟨D1, M1, H1, c, _⟩ := winner_norm wspec
    rw [c.rm] at hWBD
    have step1 := hRW _ _ _ _ (room.mono (by omega)) hk
    setL Leg.read_after_set_posPnl
    bdn v2 s2 hk2
    obtain ⟨_, _, _, _, c2, _⟩ := syncLegMargins_spec pf hi cur _ s2 c.rd c.rm c.rh c.rl
      (StackStep.room_after (room.mono (by omega)) (StackStep.of_sp step1 (storeU64_sp hk))) hk2
    obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
    exact zeroOut (by simp [settlementLoss, active]) hr (c2.rm ▸ hWBD)

/-- Full compiled bankruptcy settlement exposes its computed loss and capped charge. -/
theorem compiled_bankruptcy_settle_buffer_charge_exact {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur true s = .ok ret t) :
    let loss := settlementLoss M L
    let sf := genuineShortfall loss.toNat L.posPnl.toNat H.capital.toNat L.lockedMm.toNat
    let charge := min ret.toNat M.buffer.toNat
    let uncovered := ret.toNat - charge
    ret.toNat = sf ∧ charge + uncovered = ret.toNat ∧
      (loss = 0 → ret = 0) ∧ ChargeEffect M (Market.read t m) ret := by
  obtain ⟨effect, exactSf⟩ := compiled_settle_charge_effect pf hi cur true hD hM hH hL room run
  have hLe : min ret.toNat M.buffer.toNat ≤ ret.toNat := Nat.min_le_left _ _
  refine ⟨exactSf, by omega, fun zero => ?_, effect⟩
  exact UInt64.toNat_inj.mp (by simpa [SettlementExact, zero, genuineShortfall] using exactSf)

/-- Non-bankrupt `settleAndRefreshLeg` (`ab = false`) always returns `0` and preserves `buffer` and `cumBadDebtPaid`. -/
theorem nonbankrupt_settle_never_charges_buffer {d m p : Ptr} (pf : PFrame d m p)
    {i : UInt64} (hi : i.toNat < 8) (cur : UInt64)
    {s t : SvmState} {ret : UInt64} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p i) = L) (room : StackRoom s 56)
    (run : settleAndRefreshLeg d m p i cur false s = .ok ret t) :
    ret = 0 ∧ (Market.read t m).buffer = M.buffer ∧ (Market.read t m).cumBadDebtPaid = M.cumBadDebtPaid := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i false
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctx, _, _, _, _, _, _, market⟩, noLoss⟩ :=
    settleAndRefreshLeg_core pf hi cur false s t ret hD hM hH hL room hSF hRW run
  have hz : ret = 0 := Classical.byContradiction fun hne => Bool.false_ne_true (noLoss hne)
  obtain ⟨sf, hsf, hb, hc⟩ := market.badDebt
  have hsf0 : sf = 0 := hsf hz
  exact ⟨hz, by rw [ctx.rm, hb, hsf0, minU_zero_left, UInt64.sub_zero],
    by rw [ctx.rm, hc, hsf0, minU_zero_left, UInt64.add_zero]⟩

end Percolator.Verify.AbstractBufferShortfallKernels

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractBufferShortfallKernels."
