import Percolator.Verify.AbstractExactCoreSpecSettleNet
import Percolator.Verify.TypedCommitAndSplBridge
import LeanSVM.Verify.Hygiene
/-!
# Exact functional spec of `settleAndRefreshLeg` (Issue #171, keystone)

`settleQ` / `settleRet` pin the exact post-state `Dex`, `Market`, `PortfolioHeader`, `Leg` and the
returned shortfall of the compiled Core kernel `settleAndRefreshLeg` as pure functions of the
pre-state records. `settleAndRefreshLeg_exact` proves the refinement once against the kernel.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettle
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractExactCoreSpecSettleNet
open Percolator.Verify.TypedPnlSolvent (poolNet)

/-- Exact post-state of `syncLegMargins` (dex and market are untouched). -/
def syncQ (q : Quad) (curSlot : UInt64) : Quad :=
  let newMm := UInt64.ofNat (newMarginNat q.leg q.mkt q.mkt.mmBps)
  let newIm := UInt64.ofNat (newMarginNat q.leg q.mkt q.mkt.imBps)
  { q with
    hdr := { q.hdr with
      totalMm := (if q.hdr.totalMm ≥ q.leg.cachedMm then q.hdr.totalMm - q.leg.cachedMm else 0) + newMm,
      totalIm := (if q.hdr.totalIm ≥ q.leg.cachedIm then q.hdr.totalIm - q.leg.cachedIm else 0) + newIm,
      capital := (lockRebal q.leg.lockedMm newMm q.hdr.capital q.hdr.totalLockedMm).2.1,
      totalLockedMm := (lockRebal q.leg.lockedMm newMm q.hdr.capital q.hdr.totalLockedMm).2.2 },
    leg := { q.leg with
      cachedMm := newMm, cachedIm := newIm, lastRefreshSlot := curSlot, bankruptMark := 0,
      postOracle := (if (q.mkt.lastOracleSlot == curSlot) = true then 1 else 0),
      lockedMm := (lockRebal q.leg.lockedMm newMm q.hdr.capital q.hdr.totalLockedMm).1 } }

/-- `syncLegMargins` refines `syncQ` exactly. -/
theorem syncLegMargins_exact {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) {s s' : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}
    (hD : Dex.read s d = D) (hM : Market.read s m = M) (hH : PortfolioHeader.read s p = H)
    (hL : Leg.read s (legPtrAt p slotIdx) = L) (hSp : StackRoom s 40)
    (h : syncLegMargins m p slotIdx curSlot s = .ok () s') :
    Ctx s s' d m p (legPtrAt p slotIdx) D M (syncQ ⟨D, M, H, L⟩ curSlot).hdr (syncQ ⟨D, M, H, L⟩ curSlot).leg := by
  obtain ⟨newMm, newIm, hMm, hIm, c, -⟩ := syncLegMargins_spec pf hi curSlot s s' hD hM hH hL hSp h
  obtain rfl := u64_eq_ofNat hMm
  obtain rfl := u64_eq_ofNat hIm
  exact c

/-- Exact post-state of the settlement tail: realize winner PnL, store `posPnl`, resync margins. -/
def tailQ (q : Quad) (pp curSlot : UInt64) : Quad :=
  syncQ { winnerQ q pp with leg := { q.leg with posPnl := winnerRet q.mkt pp } } curSlot

/-- The compiled tail `tailK` refines `tailQ` exactly and returns the carried shortfall. -/
theorem tailK_exact {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {curSlot pp r0 r : UInt64} {s0 s1 s' : SvmState} {q : Quad}
    (c : Ctx s0 s1 d m p (legPtrAt p slotIdx) q.dex q.mkt q.hdr q.leg) (hSp : StackRoom s1 (40 + 8))
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    r = r0 ∧ Ctx s0 s' d m p (legPtrAt p slotIdx) (tailQ q pp curSlot).dex (tailQ q pp curSlot).mkt
      (tailQ q pp curSlot).hdr (tailQ q pp curSlot).leg ∧
    poolNet (tailQ q pp curSlot).mkt = poolNet q.mkt := by
  obtain ⟨D, M, H, L⟩ := q
  have f := pf.leg hi
  unfold tailK at h
  bdn x s3 hk
  obtain ⟨hx, c2⟩ := realizeWinnerPnl_exact f pp x c.rd c.rm c.rh c.rl (hSp.mono (by omega)) hk
  have hn := realizeWinnerPnl_net f pp x c.rd c.rm c.rh c.rl (hSp.mono (by omega)) hk
  have hst := TypedCommitAndSplBridge.realizeWinnerPnl_stackStep d m p pp (hSp.mono (by omega)) hk
  have c := c.trans c2
  setL Leg.read_after_set_posPnl
  have hroom := MathSpecs.StackStep.room_after hSp (StackStep.of_sp hst (storeU64_sp hk))
  bdn v4 s4 hk4
  have c' := syncLegMargins_exact pf hi curSlot c.rd c.rm c.rh c.rl hroom hk4
  obtain ⟨hr, rfl⟩ := (pure_ok_iff ..).mp h
  subst hx
  exact ⟨hr, c.trans c', hn⟩

/-- Saturating K-gain credited to a winning leg at side index `kS`. -/
def gainOf (L : Leg) (kS : UInt64) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1) (L.rawBasis.toNat * (kS - L.entryK).toNat / (POS_SCALE * K_SCALE).toNat))

/-- Saturating ceiling K-loss charged to a losing leg at side index `kS`. -/
def lossOf (L : Leg) (kS : UInt64) : UInt64 :=
  UInt64.ofNat (min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - kS).toNat + (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat))

/-- Market after the bankrupt-buffer status flip (`ACTIVE` with an emptied buffer moves to `WINDDOWN`). -/
def flipMkt (sf : UInt64) (M : Market) : Market :=
  if sf > 0 ∧ (M.status == STATUS_ACTIVE && M.buffer == 0) = true then { M with status := STATUS_WINDDOWN } else M

/-- Pre-tail outcome of a winning leg credited `g`: `totalPosPnl` grows, `entryK` resynced.
    The credit is a parameter so frame facts never unfold the saturating arithmetic. -/
def preGain (q : Quad) (kS g : UInt64) : Quad × UInt64 × UInt64 :=
  ({ q with mkt := { q.mkt with totalPosPnl := q.mkt.totalPosPnl + g }, leg := { q.leg with entryK := kS } },
    q.leg.posPnl + g, 0)

/-- Pre-tail outcome of a leg charged `loss`: firewall waterfall, status flip, `entryK` resynced. -/
def preLoss (q : Quad) (kS loss : UInt64) : Quad × UInt64 × UInt64 :=
  ({ firewallQ q q.leg.posPnl loss with
      mkt := flipMkt (fwShortfall q q.leg.posPnl loss) (firewallQ q q.leg.posPnl loss).mkt,
      leg := { (firewallQ q q.leg.posPnl loss).leg with entryK := kS } },
    q.leg.posPnl - fwBurn q.leg.posPnl loss, fwShortfall q q.leg.posPnl loss)

/-- Pre-tail outcome of an open leg already at the side index: only `entryK` is rewritten. -/
def preFlat (q : Quad) (kS : UInt64) : Quad × UInt64 × UInt64 :=
  ({ q with leg := { q.leg with entryK := kS } }, q.leg.posPnl, 0)

/-- Saturating gain actually credited to a winning leg at side index `kS`. -/
def gainAt (q : Quad) (kS : UInt64) : UInt64 := satAddGain (gainOf q.leg kS) q.leg.posPnl q.mkt.totalPosPnl

/-- Exact records before the tail, the `posPnl` handed to the tail, and the returned shortfall. -/
def settlePre (q : Quad) : Quad × UInt64 × UInt64 :=
  if (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true then
    if Specs.kSideOf q.mkt q.leg.side > q.leg.entryK then
      preGain q (Specs.kSideOf q.mkt q.leg.side) (gainAt q (Specs.kSideOf q.mkt q.leg.side))
    else if q.leg.entryK > Specs.kSideOf q.mkt q.leg.side then
      preLoss q (Specs.kSideOf q.mkt q.leg.side) (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))
    else preFlat q (Specs.kSideOf q.mkt q.leg.side)
  else (q, q.leg.posPnl, 0)

/-- Case elimination for `settlePre`: one obligation per kernel branch, with its guard in hand. -/
theorem settlePre_cases (q : Quad) (P : Quad × UInt64 × UInt64 → Prop)
    (gain : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true →
      Specs.kSideOf q.mkt q.leg.side > q.leg.entryK →
      P (preGain q (Specs.kSideOf q.mkt q.leg.side) (gainAt q (Specs.kSideOf q.mkt q.leg.side))))
    (loss : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true →
      q.leg.entryK > Specs.kSideOf q.mkt q.leg.side →
      P (preLoss q (Specs.kSideOf q.mkt q.leg.side) (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))))
    (flat : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true →
      q.leg.entryK = Specs.kSideOf q.mkt q.leg.side → P (preFlat q (Specs.kSideOf q.mkt q.leg.side)))
    (idle : ¬ (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true → P (q, q.leg.posPnl, 0)) :
    P (settlePre q) := by
  unfold settlePre
  split
  · rename_i hc
    split
    · rename_i hg
      exact gain hc hg
    · rename_i hg
      split
      · rename_i hl
        exact loss hc hl
      · rename_i hl
        refine flat hc (UInt64.toNat_inj.mp ?_)
        have h1 : ¬ q.leg.entryK.toNat < (Specs.kSideOf q.mkt q.leg.side).toNat :=
          fun hx => hg (UInt64.lt_iff_toNat_lt.mpr hx)
        have h2 : ¬ (Specs.kSideOf q.mkt q.leg.side).toNat < q.leg.entryK.toNat :=
          fun hx => hl (UInt64.lt_iff_toNat_lt.mpr hx)
        omega
  · rename_i hc
    exact idle hc

/-- Exact post-state of `settleAndRefreshLeg`. -/
def settleQ (q : Quad) (curSlot : UInt64) : Quad := tailQ (settlePre q).1 (settlePre q).2.1 curSlot

/-- Exact shortfall returned by `settleAndRefreshLeg`. -/
def settleRet (q : Quad) : UInt64 := (settlePre q).2.2

/-- Net change of `R - P - F` across `settleAndRefreshLeg`: minus the credited gain, or plus the
    burn, collected capital, and buffer charge of the loss waterfall. -/
def settleNet (q : Quad) : Int :=
  if (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true then
    if Specs.kSideOf q.mkt q.leg.side > q.leg.entryK then -((gainAt q (Specs.kSideOf q.mkt q.leg.side)).toNat : Int)
    else if q.leg.entryK > Specs.kSideOf q.mkt q.leg.side then
      ((fwBurn q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))).toNat : Int) +
        (fwFree q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side)) +
          fwLock q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))).toNat +
        min (fwShortfall q q.leg.posPnl (lossOf q.leg (Specs.kSideOf q.mkt q.leg.side))).toNat q.mkt.buffer.toNat
    else 0
  else 0

/-- Rewriting only the status keeps `R - P - F`. -/
theorem poolNet_status (X : Market) (st : UInt8) : poolNet { X with status := st } = poolNet X := rfl

/-- Compose a reached pre-tail state with the compiled tail. -/
theorem settle_finish {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    {curSlot pp r0 r : UInt64} {s0 s1 s' : SvmState} {q : Quad} {D1 : Dex} {M1 : Market}
    {H1 : PortfolioHeader} {L1 : Leg} (c : Ctx s0 s1 d m p (legPtrAt p slotIdx) D1 M1 H1 L1)
    (hSp : StackRoom s1 (40 + 8)) (hpre : settlePre q = (⟨D1, M1, H1, L1⟩, pp, r0))
    (hnet : poolNet M1 - poolNet q.mkt = settleNet q)
    (h : tailK d m p slotIdx curSlot pp r0 s1 = .ok r s') :
    r = settleRet q ∧ Ctx s0 s' d m p (legPtrAt p slotIdx) (settleQ q curSlot).dex (settleQ q curSlot).mkt
      (settleQ q curSlot).hdr (settleQ q curSlot).leg ∧
    poolNet (settleQ q curSlot).mkt - poolNet q.mkt = settleNet q := by
  obtain ⟨hr, c', hn⟩ := tailK_exact pf hi (q := ⟨D1, M1, H1, L1⟩) c hSp h
  simp only [settleQ, settleRet, hpre]
  exact ⟨hr, c', by
    rw [hn]
    exact hnet⟩

/-- `settleAndRefreshLeg` refines `settleQ` / `settleRet` exactly, frames every other leg, and moves
    `R - P - F` by exactly `settleNet`. -/
theorem settleAndRefreshLeg_exact {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64} (hi : slotIdx.toNat < 8)
    (curSlot : UInt64) (ab : Bool) {s s' : SvmState} (rr : UInt64) {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hH : PortfolioHeader.read s p = H) (hL : Leg.read s (legPtrAt p slotIdx) = L)
    (hSp : StackRoom s (40 + 8 + 8)) (h : settleAndRefreshLeg d m p slotIdx curSlot ab s = .ok rr s') :
    rr = settleRet ⟨D, M, H, L⟩ ∧ (rr ≠ 0 → ab = true) ∧
    Ctx s s' d m p (legPtrAt p slotIdx) (settleQ ⟨D, M, H, L⟩ curSlot).dex (settleQ ⟨D, M, H, L⟩ curSlot).mkt
      (settleQ ⟨D, M, H, L⟩ curSlot).hdr (settleQ ⟨D, M, H, L⟩ curSlot).leg ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ slotIdx → Leg.read s' (legPtrAt p j) = Leg.read s (legPtrAt p j)) ∧
    poolNet (settleQ ⟨D, M, H, L⟩ curSlot).mkt - poolNet M = settleNet ⟨D, M, H, L⟩ := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) D M H L := ⟨hD, hM, hH, hL, MemStackOr.refl _ _⟩
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx ab
  obtain ⟨-, hab, hOther⟩ := settleAndRefreshLeg_spec pf hi curSlot ab s s' rr hD hM hH hL hSp hSF hRW h
  suffices hgoal : rr = settleRet ⟨D, M, H, L⟩ ∧
      Ctx s s' d m p (legPtrAt p slotIdx) (settleQ ⟨D, M, H, L⟩ curSlot).dex (settleQ ⟨D, M, H, L⟩ curSlot).mkt
        (settleQ ⟨D, M, H, L⟩ curSlot).hdr (settleQ ⟨D, M, H, L⟩ curSlot).leg ∧
      poolNet (settleQ ⟨D, M, H, L⟩ curSlot).mkt - poolNet M = settleNet ⟨D, M, H, L⟩ from
    ⟨hgoal.1, hab, hgoal.2.1, hOther, hgoal.2.2⟩
  have hdPos : 0 < (POS_SCALE * K_SCALE).toNat := by decide
  unfold settleAndRefreshLeg at h
  ctx_peel h
  by_cases hc : (L.side != SIDE_FLAT && decide (L.rawBasis > 0)) = true
  all_goals simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · ctx_peel h
    have hks : s.readU64 (m + if (L.side == SIDE_LONG) = true then Market.kLongOff else Market.kShortOff) =
        Specs.kSideOf M L.side := by
      unfold Specs.kSideOf
      by_cases hs : (L.side == SIDE_LONG) = true
      all_goals simp only [hs, Bool.false_eq_true, ↓reduceIte]
      · exact congrArg Market.kLong hM
      · exact congrArg Market.kShort hM
    rw [hks] at h
    by_cases hg : Specs.kSideOf M L.side > L.entryK
    all_goals simp only [hg, ↓reduceIte] at h
    · bdn rg sA hk1
      obtain ⟨hq, hstep⟩ := mulDiv64Sat_spec hdPos (hSp.mono (by omega)) hk1
      have hrg : rg = gainOf L (Specs.kSideOf M L.side) := u64_eq_ofNat hq
      subst hrg
      have c := c.stackOnly f hstep.2.1
      bdn pn sB hk2
      obtain ⟨rfl, hspB, hgn, cB⟩ := creditSatGain_spec f _ _ _ _ _ c.rd c.rm c.rh c.rl hk2
      have c := c.trans cB
      have hroom : StackRoom sB (40 + 8) := MathSpecs.StackStep.room_after hSp (StackStep.of_sp hstep.1 hspB)
      setL Leg.read_after_set_entryK
      refine settle_finish pf hi c (StackRoom.of_sp_eq hroom (storeU64_sp hk)) ?_ ?_ h
      · simp only [settlePre, preGain, gainAt, hc, hg, ↓reduceIte]
      · simp only [settleNet, gainAt, hc, hg, ↓reduceIte]
        generalize satAddGain (gainOf L (Specs.kSideOf M L.side)) L.posPnl M.totalPosPnl = g at hgn ⊢
        have hadd : (M.totalPosPnl + g).toNat = M.totalPosPnl.toNat + g.toNat := toNat_add_eq (by omega)
        unfold poolNet
        dsimp only
        omega
    · by_cases hl : L.entryK > Specs.kSideOf M L.side
      all_goals simp only [hl, ↓reduceIte] at h
      · bdn loss sA hk1
        obtain ⟨hq, hstep⟩ := mulDiv64CeilSat_spec hdPos (hSp.mono (by omega)) hk1
        have hloss : loss = lossOf L (Specs.kSideOf M L.side) := u64_eq_ofNat hq
        subst hloss
        have c := c.stackOnly f hstep.2.1
        bdn x sB hk2
        have hnF := settleFirewallLoss_net f L.posPnl _ ab x c.rd c.rm c.rh c.rl hk2
        obtain ⟨rfl, -, -, cB⟩ := settleFirewallLoss_exact f L.posPnl _ ab x c.rd c.rm c.rh c.rl hk2
        have c := c.trans cB
        have hroom : StackRoom sB (40 + 8) :=
          MathSpecs.StackStep.room_after hSp (StackStep.of_sp hstep.1 (hSF _ _ _ _ _ hk2))
        have hNet : poolNet (firewallQ ⟨D, M, H, L⟩ L.posPnl (lossOf L (Specs.kSideOf M L.side))).mkt - poolNet M =
            settleNet ⟨D, M, H, L⟩ := by
          simp only [settleNet, hc, hg, hl, ↓reduceIte]
          exact hnF
        dsimp only at h
        by_cases hs : fwShortfall ⟨D, M, H, L⟩ L.posPnl (lossOf L (Specs.kSideOf M L.side)) > 0
        all_goals simp only [hs, ↓reduceIte] at h
        · ctx_peel h
          split at h
          · rename_i hflip
            setM Market.read_after_set_status
            have hroom2 := StackRoom.of_sp_eq hroom (storeU8_sp hk)
            setL Leg.read_after_set_entryK
            refine settle_finish pf hi c (StackRoom.of_sp_eq hroom2 (storeU64_sp hk)) ?_ ?_ h
            · simp only [settlePre, preLoss, flipMkt, hc, hg, hl, hs, hflip, and_self, ↓reduceIte]
            · rw [poolNet_status]
              exact hNet
          · rename_i hflip
            setL Leg.read_after_set_entryK
            refine settle_finish pf hi c (StackRoom.of_sp_eq hroom (storeU64_sp hk)) ?_ hNet h
            simp only [settlePre, preLoss, flipMkt, hc, hg, hl, hs, hflip, Bool.false_eq_true, and_false, ↓reduceIte]
        · setL Leg.read_after_set_entryK
          refine settle_finish pf hi c (StackRoom.of_sp_eq hroom (storeU64_sp hk)) ?_ hNet h
          simp only [settlePre, preLoss, flipMkt, hc, hg, hl, hs, false_and, ↓reduceIte]
      · setL Leg.read_after_set_entryK
        refine settle_finish pf hi c
          (StackRoom.of_sp_eq (hSp.mono (by omega)) (storeU64_sp hk)) ?_ ?_ h
        · simp only [settlePre, preFlat, hc, hg, hl, ↓reduceIte]
        · simp only [settleNet, hc, hg, hl, ↓reduceIte, Int.sub_self]
  · refine settle_finish pf hi c (hSp.mono (by omega)) ?_ ?_ h
    · simp only [settlePre, hc, Bool.false_eq_true, ↓reduceIte]
    · simp only [settleNet, hc, Bool.false_eq_true, ↓reduceIte, Int.sub_self]

end Percolator.Verify.AbstractExactCoreSpecSettle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettle."
