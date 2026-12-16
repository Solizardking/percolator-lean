import Percolator.Verify.AbstractExactCoreSpecSettleWin
import LeanSVM.Verify.Hygiene
/-!
# Exact refinement of the tail phases of `settleAndRefreshLeg` (Issue #171, keystone)

The shared continuations of the kernel, each pinned to the pure model with its `Flow` balance and stack
step: `tailK` (realize, store `posPnl`, sync margins) to `tailR`, `finK` (advance `entryK`, then the tail),
the saturating gain credit, and the loss branch (`settleFirewallLoss`, the `WINDDOWN` flip, then `finK`)
to `lossR`.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleTail
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto
open LeanSVM.Verify.PeelFrameAuto hiding pubkeyIsZero StackRoom StackStep
open LeanSVM.Verify.SvmPeel LeanSVM.Math Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecLiqModel Percolator.Verify.AbstractExactCoreSpecSettleRelModel
open Percolator.Verify.AbstractExactCoreSpecSettleAlgebra Percolator.Verify.AbstractExactCoreSpecLiqLeg
open Percolator.Verify.AbstractExactCoreSpecSettleLoss Percolator.Verify.AbstractExactCoreSpecSettleWin
open Percolator.Verify.AbstractTradeWire1 (lossTail)

variable {d m p : Ptr} {i : UInt64} {s0 s t : SvmState} {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg}

/-- Post-state of a settlement continuation: exact records of `r'`, balanced against `r`. -/
structure Post (d m p i : Ptr) (s0 s t : SvmState) (r r' : Rec) (k : Nat) : Prop where
  ctx : Ctx s0 t d m p (legPtrAt p i) r'.dex r'.mkt r'.hdr r'.leg
  flow : Flow r r'
  stack : StackStep s t k

/-- The checked `totalPosPnl` debit of a realization: it only fires when `pp` fits. -/
def WinOk (M : Market) (pp : UInt64) : Prop := winGo M pp = true → pp.toNat ≤ M.totalPosPnl.toNat

/-- A stack step taken after a stack-pointer-preserving prefix. -/
theorem skip {s u t : SvmState} {k : Nat} (e : u.stackSp = s.stackSp) (st : StackStep u t k) :
    StackStep s t k := ⟨e ▸ st.1, e ▸ st.2⟩

/-- Rewriting `totalPosPnl` moves no bucket. -/
theorem flow_pnl (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) (x : UInt64) :
    Flow ⟨D, M, H, L⟩ ⟨D, { M with totalPosPnl := x }, H, L⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `tailK` refines `tailR` exactly. -/
theorem tail_exact (pf : PFrame d m p) (hi : i.toNat < 8) (cur pp r0 : UInt64) {rr : UInt64}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48)
    (h : tailK d m p i cur pp r0 s = .ok rr t) :
    rr = r0 ∧ Post d m p i s0 s t ⟨D, M, H, L⟩ (tailR cur ⟨D, M, H, L⟩ pp) 48 ∧
    WinOk M pp := by
  have f := pf.leg hi
  unfold tailK at h
  bdn v mid hw
  obtain ⟨rfl, c, fw, st1, hgo⟩ := winner_exact f pp c (room.mono (by decide)) hw
  setL Leg.read_after_set_posPnl
  have st2 := StackStep.of_sp st1 (storeU64_sp hk)
  bdn v2 last hs
  obtain ⟨c, lf, st3⟩ := syncLegMargins_exact pf hi cur c
    (MathSpecs.StackStep.room_after (room.mono (by decide : 40 + 8 ≤ 48)) st2) hs
  obtain ⟨hr, rfl⟩ := (pure_ok_iff _ _ _ _).mp h
  have g : Flow ⟨winD D M pp, winM M pp, winH H M pp, L⟩
      ⟨winD D M pp, winM M pp, winH H M pp, { L with posPnl := winRet M pp }⟩ :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hr, ⟨c, (fw.trans g).trans (syncFlow _ _ _ _ cur lf), (st2.trans st3).mono (by omega)⟩, hgo⟩

/-- `finK` advances `entryK` and then refines `tailR` exactly. -/
theorem fin_exact (pf : PFrame d m p) (hi : i.toNat < 8) (cur k pp r0 : UInt64) {rr : UInt64}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48)
    (h : finK d m p i cur k pp r0 s = .ok rr t) :
    rr = r0 ∧ Post d m p i s0 s t ⟨D, M, H, L⟩ (tailR cur ⟨D, M, H, { L with entryK := k }⟩ pp) 48 ∧
    WinOk M pp := by
  have f := pf.leg hi
  unfold finK at h
  setL Leg.read_after_set_entryK
  have hsp := storeU64_sp hk
  obtain ⟨hr, ⟨c, fl, st⟩, hgo⟩ := tail_exact pf hi cur pp r0 c (StackRoom.of_sp_eq room hsp) h
  have g : Flow ⟨D, M, H, L⟩ ⟨D, M, H, { L with entryK := k }⟩ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨hr, ⟨c, g.trans fl, skip hsp st⟩, hgo⟩

/-- The gain branch: saturating credit into `totalPosPnl`, then `finK`. -/
theorem gain_exact (pf : PFrame d m p) (hi : i.toNat < 8) (cur k gain : UInt64) {rr : UInt64}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48)
    (h : (creditSatGain m L.posPnl gain >>= fun pn => finK d m p i cur k pn 0) s = .ok rr t) :
    rr = 0 ∧ Post d m p i s0 s t ⟨D, M, H, L⟩
      (tailR cur ⟨D, { M with totalPosPnl := M.totalPosPnl + satAddGain gain L.posPnl M.totalPosPnl }, H,
        { L with entryK := k }⟩ (L.posPnl + satAddGain gain L.posPnl M.totalPosPnl)) 48 ∧
    (satAddGain gain L.posPnl M.totalPosPnl).toNat + M.totalPosPnl.toNat ≤ 2 ^ 64 - 1 ∧
    WinOk { M with totalPosPnl := M.totalPosPnl + satAddGain gain L.posPnl M.totalPosPnl }
      (L.posPnl + satAddGain gain L.posPnl M.totalPosPnl) := by
  have f := pf.leg hi
  bdn pn mid hg
  obtain ⟨rfl, hsp, hgn, cg⟩ := creditSatGain_spec f _ gain pn s mid c.rd c.rm c.rh c.rl hg
  obtain ⟨hr, ⟨c, fl, st⟩, hgo⟩ := fin_exact pf hi cur k _ 0 (c.trans cg) (StackRoom.of_sp_eq room hsp) h
  exact ⟨hr, ⟨c, (flow_pnl D M H L _).trans fl, skip hsp st⟩, hgn, hgo⟩

/-- The loss branch: firewall, `WINDDOWN` flip on an emptied buffer, then `finK`. Refines `lossR`. -/
theorem loss_exact (pf : PFrame d m p) (hi : i.toNat < 8) (cur k pp loss : UInt64) (ab : Bool) {rr : UInt64}
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (room : StackRoom s 48)
    (h : (settleFirewallLoss d m p (legPtrAt p i) pp loss ab >>= lossTail d m p i cur k) s = .ok rr t) :
    rr = fwSf H L pp loss ∧ Post d m p i s0 s t ⟨D, M, H, L⟩
      (tailR cur (lossR ⟨D, M, H, L⟩ pp loss k) (pp - minU loss pp)) 48 ∧
    (minU loss pp).toNat ≤ M.totalPosPnl.toNat ∧ (rr ≠ 0 → ab = true) ∧
    WinOk (lossR ⟨D, M, H, L⟩ pp loss k).mkt (pp - minU loss pp) := by
  have f := pf.leg hi
  bdn ret mid hl
  obtain ⟨rfl, c, fl, hpb, hsp, hab⟩ := firewall_exact f pp loss ab c hl
  have fwd {u : SvmState} {Mx : Market} (cu : Ctx s0 u d m p (legPtrAt p i) (fwR ⟨D, M, H, L⟩ pp loss).dex Mx
      (fwR ⟨D, M, H, L⟩ pp loss).hdr (fwR ⟨D, M, H, L⟩ pp loss).leg) (spu : u.stackSp = s.stackSp)
      (eM : flipM (fwR ⟨D, M, H, L⟩ pp loss).mkt (fwSf H L pp loss) = Mx)
      (g : Flow (fwR ⟨D, M, H, L⟩ pp loss) ⟨(fwR ⟨D, M, H, L⟩ pp loss).dex, Mx,
        (fwR ⟨D, M, H, L⟩ pp loss).hdr, (fwR ⟨D, M, H, L⟩ pp loss).leg⟩)
      (hu : finK d m p i cur k (pp - minU loss pp) (fwSf H L pp loss) u = .ok rr t) :
      rr = fwSf H L pp loss ∧ Post d m p i s0 s t ⟨D, M, H, L⟩
        (tailR cur (lossR ⟨D, M, H, L⟩ pp loss k) (pp - minU loss pp)) 48 ∧
      (minU loss pp).toNat ≤ M.totalPosPnl.toNat ∧ (rr ≠ 0 → ab = true) ∧
      WinOk (lossR ⟨D, M, H, L⟩ pp loss k).mkt (pp - minU loss pp) := by
    obtain ⟨hr, ⟨c2, fl2, st⟩, hgo⟩ := fin_exact pf hi cur k _ _ cu (StackRoom.of_sp_eq room spu) hu
    subst eM
    exact ⟨hr, ⟨c2, (fl.trans g).trans fl2, skip spu st⟩, hpb, fun hne => hab (hr ▸ hne), hgo⟩
  unfold lossTail at h
  by_cases hs : fwSf H L pp loss > 0
  all_goals simp only [hs, ↓reduceIte] at h
  · ctx_peel h
    by_cases hw : ((fwR ⟨D, M, H, L⟩ pp loss).mkt.status == STATUS_ACTIVE &&
        (fwR ⟨D, M, H, L⟩ pp loss).mkt.buffer == 0) = true
    all_goals simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    · setM Market.read_after_set_status
      exact fwd c ((storeU8_sp hk).trans hsp) (by simp only [flipM, hs, hw, and_self, ↓reduceIte])
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ h
    · exact fwd c hsp (by simp only [flipM, hs, hw, Bool.false_eq_true, and_false, ↓reduceIte]) (Flow.refl _) h
  · exact fwd c hsp (by simp only [flipM, hs, false_and, ↓reduceIte]) (Flow.refl _) h

end Percolator.Verify.AbstractExactCoreSpecSettleTail

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleTail."
