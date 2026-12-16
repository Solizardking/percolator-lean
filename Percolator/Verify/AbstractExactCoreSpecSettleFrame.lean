import Percolator.Verify.AbstractExactCoreSpecSettle
import LeanSVM.Verify.Hygiene
/-!
# Frame facts of the exact `settleAndRefreshLeg` model (Issue #171, keystone)

Reusable projections of `settleQ`: frozen market position fields, frozen leg identity fields,
the `ACTIVE → WINDDOWN`-only status move, frozen payout ratio, and the `entryK` resync. Every
invariant tower consumes these instead of re-running the compiled kernel. Numeric payloads stay
parameters of the branch models, so no proof here unfolds saturating arithmetic.
-/
namespace Percolator.Verify.AbstractExactCoreSpecSettleFrame
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractExactCoreSpecSettleModel Percolator.Verify.AbstractExactCoreSpecSettle

/-- Position-structural market fields unchanged by settlement kernels. -/
def MktPosFieldsEq (a b : Market) : Prop :=
  b.magic = a.magic ∧ b.dex = a.dex ∧ b.marketId = a.marketId ∧
  b.kLong = a.kLong ∧ b.kShort = a.kShort ∧
  b.oiLong = a.oiLong ∧ b.oiShort = a.oiShort ∧
  b.rawBasisLong = a.rawBasisLong ∧ b.rawBasisShort = a.rawBasisShort

theorem MktPosFieldsEq.refl (a : Market) : MktPosFieldsEq a a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem MktPosFieldsEq.trans {a b c : Market}
    (h1 : MktPosFieldsEq a b) (h2 : MktPosFieldsEq b c) : MktPosFieldsEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.1.trans h1.2.2.2.2.1,
   h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1, h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1,
   h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩
/-- Leg identity/position fields unchanged by settlement kernels. -/
def LegPosFieldsEq (a b : Leg) : Prop :=
  b.active = a.active ∧ b.market = a.market ∧ b.marketId = a.marketId ∧
  b.side = a.side ∧ b.rawBasis = a.rawBasis
theorem LegPosFieldsEq.refl (a : Leg) : LegPosFieldsEq a a := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem LegPosFieldsEq.trans {a b c : Leg}
    (h1 : LegPosFieldsEq a b) (h2 : LegPosFieldsEq b c) : LegPosFieldsEq a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
   h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- Market facts every settlement stage preserves: position fields, payout ratio, and the status
    up to the one-way `ACTIVE → WINDDOWN` flip. -/
def MktStage (a b : Market) : Prop :=
  MktPosFieldsEq a b ∧ (b.status = a.status ∨ (b.status = STATUS_WINDDOWN ∧ a.status = STATUS_ACTIVE)) ∧
  b.resolvedNum = a.resolvedNum ∧ b.resolvedDen = a.resolvedDen

theorem MktStage.refl (a : Market) : MktStage a a := ⟨MktPosFieldsEq.refl a, Or.inl rfl, rfl, rfl⟩

/-- A stage that keeps the status composes with any earlier stage. -/
theorem MktStage.trans_same {a b c : Market} (h1 : MktStage a b) (h2 : MktPosFieldsEq b c)
    (hs : c.status = b.status) (hn : c.resolvedNum = b.resolvedNum) (hd : c.resolvedDen = b.resolvedDen) :
    MktStage a c :=
  ⟨h1.1.trans h2, h1.2.1.elim (fun e => Or.inl (hs.trans e)) (fun e => Or.inr ⟨hs.trans e.1, e.2⟩),
   hn.trans h1.2.2.1, hd.trans h1.2.2.2⟩

/-- The firewall keeps every market position field, the status, and the payout ratio. -/
theorem firewallQ_mkt (q : Quad) (pp loss : UInt64) :
    MktPosFieldsEq q.mkt (firewallQ q pp loss).mkt ∧ (firewallQ q pp loss).mkt.status = q.mkt.status ∧
    (firewallQ q pp loss).mkt.resolvedNum = q.mkt.resolvedNum ∧
    (firewallQ q pp loss).mkt.resolvedDen = q.mkt.resolvedDen :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- Winner realization keeps every market position field, the status, and the payout ratio. -/
theorem winnerQ_mkt (q : Quad) (pp : UInt64) :
    MktPosFieldsEq q.mkt (winnerQ q pp).mkt ∧ (winnerQ q pp).mkt.status = q.mkt.status ∧
    (winnerQ q pp).mkt.resolvedNum = q.mkt.resolvedNum ∧ (winnerQ q pp).mkt.resolvedDen = q.mkt.resolvedDen := by
  unfold winnerQ
  split
  · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · split
    · exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    · exact ⟨MktPosFieldsEq.refl _, rfl, rfl, rfl⟩

/-- The status flip is a market stage that also keeps both pools. -/
theorem flipMkt_mkt (sf : UInt64) (M : Market) :
    MktStage M (flipMkt sf M) ∧
    (flipMkt sf M).realizedPool = M.realizedPool ∧ (flipMkt sf M).insFronted = M.insFronted := by
  unfold flipMkt
  split
  · rename_i hflip
    have hst : M.status = STATUS_ACTIVE := by
      have h2 := hflip.2
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      exact h2.1
    exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inr ⟨rfl, hst⟩, rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨MktStage.refl _, rfl, rfl⟩

/-- Frame facts of the gain branch, for any credited amount. -/
theorem preGain_frame (q : Quad) (kS g : UInt64) :
    MktStage q.mkt (preGain q kS g).1.mkt ∧ LegPosFieldsEq q.leg (preGain q kS g).1.leg ∧
    (preGain q kS g).1.leg.entryK = kS ∧ (preGain q kS g).2.2 = 0 ∧
    (preGain q kS g).1.mkt.realizedPool = q.mkt.realizedPool ∧
    (preGain q kS g).1.mkt.insFronted = q.mkt.insFronted :=
  ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, Or.inl rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩,
    rfl, rfl, rfl, rfl⟩

/-- Frame facts of the resync-only branch. -/
theorem preFlat_frame (q : Quad) (kS : UInt64) :
    (preFlat q kS).1.mkt = q.mkt ∧ LegPosFieldsEq q.leg (preFlat q kS).1.leg ∧
    (preFlat q kS).1.leg.entryK = kS ∧ (preFlat q kS).2.2 = 0 :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- Frame facts of the loss branch, for any charged loss. -/
theorem preLoss_frame (q : Quad) (kS loss : UInt64) :
    (preLoss q kS loss).1.mkt = flipMkt (fwShortfall q q.leg.posPnl loss) (firewallQ q q.leg.posPnl loss).mkt ∧
    LegPosFieldsEq q.leg (preLoss q kS loss).1.leg ∧ (preLoss q kS loss).1.leg.entryK = kS ∧
    (preLoss q kS loss).2.2 = fwShortfall q q.leg.posPnl loss :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-- The loss branch is a market stage. -/
theorem preLoss_mkt (q : Quad) (kS loss : UInt64) : MktStage q.mkt (preLoss q kS loss).1.mkt := by
  rw [(preLoss_frame q kS loss).1]
  have fl := (flipMkt_mkt (fwShortfall q q.leg.posPnl loss) (firewallQ q q.leg.posPnl loss).mkt).1
  have fw := firewallQ_mkt q q.leg.posPnl loss
  exact ⟨fw.1.trans fl.1,
    fl.2.1.elim (fun e => Or.inl (e.trans fw.2.1)) (fun e => Or.inr ⟨e.1, fw.2.1.symm.trans e.2⟩),
    fl.2.2.1.trans fw.2.2.1, fl.2.2.2.trans fw.2.2.2⟩

/-- The pre-tail market is a stage of the input market. -/
theorem settlePre_mkt (q : Quad) : MktStage q.mkt (settlePre q).1.mkt :=
  settlePre_cases q (fun r => MktStage q.mkt r.1.mkt)
    (fun _ _ => (preGain_frame q _ _).1) (fun _ _ => preLoss_mkt q _ _)
    (fun _ _ => by
      rw [(preFlat_frame q (Specs.kSideOf q.mkt q.leg.side)).1]
      exact MktStage.refl _)
    (fun _ => MktStage.refl _)

/-- The pre-tail leg keeps identity, side, and basis, and an open leg is resynced to `kSide`. -/
theorem settlePre_leg (q : Quad) :
    LegPosFieldsEq q.leg (settlePre q).1.leg ∧
    ((q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true →
      (settlePre q).1.leg.entryK = Specs.kSideOf q.mkt q.leg.side) :=
  settlePre_cases q (fun r => LegPosFieldsEq q.leg r.1.leg ∧
      ((q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true →
        r.1.leg.entryK = Specs.kSideOf q.mkt q.leg.side))
    (fun _ _ => ⟨(preGain_frame q _ _).2.1, fun _ => (preGain_frame q _ _).2.2.1⟩)
    (fun _ _ => ⟨(preLoss_frame q _ _).2.1, fun _ => (preLoss_frame q _ _).2.2.1⟩)
    (fun _ _ => ⟨(preFlat_frame q _).2.1, fun _ => (preFlat_frame q _).2.2.1⟩)
    (fun hc => ⟨LegPosFieldsEq.refl _, fun h => absurd h hc⟩)

/-- The settlement tail is `winnerQ` on the market. -/
theorem tailQ_mkt (q : Quad) (pp cs : UInt64) : (tailQ q pp cs).mkt = (winnerQ q pp).mkt := rfl

/-- The settlement tail keeps leg identity, side, basis, and `entryK`. -/
theorem tailQ_legPos (q : Quad) (pp cs : UInt64) :
    LegPosFieldsEq q.leg (tailQ q pp cs).leg ∧ (tailQ q pp cs).leg.entryK = q.leg.entryK :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- Settlement is a market stage: frozen position fields and payout ratio, one-way status. -/
theorem settleQ_mkt (q : Quad) (cs : UInt64) : MktStage q.mkt (settleQ q cs).mkt :=
  have w := winnerQ_mkt (settlePre q).1 (settlePre q).2.1
  (settlePre_mkt q).trans_same w.1 w.2.1 w.2.2.1 w.2.2.2

/-- Settlement keeps leg identity, side, and basis. -/
theorem settleQ_legPos (q : Quad) (cs : UInt64) : LegPosFieldsEq q.leg (settleQ q cs).leg :=
  (settlePre_leg q).1.trans (tailQ_legPos _ _ _).1

/-- Settlement can only move the status from `ACTIVE` to `WINDDOWN`. -/
theorem settleQ_status (q : Quad) (cs : UInt64) :
    ((settleQ q cs).mkt.status = STATUS_ACTIVE → q.mkt.status = STATUS_ACTIVE) ∧
    ((settleQ q cs).mkt.status = STATUS_RESOLVED → q.mkt.status = STATUS_RESOLVED) := by
  rcases (settleQ_mkt q cs).2.1 with h | ⟨h, _⟩
  · rw [h]
    exact ⟨id, id⟩
  · rw [h]
    exact ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩

/-- The `UInt64` side index agrees with the `Nat` one used by the chain invariants. -/
theorem kSideOf_toNat (M : Market) (sd : UInt8) :
    (Specs.kSideOf M sd).toNat = Percolator.Verify.TypedChainComposition.kSideOf M sd := by
  unfold Specs.kSideOf Percolator.Verify.TypedChainComposition.kSideOf
  split
  · rfl
  · rfl

/-- An open settled leg is resynced to the market's side index. -/
theorem settleQ_entryK (q : Quad) (cs : UInt64) (hSide : (settleQ q cs).leg.side ≠ SIDE_FLAT)
    (hRaw : 0 < (settleQ q cs).leg.rawBasis.toNat) :
    (settleQ q cs).leg.entryK.toNat =
      Percolator.Verify.TypedChainComposition.kSideOf (settleQ q cs).mkt (settleQ q cs).leg.side := by
  have lp := settleQ_legPos q cs
  have mp := (settleQ_mkt q cs).1
  rw [lp.2.2.2.1] at hSide
  rw [lp.2.2.2.2] at hRaw
  have hact : (q.leg.side != SIDE_FLAT && decide (q.leg.rawBasis > 0)) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    exact ⟨hSide, u64_pos_iff.mpr hRaw⟩
  have hE : (settleQ q cs).leg.entryK = Specs.kSideOf q.mkt q.leg.side :=
    (tailQ_legPos _ _ _).2.trans ((settlePre_leg q).2 hact)
  rw [hE, lp.2.2.2.1, kSideOf_toNat]
  unfold Percolator.Verify.TypedChainComposition.kSideOf
  rw [mp.2.2.2.1, mp.2.2.2.2.1]

end Percolator.Verify.AbstractExactCoreSpecSettleFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCoreSpecSettleFrame."
