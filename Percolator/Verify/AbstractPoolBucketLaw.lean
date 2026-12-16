import Percolator.Verify.AbstractMarketSumsLaw
import Percolator.Verify.TypedGenesisNonFlatBacking
import LeanSVM.Verify.Hygiene

/-!
# `PoolBucketSum` as a lawful sum measure (Issues #136, #171)

`pb kind` is the per-bucket measure (`kind = 0`: market `insurance` against `Dex.totalInsurance`,
`kind ≠ 0`: market `buffer` against `Dex.totalBuffer`). `PoolBucketSum kind` is definitionally
`Sums (pb kind)`, and `pbLaw` shows the measure satisfies every obligation of the relational
keystone `AbstractCoreRelWire*`, so the per-bucket conservation inherits the wiring of all 21 live
ops. The settlement field comes from the per-bucket `Flow` balance of the exact settle spec.
-/

namespace Percolator.Verify.AbstractPoolBucketBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open AbstractMarketSumsTransport Classical TypedGenesisNonFlatBacking Core.Kernels Core.Kernels.Specs
open AbstractCoreRelWireBase AbstractCoreRelWireLaw LeanSVM.Verify.MathSpecs

/-- Per-bucket market field (`kind = 0` insurance, `kind ≠ 0` buffer). -/
def mktPool (kind : UInt8) (m : Market) : Nat :=
  if kind == 0 then m.insurance.toNat else m.buffer.toNat

theorem poolCredit_eq_mktPool (kind : UInt8) (a : ChainAcct) : poolCredit kind a = mktPool kind (mktOf a) := rfl

/-- The per-bucket measure: `PoolBucketSum kind` is definitionally `Sums (pb kind)`. -/
def pb (kind : UInt8) : Meas := ⟨mktPool kind, dexPoolTotal kind⟩

/-- Per-bucket DEX-vs-market conservation delta between states `s` and `t`: `Delta (pb kind)`. -/
def BucketDelta (kind : UInt8) (s t : SvmState) (d m : Ptr) : Prop :=
  dexPoolTotal kind (Dex.read t d) + mktPool kind (Market.read s m) =
    dexPoolTotal kind (Dex.read s d) + mktPool kind (Market.read t m)

theorem poolBucketSum_iff {kind : UInt8} {p d : Pubkey} {db : AccountDb} :
    PoolBucketSum kind p db d ↔ Sums (pb kind) p db d := Iff.rfl

theorem pbCredit_lookup {kind : UInt8} {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (ha : db.accts k = some a) : poolCreditAt kind p d db k =
      if IsMktAcct p a ∧ (mktOf a).dex = d then poolCredit kind a else 0 := by
  unfold poolCreditAt accountCreditAt
  rw [ha]
  by_cases hl : IsMktAcct p a ∧ (mktOf a).dex = d
  · simp [hl]
  · simp [hl]

theorem mktPool_zero_of_mc_zero (kind : UInt8) {m : Market} (h : mc m = 0) : mktPool kind m = 0 := by
  unfold mc at h
  unfold mktPool
  split
  all_goals omega

theorem sweep_bucketDelta {kind : UInt8} {d m p : Ptr} (pf : PFrame d m p) {s t : SvmState}
    (h : sweepResolvedDust d m s = .ok () t) : Delta (pb kind) s t d m := by
  let f := pf.leg (i := 0) (by decide)
  have c : Ctx s s d m p (legPtrAt p 0) (Dex.read s d) (Market.read s m)
      (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)) := ⟨rfl, rfl, rfl, rfl, MemStackOr.refl _ _⟩
  unfold sweepResolvedDust at h
  ctx_peel h
  split at h
  · ctx_peel h
    generalize tailEq : (Market.get_status m >>= _) = tail at h
    have finish {st : SvmState} {DX : Dex} {MX : Market}
        (c : Ctx s st d m p (legPtrAt p 0) DX MX (PortfolioHeader.read s p) (Leg.read s (legPtrAt p 0)))
        (eq : dexPoolTotal kind DX + mktPool kind (Market.read s m) =
          dexPoolTotal kind (Dex.read s d) + mktPool kind MX)
        (h : tail st = .ok () t) : Delta (pb kind) s t d m := by
      rw [← tailEq] at h
      repeat' (first | ctx_peel_step h | split at h)
      all_goals
        fin
        simp only [Delta, pb, c.rd, c.rm]
        simp only [dexPoolTotal, mktPool] at eq ⊢
        dsimp only at *
        cases h0 : (kind == 0)
        all_goals
          simp only [h0, Bool.false_eq_true, ↓reduceIte] at eq
          simp only [Bool.false_eq_true, ↓reduceIte]
          try simp (discharger := omega) only [MathAuto.toNat_add_eq, MathAuto.toNat_sub_eq, UInt64.toNat_zero]
          try omega
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      apply finish c _ h
      simp only [dexPoolTotal, mktPool]
      try
        cases h0 : (kind == 0)
        all_goals
          simp only [Bool.false_eq_true, ↓reduceIte]
          try simp (discharger := omega) only [MathAuto.toNat_add_eq]
          try omega
  · fin
    exact .of_reads c.rd c.rm

theorem claim_tail_bucketDelta {kind : UInt8} {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (pay pp : UInt64)
    (h : (do
      if pay > 0 then
        let _ ← Market.sub_realizedPool m pay
        let _ ← Dex.sub_totalResidual d pay
        let _ ← PortfolioHeader.add_capital p pay
        let _ ← Dex.add_totalCapital d pay
      if pp > 0 then
        let _ ← Market.sub_totalPosPnl m pp
      Leg.set_posPnl (legPtrAt p i) 0
      freeLegIfEmpty p i
      sweepResolvedDust d m : SolanaM Unit) s = .ok () t) : Delta (pb kind) s t d m := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  repeat' (first | ctx_peel_step h | unlet_run h | split at h)
  all_goals
    bdn result mid hf
    obtain ⟨_, _, _, _, _, hd, hm⟩ := freeLegIfEmpty_spec pf i hi _ _ hf
    have next := sweep_bucketDelta (kind := kind) pf h
    unfold Delta at next ⊢
    rw [hd, hm, c.rd, c.rm] at next
    simpa only [pb, dexPoolTotal, mktPool] using next

/-- `settleAndRefreshLeg`: the insurance and buffer `Flow` balances of the exact spec. -/
theorem settle_bucketDelta {kind : UInt8} {d m p i cur rr : UInt64} {ab : Bool} {s t : SvmState}
    (pf : PFrame d m p) (hi : i.toNat < 8) (room : StackRoom s 56)
    (h : settleAndRefreshLeg d m p i cur ab s = .ok rr t) : Delta (pb kind) s t d m := by
  obtain ⟨-, po, -, -⟩ := AbstractExactCoreSpecSettleRel.settleAndRefreshLeg_exact pf hi cur ab Ctx.init room h
  have hi := po.flow.ins
  have hb := po.flow.buf
  simp only [Delta, pb, dexPoolTotal, mktPool, po.ctx.rd, po.ctx.rm]
  split
  · exact hi
  · exact hb

local macro "pb_alg " k:ident : tactic => `(tactic| (
  intro D M a
  intros
  have vbLt := D.vaultBalance.toNat_lt
  cases h0 : ($k == 0)
  all_goals
    simp only [DexBucketsConserved, pb, dexPoolTotal, mktPool, h0, Bool.false_eq_true, ↓reduceIte,
      UInt64.toNat_add, UInt64.toNat_sub] at *
    try omega))

/-- The per-bucket measure satisfies every obligation of the relational keystone. -/
theorem pbLaw (kind : UInt8) : SumLaw (pb kind) where
  create := fun bounds run =>
    have ⟨b, z⟩ := create_zero bounds run
    ⟨b, mktPool_zero_of_mc_zero kind z⟩
  closed := fun g => mktPool_zero_of_mc_zero kind (mc_closeZero g)
  oracle := fun r => by
    have e := congrArg (mktPool kind) r.2.2.2.2.2.2.2.2.2.2
    exact e
  status := fun _ _ => rfl
  resolve := fun _ => rfl
  book := fun _ _ _ _ _ _ _ _ => rfl
  capital := fun _ _ _ => rfl
  ids := fun _ _ _ => rfl
  premium := fun _ _ => rfl
  tradeFee := by pb_alg kind
  depIns := by pb_alg kind
  wdIns := by pb_alg kind
  depBuf := by pb_alg kind
  wdBuf := by pb_alg kind
  reward := by pb_alg kind
  sweep := fun pf h => sweep_bucketDelta pf h
  settle := fun pf hi room h => settle_bucketDelta pf hi room h
  claim := fun pf hi pay pp h => claim_tail_bucketDelta pf hi pay pp h

end Percolator.Verify.AbstractPoolBucketBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractPoolBucketBase."
