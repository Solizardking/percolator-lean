import Percolator.Verify.TypedMarketBookT1Helpers

/-!
# `refreshLeg`, `clearDeadLeg`, and `claimResolved` Preserve `MarketBookInv` (Issue #146)

Wires Ops 10, 13, 17 through `dmp_marketBookInv` and `TypedMarketBookT1Helpers` into
`trade1_preserves_marketBookInv`.
-/

namespace Percolator.Verify.TypedMarketBookT1Claim

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 AgaveAuto TxCommitFrame TypedMarketSumsTransport TypedMarketSumsT1
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookKernels1 TypedMarketBookKernels2 TypedMarketBookKernels3 TypedMarketBookT1Aux
open TypedMarketBookT1Helpers
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

local instance (base other err : Ptr) : SvmPeel.PureOp (Leg.require_market base other err) :=
  ⟨PureM.requireKeyEq _ _ _⟩

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState}

theorem dmp_bundle_eq (u1 u2 : DMPCtx c metas signers ix w.progId) : u1.b = u2.b := by
  have h1 := u1.hnd
  have h2 := u2.hnd
  cases hb1 : u1.b
  cases hb2 : u2.b
  congr
  funext i
  rw [hb1] at h1
  rw [hb2] at h2
  exact (h1 i).trans (h2 i).symm

set_option hygiene false in
local macro "mb1_prefix " H:ident : tactic => `(tactic| (
  change $H ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost at run
  unfold $H at run
  obtain ⟨⟨dex, mkt, pfl, slice, pid⟩, sP, hParse, h⟩ := (bind_ok_iff ..).mp run
  dsimp only at h
  obtain ⟨_, s1, hChk, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s2, hR1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, s3, hR2, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := dmp_prefix hCpi bounds hParse hChk hR1 hR2
  rw [dmp_bundle_eq u0 u]
  have pf := u.pf))

theorem dmp_key1_after_stack {hCpi : VerifyCpiHandler} (u : DMPCtx c metas signers ix w.progId)
    {s1 : SvmState} (hs : (serializeTxWithCpi c metas signers ix w.progId hCpi).mem = u.b.sPre.mem)
    (mem : MemStackOr (u.b.sPreCpi hCpi) s1 (fun _ => False)) :
    readPubkey s1 (AccountView.keyPtr (u.b.slotPtr 1)) = u.b.key 1 := by
  have hSub := FrameAuto.slot_subspan (b := u.b) (i := 1) (u.hnd 1) (off := ABI.accKeyOffset) (w := 32)
    (by simp [FrameAuto.slotSize, ABI.accKeyOffset, ABI.maxPermittedDataIncrease])
  have hV := FrameAuto.slot_spanValid hSub (u.hnd 1)
  have hK := (congrArg (memReadPubkey · _) hs).trans (u.b.lift_read_keyPtr (u.hnd 1))
  exact (readPubkey_eq_of_memEqRange (Nat.le_of_lt hV.2) fun x hx =>
    mem x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hV.1 hx.1), id⟩)).trans hK

theorem firstRes_hit {s : SvmState} {p mid idx : UInt64}
    (h : FirstRes (LegMatch s p mid) 0 idx) (hi : idx.toNat < 8) :
    (Leg.read s (legPtrAt p idx)).active ≠ 0 ∧ (Leg.read s (legPtrAt p idx)).marketId = mid := by
  rcases h with ⟨_, _, hm, _⟩ | ⟨rfl, _⟩
  · exact hm
  · exact absurd hi (by decide)

def Trade1BookStep (w : TypedWorld) (o : LiveOp) : Prop :=
  ∀ {c metas signers ix hCpi sPost}, AgaveTxBounds c metas signers ix →
    o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost →
    ∀ u0 : DMPCtx c metas signers ix w.progId,
      ∃ idx, DmpBookStep (u0.b.dataPtr 0) (u0.b.dataPtr 1) (u0.b.dataPtr 2)
        (u0.b.key 1) idx (u0.b.sPreCpi hCpi) sPost

theorem claimResolved_bookStep : Trade1BookStep w .claimResolved := by
  intro c metas signers ix hCpi sPost bounds run u0
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  mb1_prefix Core.TradeAndLiqOps.handleClaimResolved
  have hKey1 := dmp_key1_after_stack u hs (fun _ _ => rfl)
  change readPubkey (serializeTxWithCpi c metas signers ix w.progId hCpi)
    (AccountView.keyPtr (u.b.slotPtr 1)) = u.b.key 1 at hKey1
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 8) (by decide)
  change PFrame (AccountView.dataPtr (u.b.slotPtr 0)) (AccountView.dataPtr (u.b.slotPtr 1))
    (AccountView.dataPtr (u.b.slotPtr 2)) at pf
  change ∃ idx, DmpBookStep (AccountView.dataPtr (u.b.slotPtr 0))
    (AccountView.dataPtr (u.b.slotPtr 1)) (AccountView.dataPtr (u.b.slotPtr 2))
    (u.b.key 1) idx (serializeTxWithCpi c metas signers ix w.progId hCpi) sPost
  generalize serializeTxWithCpi c metas signers ix w.progId hCpi = s0 at h hKey1 room ⊢
  generalize AccountView.dataPtr (u.b.slotPtr 0) = d0 at pf h ⊢
  generalize AccountView.dataPtr (u.b.slotPtr 1) = m0 at pf h ⊢
  generalize AccountView.dataPtr (u.b.slotPtr 2) = p0 at pf h ⊢
  generalize AccountView.keyPtr (u.b.slotPtr 1) = kp1 at h hKey1
  generalize u.b.key 1 = mk1 at hKey1 ⊢
  svm_peel_step h
  have hSt0 : (Market.read s0 m0).status = STATUS_RESOLVED := by assumption
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hResF⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hHit := firstRes_hit hResF hi
  bdn _ sR hRm
  obtain ⟨hMktEq, hSR⟩ := (Leg.require_market_ok_iff ..).mp hRm
  subst sR
  have hMkt0 : (Leg.read s0 (legPtrAt p0 idx)).market = mk1 := hMktEq.trans hKey1
  svm_peel_step h
  have hSide0 : (Leg.read s0 (legPtrAt p0 idx)).side = SIDE_FLAT := hg.1
  have hRaw0 : (Leg.read s0 (legPtrAt p0 idx)).rawBasis = 0 := hg.2
  svm_peel_all h
  rcases dmp_ifRun h with ⟨hCond, h⟩ | ⟨hCond, h⟩
  · obtain ⟨pay, sP0, hp0, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨hPay0, hSP0⟩ := (pure_ok_iff ..).mp hp0
    subst pay
    subst sP0
    refine ⟨idx, claim_tail_bookStep pf hi 0 _ hSt0 hHit.1 hMkt0 hHit.2 hSide0 hRaw0 rfl ?_ h⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hCond
    change (Market.read s0 m0).resolvedDen = 0 ∨ (Leg.read s0 (legPtrAt p0 idx)).posPnl = 0 at hCond
    change (0 : UInt64).toNat = if (Market.read s0 m0).resolvedDen = 0 ∨
        (Leg.read s0 (legPtrAt p0 idx)).posPnl = 0 then 0 else _
    rw [ite_eq_left hCond]
    rfl
  · obtain ⟨pay, mid, hp, h⟩ := (bind_ok_iff ..).mp h
    have hStepM := mulDiv64_step room hp
    have hM := Market.read_eq_of_memStackOr pf.vm hStepM.2.2.2.1 (fun _ _ => id)
    have hL := Leg.read_eq_of_memStackOr (pf.leg hi).vl hStepM.2.2.2.1 (fun _ _ => id)
    have hNoC : ¬ ((Market.read s0 m0).resolvedDen = 0 ∨
        (Leg.read s0 (legPtrAt p0 idx)).posPnl = 0) := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hCond
      exact hCond
    refine ⟨idx, stack_bookStep pf hStepM.2.2.2.1 (claim_tail_bookStep pf hi pay _
      (hM ▸ hSt0) (hL ▸ hHit.1) (hL ▸ hMkt0) (hL ▸ hM ▸ hHit.2)
      (hL ▸ hSide0) (hL ▸ hRaw0) (congrArg Leg.posPnl hL.symm) ?_ h)⟩
    rw [hM]
    change pay.toNat = if (Market.read s0 m0).resolvedDen = 0 ∨
        (Leg.read s0 (legPtrAt p0 idx)).posPnl = 0 then 0 else _
    rw [ite_eq_right hNoC]
    exact hStepM.2.1

theorem refreshLeg_bookStep : Trade1BookStep w .refreshLeg := by
  intro c metas signers ix hCpi sPost bounds run u0
  have hs := serializeTxWithCpi_mem c metas signers ix w.progId hCpi
  mb1_prefix Core.TradeAndLiqOps.handleRefreshLeg
  svm_peel_step h
  have hSt0 : (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status = STATUS_ACTIVE ∨
      (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status = STATUS_WINDDOWN := by assumption
  obtain ⟨slot, sC, clock, h⟩ := (bind_ok_iff ..).mp h
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix w.progId hCpi
    (k := 96) (by decide)
  have step := o13_clock (room.mono (by decide)) clock
  have sr : StackRoom sC 56 := StackStep.room_after room step.2
  svm_peel_all h
  obtain ⟨idx, sF, find, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨same, hResF⟩ := findLegLoop_spec (h := find)
  subst sF
  svm_peel_step h
  have hi : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hg
  have hHit := firstRes_hit hResF hi
  bdn _ sR hRm
  obtain ⟨hMktEq, hSR⟩ := (Leg.require_market_ok_iff ..).mp hRm
  subst sR
  have hMkt0 : (Leg.read sC (legPtrAt (u.b.dataPtr 2) idx)).market = u.b.key 1 :=
    hMktEq.trans (dmp_key1_after_stack u hs step.1)
  have hNotRes : (Market.read sC (u.b.dataPtr 1)).status ≠ STATUS_RESOLVED := by
    have hM := Market.read_eq_of_memStackOr pf.vm step.1 (fun _ _ => id)
    rw [hM]
    change (Market.read (u.b.sPreCpi hCpi) (u.b.dataPtr 1)).status ≠ STATUS_RESOLVED
    rcases hSt0 with hA | hW
    · rw [hA]
      decide
    · rw [hW]
      decide
  refine ⟨idx, stack_bookStep pf step.1 ?_⟩
  rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
  all_goals
    svm_peel_step h
    rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
    · svm_peel_step h
      rcases dmp_ifRun h with ⟨_, h⟩ | ⟨_, h⟩
      all_goals
        svm_peel_step h
        obtain ⟨_, _, hm, h⟩ := (bind_ok_iff ..).mp h
        obtain ⟨_, stepM⟩ := mulDiv64CeilSat_spec (by decide) (sr.mono (by decide)) hm
        svm_peel_all h
        have f := pf.leg hi
        have c := (Ctx.init : Ctx sC sC (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)
          (legPtrAt (u.b.dataPtr 2) idx) _ _ _ _).stackOnly f stepM.2.1
        obtain ⟨r1, w1⟩ := Leg.read_after_set_bankruptMark _ _ _ _ f.vl ((storeU8_ok_iff ..).mpr rfl)
        have c := c.wL f (by decide) (by decide) (c.rl ▸ r1) w1
        obtain ⟨r2, w2⟩ := Leg.read_after_set_lastRefreshSlot _ _ _ _ f.vl h
        have c := c.wL f (by decide) (by decide) (c.rl ▸ r2) w2
        refine ⟨ResidualDelta.of_reads c.rd c.rm, congrArg Dex.nextMarketId c.rd,
          congrArg Market.marketId c.rm, fun hR => c.rm ▸ hR, hi,
          fun j hj hne => Ctx.other_leg pf hi hj hne.symm c,
          fun hwf hact => by
            rw [c.rl] at hact ⊢
            exact hwf hact,
          Or.inr ⟨hHit.1, hMkt0, hHit.2, Or.inr ⟨?_, ?_⟩⟩, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · rw [c.rl]
          exact hMkt0
        · rw [c.rl]
          exact hHit.2
        · rw [c.rm, c.rl]
          simp [slotLong]
        · rw [c.rm, c.rl]
          simp [slotShort]
        · rw [c.rm, c.rl]
          simp [slotActive]
        · rw [c.rm, c.rl]
          simp [slotPosPnl]
    · svm_peel_step h
      obtain ⟨rr, mid, settle, free⟩ := (bind_ok_iff ..).mp h
      exact settle_then_free_bookStep pf hi sr hNotRes hHit.1 hMkt0 hHit.2 settle free


end Percolator.Verify.TypedMarketBookT1Claim

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT1Claim."
