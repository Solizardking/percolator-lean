/-
  Percolator.Verify.PromiseCoreWaveHandlersTradeB
  Opcodes 10 (`RefreshLeg`) and 17 (`ClaimResolved`) of the `trade` field of the #200 G1 premise `WaveHandlers`:
  2 of the 6 `HandlerPres` obligations of `TradeOpsPres`.
  PROVED here:
  * `settle_dm`: `settleAndRefreshLeg` on an active leg is a `DM` step that moves the leg's lock with the header's.
  * `refreshLeg_pres : HandlerPres w .refreshLeg` for every `TypedWorld`, on both paths of the handler: the
    bankruptcy probe (`optFlag = 2`, two leg stamps) and the settle path (`settleAndRefreshLeg` followed by
    `freeLegIfEmpty`).
  * `sweep_keeps`: `sweepResolvedDust` satisfies the carried relation `Keep` on every branch.
  * `claimResolved_pres : HandlerPres w .claimResolved` for every `TypedWorld`.
  ASSUMED: nothing beyond the premises of `HandlerPres` itself.
  NOT PROVED: `HandlerPres` for opcodes 11 (`Trade`), 12 (`Liquidate`) and 23 (`TradeWithMatcher`). Opcode 13
  (`ClearDeadLeg`) is in `PromiseCoreWaveHandlersTradeC`. `TradeOpsPres w` needs all six, so it is NOT concluded
  here and G1 stays open.
-/
import Percolator.Verify.PromiseCoreWaveHandlersTradeA

namespace Percolator.Verify.PromiseCoreWaveHandlersTradeB

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlersTradeA
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.AbstractTradeAndLiqSpecs

/-- **`settleAndRefreshLeg` on an active leg** is a `DM` step that keeps header identity and leg activity and moves
    the leg's lock together with the header's aggregate lock. -/
theorem settle_dm {d m p i slot sf : UInt64} {ab : Bool} (pf : PFrame d m p) (hi : i.toNat < 8) {s0 s s' : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p (legPtrAt p i) D M H L)
    (act : L.active ≠ 0) (hSp : StackRoom s (40 + 8 + 8)) (h : settleAndRefreshLeg d m p i slot ab s = .ok sf s') :
    ∃ D' M' H' L', Ctx s0 s' d m p (legPtrAt p i) D' M' H' L' ∧ DM D D' M M' ∧ (H'.magic, H'.dex) = (H.magic, H.dex) ∧
      L'.active = L.active ∧ (legLock L ≤ H.totalLockedMm.toNat →
        H'.totalLockedMm.toNat + legLock L = H.totalLockedMm.toNat + legLock L') := by
  obtain ⟨⟨D', M', H', L', -, -, -, -, -, c1, -, hb, hV, -, -, lock, rel⟩, -⟩ :=
    settleAndRefreshLeg_core pf hi slot ab _ _ sf c.rd c.rm c.rh c.rl hSp
      (fun _ _ _ _ _ h => UInt64.toNat_inj.mp (Nat.le_antisymm (settleFirewallLoss_foot h).2.2
        (settleFirewallLoss_foot h).2.1))
      (fun _ _ _ _ r h => (realizeWinnerPnl_foot r.1 h).2) h
  obtain ⟨i1, i2, i3⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using lock.identity
  have i3 : L'.active = L.active := i3.trans (congrArg Leg.active c.rl)
  refine ⟨D', M', H', L', c.trans c1, .ofRel rel hb hV, Prod.ext i1 i2, i3, ?_⟩
  simpa only [legLock, i3, act, ↓reduceIte] using (c.rl ▸ lock.balance : L.lockedMm.toNat ≤ _ → _)
/-- **Opcode 10.** The compiled `handleRefreshLeg` preserves the invariant, the frozen fields and the vault
    ledger inequalities, on the bankruptcy-probe path and on the settle path. -/
theorem refreshLeg_pres (w : TypedWorld) : HandlerPres w .refreshLeg := by
  intro c metas signers ix hCpi sPost hB hInv _ _ _ run _
  change handleRefreshLeg _ _ = _ at run
  unfold handleRefreshLeg at run
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at run
  obtain ⟨b, E, run⟩ := dmpEntry hB hInv run
  have pf := E.frame
  svm_symexec run
  peel run with slot clockPost hClock
  have ⟨cf, cs⟩ := getClockSlot_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock := E.still.trans_same (cf.to_memStackOr (Nat.le_refl _))
  svm_symexec run using [findLegLoop_spec]
  subst clockPost₁
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have c0 := (Ctx.init (s := b.sPre) (d := b.dataPtr 0) (m := b.dataPtr 1) (p := b.dataPtr 2)
    (lp := legPtrAt (b.dataPtr 2) slotIdx)).stackOnly (pf.leg hi) clock
  have room : 56 ≤ clockPost.stackSp.toNat := Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1
  have settleCase (h : (settleAndRefreshLeg (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) slotIdx slot false >>=
      fun _ => freeLegIfEmpty (b.dataPtr 2) slotIdx) clockPost = .ok () sPost) :
      StepFacts w (.live .refreshLeg) c (commitTx c metas signers sPost) := by
    obtain ⟨sf, settled, hSettle, hFree⟩ := (bind_ok_iff ..).mp h
    obtain ⟨D1, M1, H1, L1, c1, dm, hp, -, lock⟩ := settle_dm pf hi c0 (c0.rl ▸ (FirstRes.active hfindLegLoop_1 hreq_1 :
      (Leg.read clockPost (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)) ⟨room, cs.2⟩ hSettle
    exact E.finish hi c1 dm hp lock hFree Ctx.init .refl
  have probeCase {pre : SvmState} (still : MemStackOr clockPost pre fun _ => False)
      (h : (Leg.set_bankruptMark (legPtrAt (b.dataPtr 2) slotIdx) 1 >>= fun _ =>
        Leg.set_lastRefreshSlot (legPtrAt (b.dataPtr 2) slotIdx) slot) pre = .ok () sPost) :
      StepFacts w (.live .refreshLeg) c (commitTx c metas signers sPost) := by
    obtain ⟨_, marked, hMark, hStamp⟩ := (bind_ok_iff ..).mp h
    have cP := c0.stackOnly (pf.leg hi) still
    obtain ⟨legEq, hdrEq, dexEq, othersEq⟩ := bankruptProbe_readback pf.vp pf.vd pf.dp hi hMark hStamp
    have writes := (Leg.set_bankruptMark_memStackOr_struct _ _ _ _ (pf.leg hi).vl hMark).trans_same
      (Leg.set_lastRefreshSlot_memStackOr_struct _ _ _ _ (pf.leg hi).vl hStamp)
    have dexEq : Dex.read sPost (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) := dexEq.trans cP.rd
    have mktEq : Market.read sPost (b.dataPtr 1) = Market.read b.sPre (b.dataPtr 1) :=
      (Market.read_eq_of_memStackOr pf.vm writes fun _ hx hw => not_inSpan_of_spansDisjoint (pf.leg hi).ml hw hx).trans
        cP.rm
    have hdrEq : PortfolioHeader.read sPost (b.dataPtr 2) = PortfolioHeader.read b.sPre (b.dataPtr 2) :=
      hdrEq.trans cP.rh
    refine E.step ((cP.w.weaken fun _ h => E.dirty hi (.inl h)).trans_same
      (writes.weaken fun _ h => E.dirty hi (.inr h))) ?_
    rw [dexEq, mktEq, hdrEq]
    refine ⟨.refl, rfl, lockSum_move hi (fun j hj hne => congrArg legLock ?_) fun _ => ?_⟩
    · exact (othersEq _ (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne)).trans
        (Ctx.other_leg pf hi (Specs.ofNat_lt8 hj) (Specs.ofNat_ne hj hne).symm cP)
    · rw [UInt64.ofNat_toNat]
      exact congrArg (_ + ·) ((congrArg legLock cP.rl).symm.trans (congrArg legLock legEq).symm)
  svm_symexec +split run 2
  case' isTrue => rcases ifRun run with ⟨_, run⟩ | ⟨_, run⟩
  case isTrue.inr | isFalse => exact settleCase (SvmPeel.bind_require_ok run).2
  all_goals
    svm_symexec +split run 14 using [mulDiv64CeilSat_foot]
  all_goals first
    | exact probeCase (hframe.to_memStackOr cs.2) run
    | omega
/-- Carried relation of the resolved-market kernels: bucket sum, identity fields and the two zero facts. -/
structure Keep (D D' : Dex) (M M' : Market) : Prop where
  sum : bucketSum D' = bucketSum D
  dex : (D'.magic, D'.quoteMint, D'.vaultPda, D'.vaultBalance) = (D.magic, D.quoteMint, D.vaultPda, D.vaultBalance)
  mkt : (M'.magic, M'.dex, mktFrozenFields M', M'.status, M'.adlLong, M'.adlShort, M'.resolvedNum, M'.resolvedDen) =
    (M.magic, M.dex, mktFrozenFields M, M.status, M.adlLong, M.adlShort, M.resolvedNum, M.resolvedDen)
  pool : M.realizedPool.toNat = 0 → M'.realizedPool.toNat = 0
  front : M.insFronted.toNat = 0 → M'.insFronted.toNat = 0

/-- `Keep` is reflexive and transitive, so it is carried through each block of a kernel. -/
theorem Keep.refl {D : Dex} {M : Market} : Keep D D M M := ⟨rfl, rfl, rfl, id, id⟩
theorem Keep.trans {D D1 D2 : Dex} {M M1 M2 : Market} (a : Keep D D1 M M1) (b : Keep D1 D2 M1 M2) :
    Keep D D2 M M2 := ⟨b.sum.trans a.sum, b.dex.trans a.dex, b.mkt.trans a.mkt, b.pool ∘ a.pool, b.front ∘ a.front⟩

/-- `Keep` is a `DM` step. -/
theorem Keep.dm {D D' : Dex} {M M' : Market} (k : Keep D D' M M') : DM D D' M M' := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [Prod.mk.injEq] using k.mkt
  have e9 : M'.maxFrontBps = M.maxFrontBps := congrArg (·.2.maxFrontBps) e3
  refine ⟨k.dex, fun h => k.sum.trans (h.trans (congrArg (·.2.2.2.toNat) k.dex).symm), fun ⟨a1, a2, a3, a4, a5, a6⟩ =>
    ⟨e5 ▸ a1, e6 ▸ a2, e9 ▸ a3, a4.imp (fun h => UInt64.toNat_inj.mp (k.pool (congrArg UInt64.toNat h)))
      fun h => UInt64.toNat_inj.mp (k.front (congrArg UInt64.toNat h)),
      fun h => UInt64.toNat_inj.mp (k.front (congrArg UInt64.toNat (a5 (e9 ▸ h)))), ?_⟩, by rw [e1, e2, e3]⟩
  rw [e4, e7, e8]
  exact a6

/-- Close `Keep` across one block of typed field updates recorded in the context. -/
local macro "keep_done" : tactic => `(tactic| (
  refine ⟨?_, rfl, rfl, ?_, ?_⟩
  all_goals first
    | rfl
    | exact id
    | exact fun _ => rfl
    | (dsimp only [bucketSum] at *
       subst_vars
       omega)))

/-- **`sweepResolvedDust`** keeps the bucket sum, the identity fields of dex and market and both zero facts:
    every branch moves one amount between two dex buckets or zeroes `realizedPool` / `insFronted`. -/
theorem sweep_keeps {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 s d m p lp D M H L) (h : sweepResolvedDust d m s = .ok () s') :
    ∃ D' M', Ctx s0 s' d m p lp D' M' H L ∧ Keep D D' M M' := by
  unfold sweepResolvedDust at h
  ctx_peel_step h
  split at h
  case isFalse =>
    fin
    exact ⟨_, _, c, .refl⟩
  iterate 3 ctx_peel_step h
  extract_lets jpS at h
  have hjpS {s1 : SvmState} {D1 : Dex} {M1 : Market} (c : Ctx s0 s1 d m p lp D1 M1 H L) (k : Keep D D1 M M1)
      (h : jpS () s1 = .ok () s') : ∃ D' M', Ctx s0 s' d m p lp D' M' H L ∧ Keep D D' M M' := by
    dsimp only [jpS] at h
    repeat' (first | ctx_peel_step h | split at h)
    all_goals
      fin
      exact ⟨_, _, c, k.trans (by first | exact .refl | keep_done)⟩
  clear_value jpS
  split at h
  case' isTrue.isTrue =>
    iterate 2 ctx_peel_step h
    split at h
  case' isTrue.isTrue.isFalse => split at h
  case' isTrue.isTrue.isTrue | isTrue.isTrue.isFalse.isTrue | isTrue.isTrue.isFalse.isFalse =>
    iterate 2 ctx_peel_step h
  all_goals
    obtain ⟨D1, M1, c, k⟩ : ∃ D1 M1, Ctx s0 _ d m p lp D1 M1 H L ∧ Keep D D1 M M1 :=
      ⟨_, _, c, by first | exact .refl | keep_done⟩
    repeat' (first | ctx_peel_step h | split at h)
  all_goals first
    | exact hjpS c (k.trans (by first | exact .refl | keep_done)) h
    | (fin
       exact ⟨_, _, c, k⟩)
/-- **Opcode 17.** The compiled `handleClaimResolved` preserves the invariant, the frozen fields and the vault
    ledger inequalities: the payout moves `pay` from residual to capital, then `freeLegIfEmpty` and
    `sweepResolvedDust` run. -/
theorem claimResolved_pres (w : TypedWorld) : HandlerPres w .claimResolved := by
  intro ch metas signers ix hCpi sPost hB hInv _ _ _ h _
  change handleClaimResolved _ _ = _ at h
  unfold handleClaimResolved at h
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at h
  obtain ⟨b, E, h⟩ := dmpEntry hB hInv h
  have pf := E.frame
  svm_symexec h 7 using [findLegLoop_spec]
  subst s₁
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have f : Frame (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
    (AccountView.dataPtr (b.slotPtr 2)) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) := pf.leg hi
  have c := (Ctx.init (s := b.sPre) (d := AccountView.dataPtr (b.slotPtr 0)) (m := AccountView.dataPtr (b.slotPtr 1))
    (p := AccountView.dataPtr (b.slotPtr 2)) (lp := legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).stackOnly
      f E.still
  generalize hD : Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) = D0 at c
  generalize hM : Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) = M0 at c
  generalize hH : PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2)) = H0 at c
  generalize hL : Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) = L0 at c
  dsimp only at h
  ctx_peel h
  split at h
  case' isTrue => split at h
  case isTrue.isTrue => exact absurd ‹(0 : UInt64) > 0› (by decide)
  case' isFalse =>
    obtain ⟨pay, s2, hPay, h⟩ := (bind_ok_iff ..).mp h
    have c := c.stackOnly f (mulDiv64_step ⟨show 8 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩ hPay).2.2.2.1
  all_goals
    repeat' (first | ctx_peel_step h | split at h)
  all_goals
    obtain ⟨_, sF, hFree, hSweep⟩ := (bind_ok_iff ..).mp h
    obtain ⟨D', M', cS, kS⟩ := sweep_keeps f Ctx.init hSweep
    have packed : ∃ Dk Mk Hk Lk, Ctx b.sPre _ _ _ _ _ Dk Mk Hk Lk ∧ Keep D0 Dk M0 Mk ∧ Hk.magic = H0.magic ∧
        Hk.dex = H0.dex ∧ Hk.totalLockedMm = H0.totalLockedMm ∧ legLock Lk = legLock L0 :=
      ⟨_, _, _, _, c, by keep_done, rfl, rfl, rfl, rfl⟩
    obtain ⟨Dk, Mk, Hk, Lk, cK, kC, h1, h2, h3, h4⟩ := packed
    subst hD hM hH hL
    exact E.finish hi cK kC.dm (Prod.ext h1 h2)
      (fun _ => (congrArg (fun x : UInt64 => x.toNat + _) h3).trans (congrArg (fun n : Nat => _ + n) h4.symm))
      hFree cS kS.dm
end Percolator.Verify.PromiseCoreWaveHandlersTradeB
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersTradeB."
