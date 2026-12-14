import Percolator.Verify.TypedMarketBookKernels1

/-!
# Shared Kernel Specs Part 2: `settleAndRefreshLeg_book` (Issue #146)

Proves `settleAndRefreshLeg_book`: full `SettleBookRel` preservation across all branches of
`settleAndRefreshLeg` (gain, firewall loss, wind-down trigger, winner realization, margin sync).
-/

namespace Percolator.Verify.TypedMarketBookKernels2Aux

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedTradeWire1 TypedMarketSumsTransport TypedMarketSumsT1
open TypedPoolBucketBase TypedPoolBucketKernels TypedMarketBookBase TypedMarketBookTransport
open TypedMarketBookKernels1 TypedWindDownDrainPnlMath
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs LeanSVM.Verify.MathSpecs Classical

structure TailBookRel (d m p i : Ptr) (pp : UInt64) (s t : SvmState) : Prop where
  res : ResidualDelta s t d m
  nextId : (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId
  mid : (Market.read t m).marketId = (Market.read s m).marketId
  rawL : (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong
  rawS : (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort
  actL : (Market.read t m).activeLegs = (Market.read s m).activeLegs
  st : (Market.read t m).status = (Market.read s m).status
  pnl : (Market.read t m).totalPosPnl.toNat + pp.toNat =
    (Market.read s m).totalPosPnl.toNat + (Leg.read t (legPtrAt p i)).posPnl.toNat
  legAct : (Leg.read t (legPtrAt p i)).active = (Leg.read s (legPtrAt p i)).active
  legSide : (Leg.read t (legPtrAt p i)).side = (Leg.read s (legPtrAt p i)).side
  legRaw : (Leg.read t (legPtrAt p i)).rawBasis = (Leg.read s (legPtrAt p i)).rawBasis
  legMkt : (Leg.read t (legPtrAt p i)).market = (Leg.read s (legPtrAt p i)).market
  legMid : (Leg.read t (legPtrAt p i)).marketId = (Leg.read s (legPtrAt p i)).marketId
  flatLock : (Leg.read s (legPtrAt p i)).side = SIDE_FLAT ∨ (Leg.read s (legPtrAt p i)).rawBasis = 0 →
    (Leg.read t (legPtrAt p i)).lockedMm = 0
  otherLeg : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    Leg.read t (legPtrAt p j) = Leg.read s (legPtrAt p j)

theorem satAddGain_noWrap_both (g p t : UInt64) :
    t.toNat + (satAddGain g p t).toNat < 2 ^ 64 ∧ p.toNat + (satAddGain g p t).toNat < 2 ^ 64 := by
  unfold satAddGain
  dsimp only
  have hlt := t.toNat_lt
  have hlp := p.toNat_lt
  have hmax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := by decide
  have hrt : (0xFFFFFFFFFFFFFFFF - t).toNat = 2 ^ 64 - 1 - t.toNat := by
    rw [u64_sub_toNat (by omega), hmax]
  have hrp : (0xFFFFFFFFFFFFFFFF - p).toNat = 2 ^ 64 - 1 - p.toNat := by
    rw [u64_sub_toNat (by omega), hmax]
  split
  all_goals
    split
    all_goals u64_arith

theorem winner_ctx_fields {d m p lp : Ptr} {s mid : SvmState}
    {D : Dex} {M : Market} {H : PortfolioHeader} {L : Leg} {pp v : UInt64}
    (wout : WinnerOut s mid d m p lp D M H L pp v) :
    ∃ D1 M1 H1, Ctx s mid d m p lp D1 M1 H1 L ∧
      D1.nextMarketId = D.nextMarketId ∧ M1.marketId = M.marketId ∧
      M1.rawBasisLong = M.rawBasisLong ∧ M1.rawBasisShort = M.rawBasisShort ∧
      M1.activeLegs = M.activeLegs ∧ M1.status = M.status := by
  rcases wout with ⟨_, c⟩ | ⟨_, _, D1, M1, H1, c, _, _, _, _, hbr⟩
  · exact ⟨D, M, H, c, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rcases hbr with ⟨_, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨_, _, _, c, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, _, _, c, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem capStep_resDelta {d m p lp : Ptr} (f : Frame d m p lp) {s t : SvmState}
    (cap : UInt64) (h : capStep d m cap s = .ok () t) :
    ResidualDelta s t d m ∧ (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId ∧
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
    (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
    (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl := by
  have c := (Ctx.init : Ctx s s d m p lp _ _ _ _)
  unfold capStep at h
  split at h
  · ctx_peel h
    have nxt := loser_resDelta f cap h
    unfold ResidualDelta at nxt ⊢
    rw [c.rd, c.rm] at nxt
    exact nxt
  · fin
    exact ⟨.of_reads rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sfl_book {d m p lp : Ptr} (f : Frame d m p lp)
    {pp loss : UInt64} {ab : Bool} {ret : UInt64 × UInt64} {s t : SvmState}
    (h : settleFirewallLoss d m p lp pp loss ab s = .ok ret t) :
    ResidualDelta s t d m ∧ (Dex.read t d).nextMarketId = (Dex.read s d).nextMarketId ∧
    (Market.read t m).marketId = (Market.read s m).marketId ∧
    (Market.read t m).rawBasisLong = (Market.read s m).rawBasisLong ∧
    (Market.read t m).rawBasisShort = (Market.read s m).rawBasisShort ∧
    (Market.read t m).activeLegs = (Market.read s m).activeLegs ∧
    (Market.read t m).status = (Market.read s m).status ∧
    (Market.read t m).totalPosPnl.toNat + pp.toNat = (Market.read s m).totalPosPnl.toNat + ret.1.toNat ∧
    (Leg.read t lp).active = (Leg.read s lp).active ∧ (Leg.read t lp).side = (Leg.read s lp).side ∧
    (Leg.read t lp).rawBasis = (Leg.read s lp).rawBasis ∧ (Leg.read t lp).market = (Leg.read s lp).market ∧
    (Leg.read t lp).marketId = (Leg.read s lp).marketId := by
  let pb := minU loss pp
  let fd := minU (loss - pb) (PortfolioHeader.read s p).capital
  let ld := minU (loss - pb - fd) (Leg.read s lp).lockedMm
  have c : Ctx s s d m p lp _ _ _ _ := Ctx.init
  rw [sfl_eq_model] at h
  unfold sflModel at h
  simp only [show (if loss < pp then loss else pp) = pb from rfl] at h
  bd
  obtain ⟨M1, c, hM1, hpbLe⟩ := burnStep_spec f pb c hk
  ctx_peel h
  simp only [show (if loss - pb < (PortfolioHeader.read s p).capital then loss - pb
    else (PortfolioHeader.read s p).capital) = fd from rfl] at h
  bd
  obtain ⟨H2, c, _⟩ := freeStep_spec f _ fd c rfl hk
  ctx_peel h
  simp only [show (if loss - pb - fd < (Leg.read s lp).lockedMm then loss - pb - fd
    else (Leg.read s lp).lockedMm) = ld from rfl] at h
  bdn _ s3 hk
  obtain ⟨H3, L3, c3, _, hL3, _⟩ := lockStep_spec f _ ld c rfl hk
  bd
  have b1 := writeOff_resDelta f _ ab hk
  obtain ⟨_, _, D2, M2, c4, _, _, _, _, _⟩ := writeOff_unified f _ _ ab c3 hk
  bd
  have b2 := capStep_resDelta f (fd + ld) hk
  obtain ⟨_, _, c5, _, _, _, _, _, _⟩ := capStep_spec f (fd + ld) c4 hk
  obtain ⟨hret, rfl⟩ := (pure_ok_iff ..).mp h
  have hret1 : ret.1 = pp - pb := congrArg Prod.fst hret
  have hpbP : pb.toNat ≤ pp.toNat := by
    unfold pb minU
    split
    all_goals u64_arith
  have hRes3 : ResidualDelta s s3 d m := by
    unfold ResidualDelta
    rw [c3.rd, c3.rm, hM1]
  have hRes : ResidualDelta s t d m := hRes3.trans (b1.1.trans b2.1)
  have hD3 : (Dex.read s3 d).nextMarketId = (Dex.read s d).nextMarketId := by rw [c3.rd]
  refine ⟨hRes, b2.2.1.trans (b1.2.1.trans hD3),
    b2.2.2.1.trans (b1.2.2.1.trans (by rw [c3.rm, hM1])),
    b2.2.2.2.1.trans (b1.2.2.2.1.trans (by rw [c3.rm, hM1])),
    b2.2.2.2.2.1.trans (b1.2.2.2.2.1.trans (by rw [c3.rm, hM1])),
    b2.2.2.2.2.2.1.trans (b1.2.2.2.2.2.1.trans (by rw [c3.rm, hM1])),
    b2.2.2.2.2.2.2.1.trans (b1.2.2.2.2.2.2.1.trans (by rw [c3.rm, hM1])), ?_,
    by rw [c5.rl, hL3], by rw [c5.rl, hL3], by rw [c5.rl, hL3], by rw [c5.rl, hL3], by rw [c5.rl, hL3]⟩
  rw [b2.2.2.2.2.2.2.2, b1.2.2.2.2.2.2.2, c3.rm, hM1, hret1]
  dsimp only
  rw [u64_sub_toNat hpbLe, u64_sub_toNat hpbP]
  omega

theorem tailK_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot pp r0 rr : UInt64)
    (h : tailK d m p i slot pp r0 s = .ok rr t) (room : StackRoom s 48) :
    TailBookRel d m p i pp s t := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold tailK at h
  bdn v mid hw
  have hwr := winner_resDelta f (room.mono (by decide)) hw
  obtain ⟨D1, M1, H1, c1, hd1, hm1, hrl1, hrs1, hal1, hst1⟩ :=
    winner_ctx_fields (realizeWinnerPnl_spec f pp v s mid c.rd c.rm c.rh c.rl (room.mono (by decide)) hw)
  have c := c.trans c1
  have step := (TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p i true).2
    pp s mid v (room.mono (by decide)) hw
  setL Leg.read_after_set_posPnl
  bdn v2 last hs
  have sy := syncLegMargins_book pf hi (StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))) hs
  fin
  have hRes : ResidualDelta s t d m :=
    hwr.1.trans ((ResidualDelta.of_reads (c.rd.trans c1.rd.symm) (c.rm.trans c1.rm.symm)).trans sy.res)
  have hSyncPnl := sy.pnl
  rw [c.rm, c.rl] at hSyncPnl
  rw [c1.rm] at hwr
  have hPnl : (Market.read t m).totalPosPnl.toNat + pp.toNat =
      (Market.read s m).totalPosPnl.toNat + (Leg.read t (legPtrAt p i)).posPnl.toNat := by
    dsimp only at hSyncPnl
    omega
  obtain ⟨_, _, _, _, out, _⟩ := syncLegMargins_spec pf hi slot _ t rfl rfl rfl rfl
    (StackStep.room_after room (StackStep.of_sp step (storeU64_sp hk))) hs
  exact ⟨hRes, sy.nextId.trans ((congrArg Dex.nextMarketId c.rd).trans hd1),
    sy.mid.trans ((congrArg Market.marketId c.rm).trans hm1),
    sy.rawL.trans ((congrArg Market.rawBasisLong c.rm).trans hrl1),
    sy.rawS.trans ((congrArg Market.rawBasisShort c.rm).trans hrs1),
    sy.actL.trans ((congrArg Market.activeLegs c.rm).trans hal1),
    (congrArg Market.status out.rm).trans ((congrArg Market.status c.rm).trans hst1), hPnl,
    sy.legAct.trans (by rw [c.rl]), sy.legSide.trans (by rw [c.rl]),
    sy.legRaw.trans (by rw [c.rl]), sy.legMkt.trans (by rw [c.rl]),
    sy.legMid.trans (by rw [c.rl]), fun hfl => sy.flatLock (by
      rw [c.rl]
      exact hfl),
    fun j hj hne => (sy.otherLeg j hj hne).trans (Ctx.other_leg pf hi hj hne.symm c)⟩

theorem finK_book {d m p i : Ptr} (pf : PFrame d m p) (hi : i.toNat < 8)
    {s t : SvmState} (slot k pp r0 rr : UInt64)
    (h : finK d m p i slot k pp r0 s = .ok rr t) (room : StackRoom s 48) :
    TailBookRel d m p i pp s t := by
  have f := pf.leg hi
  have c := (Ctx.init : Ctx s s d m p (legPtrAt p i) _ _ _ _)
  unfold finK at h
  setL Leg.read_after_set_entryK
  have nxt := tailK_book pf hi slot pp r0 rr h (StackRoom.of_sp_eq room (storeU64_sp hk))
  exact ⟨(ResidualDelta.of_reads c.rd c.rm).trans nxt.res, nxt.nextId.trans (by rw [c.rd]),
    nxt.mid.trans (by rw [c.rm]), nxt.rawL.trans (by rw [c.rm]),
    nxt.rawS.trans (by rw [c.rm]), nxt.actL.trans (by rw [c.rm]),
    nxt.st.trans (by rw [c.rm]), by
      have hp := nxt.pnl
      rw [c.rm] at hp
      exact hp,
    nxt.legAct.trans (by rw [c.rl]), nxt.legSide.trans (by rw [c.rl]),
    nxt.legRaw.trans (by rw [c.rl]), nxt.legMkt.trans (by rw [c.rl]),
    nxt.legMid.trans (by rw [c.rl]), fun hfl => nxt.flatLock (by
      rw [c.rl]
      exact hfl),
    fun j hj hne => (nxt.otherLeg j hj hne).trans (Ctx.other_leg pf hi hj hne.symm c)⟩


end Percolator.Verify.TypedMarketBookKernels2Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookKernels2Aux."
