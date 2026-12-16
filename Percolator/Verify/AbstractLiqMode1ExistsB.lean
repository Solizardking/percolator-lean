import Percolator.Verify.AbstractLiqMode1ExistsA
namespace Percolator.Verify.AbstractLiqMode1ExistsB
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers
  Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1HelpersB
  Percolator.Verify.AbstractLiqMode1StackFrame LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
  LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto.CpiBufAuto
  Percolator.Verify.AbstractLiqMode1ExistsA
/-- The margin-fit bounds survive a margin refresh that rewrites cached margins and the header totals. -/
theorem syncFits_after {L L' : Leg} {M : Market} {H H' : PortfolioHeader} {nM nI : UInt64}
    (fit : SyncFits L M H) (hs : L'.side = L.side) (hr : L'.rawBasis = L.rawBasis)
    (hM : nM.toNat = newMarginNat L M M.mmBps) (hI : nI.toNat = newMarginNat L M M.imBps)
    (cm : L'.cachedMm = nM) (ci : L'.cachedIm = nI)
    (tm : H'.totalMm = (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) + nM)
    (ti : H'.totalIm = (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) + nI)
    (lk : L'.lockedMm.toNat ≤ H'.totalLockedMm.toNat) (cp : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    SyncFits L' M H' := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, -, -⟩ := fit
  have eN (b : UInt64) : newMarginNat L' M b = newMarginNat L M b := by simp [newMarginNat, effNat, hs, hr]
  have eE : effNat L' M = effNat L M := by simp [effNat, hs, hr]
  refine ⟨by simpa only [eE] using f1, by simpa only [eE, hs] using f2, by simpa only [eE, hs] using f3,
    by simpa only [eE, hs] using f4, by simpa only [eE, hs] using f5, ?_, ?_, lk, cp⟩
  · rw [tm, cm, tot_back _ nM (hM ▸ f6), eN]
    exact f6
  · rw [ti, ci, tot_back _ nI (hI ▸ f7), eN]
    exact f7
/-- A stack-pointer-anchored step: framed memory above the old pointer, and the pointer never rises. -/
def Below (a x : SvmState) (W : Ptr → Prop) : Prop :=
  MemBelowSpOr a x W ∧ x.stackSp.toNat ≤ a.stackSp.toNat
theorem Below.trans {a b c : SvmState} {W : Ptr → Prop} (h1 : Below a b W) (h2 : Below b c W) : Below a c W :=
  ⟨MemBelowSpOr.trans_same h1.1 h2.1 h1.2, Nat.le_trans h2.2 h1.2⟩
theorem Below.weaken {a b : SvmState} {W V : Ptr → Prop} (sub : ∀ x, W x → V x) (h : Below a b W) :
    Below a b V := ⟨h.1.weaken sub, h.2⟩
open AbstractTradeWire3 in
theorem stack_not_wall {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {x : Ptr} (hx : x.toNat < STACK_MEM_HI.toNat) :
    ¬ QuadWall d m pA pB x := by
  rintro (h | h | h | h)
  all_goals exact Nat.not_le.mpr hx (Nat.le_trans
    (by first | exact qf.pfL.vd.1 | exact qf.pfL.vm.1 | exact qf.pfL.vp.1 | exact qf.pfS.vp.1) h.1)
/-- A stack cell survives every step anchored at or below it. -/
theorem cell_eq {a u : SvmState} {Q : Ptr → Prop} (hb : Below a u Q) {c : Ptr}
    (lo : a.stackSp.toNat ≤ c.toNat) (hi : c.toNat + 8 ≤ STACK_MEM_HI.toNat)
    (nq : ∀ x : Ptr, x.toNat < STACK_MEM_HI.toNat → ¬ Q x) : u.readU64 c = a.readU64 c :=
  hb.1.readU64_eq_of_disj lo (Nat.le_trans hi (by decide)) fun x hx => nq x (by
    unfold inSpan at hx
    have : (8 : UInt64).toNat = 8 := rfl
    omega)
open AbstractTradeWire3 in
theorem quadL {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {i : UInt64} (hi : i.toNat < 8) {s t : SvmState}
    (w : MemStackOr s t (Op17Wall d m pA (legPtrAt pA i))) : MemStackOr s t (QuadWall d m pA pB) :=
  w.weaken fun _ hx => hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim
    (fun h => Or.inr (Or.inr (Or.inl (hdr_pfl h)))) fun h => Or.inr (Or.inr (Or.inl (legPtrAt_inSpan_pfl qf.pfL hi h)))
open AbstractTradeWire3 in
theorem quadR {d m pA pB : Ptr} (qf : QuadFrame d m pA pB) {i : UInt64} (hi : i.toNat < 8) {s t : SvmState}
    (w : MemStackOr s t (Op17Wall d m pB (legPtrAt pB i))) : MemStackOr s t (QuadWall d m pA pB) :=
  w.weaken fun _ hx => hx.elim Or.inl fun h => h.elim (Or.inr ∘ Or.inl) fun h => h.elim
    (fun h => Or.inr (Or.inr (Or.inr (hdr_pfl h)))) fun h => Or.inr (Or.inr (Or.inr (legPtrAt_inSpan_pfl qf.pfS hi h)))
/-- Exact Mode 1 outcome. -/
def Mode1Post {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) (post : SvmState) : Prop :=
  let pT := AccountView.dataPtr h.victim
  let pK := AccountView.dataPtr h.kp
  let kl := creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis
  let M' := (bumped h.M)
  Dex.read post (AccountView.dataPtr h.dex) = h.D ∧ Market.read post (AccountView.dataPtr h.mkt) = h.M ∧
  PortfolioHeader.read post pT =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } ∧
  (PortfolioHeader.read post pT).totalMm.toNat < h.H.totalMm.toNat ∧
  (PortfolioHeader.read post pT).totalIm.toNat < h.H.totalIm.toNat ∧
  Leg.read post (legPtrAt pT h.i) = zeroLeg ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read post (legPtrAt pT j) = Leg.read h.sIn (legPtrAt pT j)) ∧
  (∃ nM nI : UInt64, nM.toNat = newMarginNat kl M' M'.mmBps ∧ nI.toNat = newMarginNat kl M' M'.imBps ∧
    Leg.read post (legPtrAt pK h.k) =
      { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := h.slot, bankruptMark := 0,
                postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := nM }) ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.k → Leg.read post (legPtrAt pK j) = Leg.read h.sIn (legPtrAt pK j)) ∧
  MemStackOr h.sIn post (AbstractTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) pT pK)
/-- Shared Mode 1 keeper takeover sequence: allocate the keeper's leg slot, settle the flat leg,
credit the victim's raw basis, enforce the keeper's portfolio IM check, and transport the victim
context across the keeper's writes. Reused by single-leg Mode 1 and multi-leg Mode 1/Cover. -/
theorem mode1_keeper_takeover_exists {dex mkt victim kp : AccountView} {pid trailStart trailCount i k slot : UInt64}
    {sIn t v : SvmState} {D D2 : Dex} {M M1 : Market} {H1 HK : PortfolioHeader} {L L1 LK : Leg}
    (qf : AbstractTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr kp)) (hi : i.toNat < 8) (hk : k.toNat < 8)
    (cv : Ctx sIn v (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) D2 M1 H1 L1)
    (kreads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr kp) (legPtrAt (AccountView.dataPtr kp) k) D M HK LK)
    (roomT : StackRoom t 1992) (roomV : StackRoom v 1000)
    (nz : (freshSetupState mkt pid trailStart trailCount t).stackSp ≠ 0)
    (r0 : (freshSetupState mkt pid trailStart trailCount t).readU64
      (freshSetupState mkt pid trailStart trailCount t).stackSp = pid)
    (r1 : (freshSetupState mkt pid trailStart trailCount t).readU64
      ((freshSetupState mkt pid trailStart trailCount t).stackSp + 8) = t.stackSp - 8)
    (r2 : (freshSetupState mkt pid trailStart trailCount t).readU64
      ((freshSetupState mkt pid trailStart trailCount t).stackSp + 16) = 1)
    (r3 : (freshSetupState mkt pid trailStart trailCount t).readU64 (t.stackSp - 8) = mkt)
    (belowAV : Below (freshSetupState mkt pid trailStart trailCount t) v (AbstractTradeWire3.QuadWall
      (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)))
    (pubkeys : ∀ u, MemStackOr sIn u (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex)
        (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
      readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
      u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey u (AccountView.keyPtr mkt) = L.market)
    (nonzero : mkt ≠ 0) (keyValid : SpanValid (AccountView.keyPtr mkt) 32)
    (keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size)
    (magic : M1.magic = MAGIC_MARKET)
    (fresh : (if slot ≥ M1.lastOracleSlot then slot - M1.lastOracleSlot else 0) ≤ M1.maxStaleness)
    (sideNe : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat) (kfree : LK.active = 0)
    (kocc : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0)
    (kmiss : ∀ j : UInt64, j.toNat < 8 → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
      (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M1.marketId)
    (kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
      (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT)
    (kmm : HK.totalMm.toNat + M1.minMm.toNat < 2 ^ 64) (kim : HK.totalIm.toNat + M1.minMm.toNat < 2 ^ 64)
    (kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64) (kcnt : M1.activeLegs.toNat + 1 < 2 ^ 64)
    (kfits : SyncFits (creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side L.rawBasis) (bumped M1) HK)
    (kback : newMarginNat (creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side L.rawBasis)
      (bumped M1) (bumped M1).mmBps ≤ HK.capital.toNat)
    (kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side L.rawBasis)
        (bumped M1) (bumped M1).imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat) :
    ∃ (u1 u2 u3 u4 : SvmState) (nK nIK : UInt64),
      let a := freshSetupState mkt pid trailStart trailCount t
      let kl := creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side L.rawBasis
      findOrAllocLegSlot (AccountView.dataPtr kp) (AccountView.keyPtr mkt) M1.marketId v = .ok k u1 ∧
      Leg.read u1 (legPtrAt (AccountView.dataPtr kp) k) = allocLeg LK M1.marketId L.market ∧
      settleAndRefreshLeg (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp) k slot false
        u1 = .ok 0 u2 ∧
      creditLegRaw (AccountView.dataPtr mkt) (AccountView.dataPtr kp) k L.side L.rawBasis slot u2 = .ok () u3 ∧
      requirePortfolioIm (AccountView.dataPtr kp) a.stackSp slot u3 = .ok () u4 ∧
      nK.toNat = newMarginNat kl (bumped M1) (bumped M1).mmBps ∧
      nIK.toNat = newMarginNat kl (bumped M1) (bumped M1).imBps ∧
      Ctx v u4 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
        (legPtrAt (AccountView.dataPtr kp) k) D2 (bumped M1) (PortfolioHeader.read u4 (AccountView.dataPtr kp))
        { kl with cachedMm := nK, cachedIm := nIK, lastRefreshSlot := slot, bankruptMark := 0,
                  postOracle := if M1.lastOracleSlot == slot then 1 else 0, lockedMm := nK } ∧
      Ctx u4 u4 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
        (legPtrAt (AccountView.dataPtr victim) i) D2 (bumped M1) H1 L1 ∧ StackRoom u4 640 := by
  have pfK := qf.pfS
  have fT := qf.pfL.leg hi
  have fK := pfK.leg hk
  let a := freshSetupState mkt pid trailStart trailCount t
  have kleg (j : UInt64) (hj : j.toNat < 8) : Leg.read v (legPtrAt (AccountView.dataPtr kp) j) =
      Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j) := foreign_leg qf hi hj (op17_wall_of_ctx fT cv)
  have wV := quadL qf hi (op17_wall_of_ctx fT cv)
  obtain ⟨u1, alloc, c1, sp1⟩ := findOrAllocLegSlot_alloc_exists pfK hk (Ctx.foreign qf hi hk cv kreads)
    (AccountView.keyPtr mkt) M1.marketId keyValid keyDisj (fun j hj => kleg j hj ▸ kmiss j hj)
    (fun j hj => kleg j (by omega) ▸ kocc j hj) kfree
  rw [(pubkeys v wV).2.2] at c1
  have room1 : StackRoom u1 1000 := roomV.of_sp_eq sp1
  obtain ⟨u2, settleK, c2, sp2⟩ := settleAndRefreshLeg_flat_exists pfK hk slot false c1
    (room1.mono (by omega)) rfl rfl rfl rfl rfl kmm kim kcap
  have room2 : StackRoom u2 1000 := room1.of_sp_eq sp2
  obtain ⟨u3, nK, nIK, credit, hK, hIK, cr3⟩ := creditLegRaw_exists pfK hk slot L.side L.rawBasis c2
    (room2.mono (by omega)) rfl sideNe kcnt (by simpa [allocLeg] using L.rawBasis.toNat_lt)
    (by simpa [allocLeg] using risk) kfits
  have hIK' : nIK.toNat = newMarginNat (creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side
      L.rawBasis) (bumped M1) (bumped M1).imBps := hIK
  have fcr := AbstractKernelInvPfl.rawLeg_frame (side := some L.side) pfK hk (room2.mono (by omega)) credit
  have room3 : StackRoom u3 960 := fcr.stack.room_after (room2.mono (by omega))
  have belowAU3 : Below a u3 (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) :=
    ((belowAV.trans (Below.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx)))
      (findOrAllocLegSlot_belowSp pfK alloc))).trans
      (Below.weaken (fun _ hx => hx.elim Or.inl fun hy => hy.elim (fun hz => Or.inr (Or.inl hz))
        fun hz => Or.inr (Or.inr (Or.inr hz)))
        (settleAndRefreshLeg_belowSp pfK hk (room1.mono (by omega)) settleK))).trans
      (Below.weaken (fun _ hx => hx.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        ⟨fcr.mem, fcr.stack.2⟩)
  obtain ⟨ownerK, sizeK, mkeyK⟩ := pubkeys u3 (wV.trans_same (quadR qf hk (op17_wall_of_ctx fK cr3)))
  have rl1 : 1992 ≤ t.stackSp.toNat := roomT.1
  have rl2 : t.stackSp.toNat ≤ 12884901888 := roomT.2
  have asp : a.stackSp = t.stackSp - 8 - 40 := by simp only [a, freshSetupState, writeU64_stackSp]
  have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (show 8 ≤ _ by omega)
  have asp' : a.stackSp.toNat = t.stackSp.toNat - 48 := by
    have h1 : (t.stackSp - 8 - 40).toNat = (t.stackSp - 8).toNat - 40 :=
      u64_sub_toNat_noWrap (show 40 ≤ (t.stackSp - 8).toNat by omega)
    rw [asp, h1]
    omega
  have nq (x : Ptr) (hx : x.toNat < STACK_MEM_HI.toNat) := stack_not_wall qf hx
  have cell (o : UInt64) (ho : o.toNat ≤ 40) : u3.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
    have add : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by omega)
    exact cell_eq belowAU3 (by omega) (show _ + 8 ≤ 12884901888 by omega) nq
  have cell0 := u64_add_0 a.stackSp ▸ cell 0 (by decide)
  have headK : u3.readU64 (t.stackSp - 8) = mkt := (cell_eq belowAU3 (c := t.stackSp - 8) (by omega)
    (show (t.stackSp - 8).toNat + 8 ≤ 12884901888 by omega) nq).trans r3
  have ck : Ctx v u3 (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
      (legPtrAt (AccountView.dataPtr kp) k) D2 (bumped M1) (PortfolioHeader.read u3 (AccountView.dataPtr kp))
      (Leg.read u3 (legPtrAt (AccountView.dataPtr kp) k)) := ⟨cr3.rd, cr3.rm, rfl, rfl, cr3.w⟩
  have eLc := cr3.rl
  have eHc := cr3.rh
  generalize Leg.read u3 (legPtrAt (AccountView.dataPtr kp) k) = Lc at ck eLc
  generalize PortfolioHeader.read u3 (AccountView.dataPtr kp) = Hc at ck eHc
  have LR := lockRebal_zero nK HK.capital HK.totalLockedMm (hK ▸ kback) kcap
  have fLs : Lc.side = L.side := eLc ▸ rfl
  have fLr : Lc.rawBasis = L.rawBasis := eLc ▸ UInt64.zero_add _
  have fLm : Lc.cachedMm = nK := by rw [eLc]
  have fLl : Lc.lockedMm = nK := eLc ▸ LR.1
  have lkc : Hc.totalLockedMm.toNat = HK.totalLockedMm.toNat + nK.toNat ∧
      Hc.capital.toNat + nK.toNat = HK.capital.toNat := eHc ▸ ⟨LR.2.2, LR.2.1⟩
  have bI : (if HK.totalIm ≥ (creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side
      L.rawBasis).cachedIm then HK.totalIm - (creditedLeg (keeperSettled LK M1 L.market slot) M1
      L.side L.rawBasis).cachedIm else 0) = HK.totalIm := by
    simp [creditedLeg, keeperSettled, allocLeg]
  have f7 : HK.totalIm.toNat + nIK.toNat < 2 ^ 64 := hIK ▸ bI ▸ kfits.2.2.2.2.2.2.1
  have eTI : Hc.totalIm.toNat = HK.totalIm.toNat + nIK.toNat := by
    rw [show Hc.totalIm = HK.totalIm + nIK from eHc ▸ congrArg (· + nIK) bI, UInt64.toNat_add, Nat.mod_eq_of_lt f7]
  have factsK := liveFacts ck fK.vl (pid := u3.readU64 a.stackSp) (slot := slot) (cell0.trans r0 ▸ ownerK) sizeK
    magic (fLs ▸ sideNe) (fLr ▸ risk) (by rw [eLc]) (eLc ▸ rfl) (eLc ▸ rfl) fresh (eLc ▸ hK)
    (syncFits_after kfits (eLc ▸ rfl) (eLc ▸ rfl) hK hIK fLm (by rw [eLc]) (eHc ▸ rfl) (eHc ▸ rfl)
      (fLl ▸ by omega) (by omega))
  let suppliedK := suppliedOf mkt nonzero factsK ((cell 16 (by decide)).trans r2)
    ((cell 8 (by decide)).trans r1) headK (mkeyK.trans (congrArg Leg.market (ck.rl.trans eLc)).symm)
  obtain ⟨u4, imRun, c4⟩ := requirePortfolioIm_single_exists pfK hk _ slot ck nz (room3.mono (by omega))
    (fun j hj ne => (Ctx.other_leg pfK hk hj (Ne.symm ne) ck).trans (kleg j hj) ▸ kother j hj ne)
    (by simp [eLc, creditedLeg, allocLeg]) (fLs ▸ sideNe) (by rw [eLc]) (by rw [eLc]) (fLm ▸ fLl ▸ Nat.le_refl _)
    suppliedK (by
      rw [show Market.read u3 (AccountView.dataPtr suppliedK.market) = bumped M1 from ck.rm, eLc]
      exact hIK) (by omega) (eTI ▸ by omega)
  have eLc' : Lc = { creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side L.rawBasis with
      cachedMm := nK, cachedIm := nIK, lastRefreshSlot := slot, bankruptMark := 0,
      postOracle := if M1.lastOracleSlot == slot then 1 else 0, lockedMm := nK } :=
    eLc.trans (congrArg (fun x => { creditedLeg (keeperSettled LK M1 L.market slot) M1 L.side L.rawBasis with
      cachedMm := nK, cachedIm := nIK, lastRefreshSlot := slot, bankruptMark := 0,
      postOracle := if M1.lastOracleSlot == slot then 1 else 0, lockedMm := x }) LR.1)
  exact ⟨u1, u2, u3, u4, nK, nIK, alloc, c1.rl, settleK, credit, imRun, hK, hIK,
    ⟨c4.rd, c4.rm, rfl, c4.rl.trans eLc', c4.w⟩, Ctx.foreign qf.swap hk hi c4 ⟨cv.rd, cv.rm, cv.rh, cv.rl,
      MemStackOr.refl _ _⟩,
    (AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _ (room3.mono (by omega)) imRun).2.room_after
      (room3.mono (by omega))⟩
end Percolator.Verify.AbstractLiqMode1ExistsB
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1ExistsB."
