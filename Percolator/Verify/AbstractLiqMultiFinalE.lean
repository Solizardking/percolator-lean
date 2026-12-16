import Percolator.Verify.AbstractLiqMultiFinalD
namespace Percolator.Verify.AbstractLiqMultiFinalE
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.MathAuto Percolator Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs TypedGeneralLiveness AbstractLiqMultiExistsA AbstractLiqMultiExistsF
  AbstractLiqMultiExistsG AbstractLiqForwardHelpers AbstractWindDownAndLiveness
  AbstractKernelInvPfl AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB AbstractLiqMode1HelpersA AbstractLiqMode1HelpersB AbstractLiqMode1StackFrame
  LeanSVM.Verify.HandlerAuto AbstractLiqMultiFinalD AbstractLiqMultiMode1A
/-- Construct the actual Mode 1 tail from post-fee account resources, with exact post-`totalMm`. -/
theorem mode1_takeover_exists_exact {s : SvmState} (h : TakeoverResources s) :
    ∃ t, TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
        h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i s = .ok () t ∧
      Leg.read t (legPtrAt h.pT h.i) = zeroLeg ∧
      (Leg.read t (legPtrAt h.pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.pT).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.pT + 1 = activeLegCount s h.pT ∧
      (PortfolioHeader.read t h.pT).totalMm.toNat = h.H.totalMm.toNat - h.L.cachedMm.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read t (legPtrAt h.pT j) = Leg.read s (legPtrAt h.pT j)) := by
  have qf := h.frame
  have pfK := qf.pfS
  have fK := pfK.leg h.kidx
  obtain ⟨u1, alloc, c1, sp1⟩ := findOrAllocLegSlot_alloc_exists pfK h.kidx (Ctx.foreign qf h.idx h.kidx h.reads
    h.kreads) (AccountView.keyPtr h.mkt) h.M.marketId h.keyValid h.keyDisj h.kmiss h.kocc h.kfree
  rw [h.marketKey s (MemStackOr.refl _ _)] at c1
  have room1 : StackRoom u1 1000 := h.room.of_sp_eq sp1
  obtain ⟨u2, settleK, c2, sp2⟩ := settleAndRefreshLeg_flat_exists pfK h.kidx h.slot false c1
    (room1.mono (by omega)) rfl rfl rfl rfl rfl h.kmm h.kim h.kcap
  have room2 : StackRoom u2 1000 := room1.of_sp_eq sp2
  obtain ⟨u3, nK, nIK, credit, hK, hIK, cr3⟩ := creditLegRaw_exists pfK h.kidx h.slot h.L.side h.L.rawBasis c2
    (room2.mono (by omega)) rfl h.side h.kcnt (by simpa [allocLeg] using h.L.rawBasis.toNat_lt)
    (by simpa [allocLeg] using h.risk) h.kfits
  have hIK' : nIK.toNat = newMarginNat (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side
    h.L.rawBasis) (bumped h.M) h.M.imBps := hIK
  have fcr := AbstractKernelInvPfl.rawLeg_frame (side := some h.L.side) pfK h.kidx (room2.mono (by omega)) credit
  have room3 : StackRoom u3 960 := fcr.stack.room_after (room2.mono (by omega))
  have ck : Ctx s u3 h.d h.m h.pK (legPtrAt h.pK h.k) h.D (bumped h.M) (PortfolioHeader.read u3 h.pK)
      (Leg.read u3 (legPtrAt h.pK h.k)) := ⟨cr3.rd, cr3.rm, rfl, rfl, cr3.w⟩
  have eLc := cr3.rl
  have eHc := cr3.rh
  generalize Leg.read u3 (legPtrAt h.pK h.k) = Lc at ck eLc
  generalize PortfolioHeader.read u3 h.pK = Hc at ck eHc
  have LR := lockRebal_zero nK h.HK.capital h.HK.totalLockedMm (hK ▸ h.kback) h.kcap
  have fLs : Lc.side = h.L.side := eLc ▸ rfl
  have fLr : Lc.rawBasis = h.L.rawBasis := eLc ▸ UInt64.zero_add _
  have fLm : Lc.cachedMm = nK := eLc ▸ rfl
  have fLl : Lc.lockedMm = nK := eLc ▸ LR.1
  have lkc : Hc.totalLockedMm.toNat = h.HK.totalLockedMm.toNat + nK.toNat ∧
      Hc.capital.toNat + nK.toNat = h.HK.capital.toNat := eHc ▸ ⟨LR.2.2, LR.2.1⟩
  have kcap := h.kcap
  have bI : (if h.HK.totalIm ≥ (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side
      h.L.rawBasis).cachedIm then h.HK.totalIm - (creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M
      h.L.side h.L.rawBasis).cachedIm else 0) = h.HK.totalIm := by
    simp [creditedLeg, keeperSettled, allocLeg]
  have f7 : h.HK.totalIm.toNat + nIK.toNat < 2 ^ 64 := hIK ▸ bI ▸ h.kfits.2.2.2.2.2.2.1
  have eTI : Hc.totalIm.toNat = h.HK.totalIm.toNat + nIK.toNat := by
    rw [show Hc.totalIm = h.HK.totalIm + nIK from eHc ▸ congrArg (· + nIK) bI, toNat_add_eq f7]
  have belowSU3 : Below s u3 (AbstractTradeWire3.QuadWall h.d h.m h.pT h.pK) :=
    ((Below.weaken (fun _ hx => Or.inr (Or.inr (Or.inr hx))) (findOrAllocLegSlot_belowSp pfK alloc)).trans
      (Below.weaken (fun _ hx => by
        rcases hx with hx | hx | hx
        all_goals simp only [hx, true_or, or_true])
        (settleAndRefreshLeg_belowSp pfK h.kidx (room1.mono (by omega)) settleK))).trans
      (Below.weaken (fun _ hx => hx.elim (fun hz => Or.inr (Or.inl hz)) fun hz => Or.inr (Or.inr (Or.inr hz)))
        ⟨fcr.mem, fcr.stack.2⟩)
  have wU3 := MemBelowSpOr.to_memStackOr belowSU3.1 h.room.2
  obtain ⟨ownerK, sizeK⟩ := h.pubkeys u3 wU3
  have mkeyK := h.marketKey u3 wU3
  have cell (o : UInt64) (ho : o.toNat ≤ 32) : u3.readU64 (h.freshCtx + o) = s.readU64 (h.freshCtx + o) :=
    have raw := h.ctxHigh
    have hi : h.freshCtx.toNat + 40 ≤ 12884901888 := raw
    have := toNat_add_eq (a := h.freshCtx) (b := o) (by omega)
    have := h.ctxLow
    cell_eq belowSU3 (by omega) (by omega) (fun _ hx => stack_not_wall qf hx)
  have cell0 := cell 0 (by decide)
  rw [u64_add_0] at cell0
  have headK : u3.readU64 h.mktArr = h.mkt :=
    (cell_eq belowSU3 h.arrLow h.arrHigh (fun _ hx => stack_not_wall qf hx)).trans h.ctxHead
  have hfitK : SyncFits Lc (bumped h.M) Hc :=
    syncFits_after h.kfits (eLc ▸ rfl) (eLc ▸ rfl) hK hIK fLm (eLc ▸ rfl) (eHc ▸ rfl) (eHc ▸ rfl) (by
      rw [fLl]
      omega) (by omega)
  have factsK := liveFacts ck fK.vl (pid := u3.readU64 h.freshCtx) (slot := h.slot) (by
      rw [cell0, h.ctxPid]
      exact ownerK) sizeK h.magic (fLs ▸ h.side) (fLr ▸ h.risk) (eLc ▸ rfl) (eLc ▸ rfl) (eLc ▸ rfl) h.fresh
    (eLc ▸ hK) hfitK
  let suppliedK := suppliedOf h.mkt h.nonzero factsK ((cell 16 (by decide)).trans h.ctxLength)
    ((cell 8 (by decide)).trans h.ctxArray) headK (by
      rw [mkeyK]
      exact (eLc ▸ congrArg Leg.market ck.rl :).symm)
  obtain ⟨u4, imRun, c4⟩ := requirePortfolioIm_single_exists pfK h.kidx _ h.slot ck h.ctxNonzero
    (room3.mono (by omega)) (fun j hj ne => Ctx.other_leg pfK h.kidx hj (Ne.symm ne) ck ▸ h.kother j hj ne)
    (by
      rw [eLc]
      simp [creditedLeg, allocLeg]) (fLs ▸ h.side) (eLc ▸ rfl) (eLc ▸ rfl) (by
      rw [fLm, fLl]
      exact Nat.le_refl _) suppliedK (by
      rw [show Market.read u3 (AccountView.dataPtr suppliedK.market) = (bumped h.M) from ck.rm, eLc]
      exact hIK) (by omega) (by
      rw [eTI]
      have := h.kcover
      omega)
  have cT := Ctx.foreign qf.swap h.kidx h.idx c4 h.reads
  have roomU4 : StackRoom u4 640 :=
    (AbstractLiqMode1Base.requirePortfolioIm_stack _ _ _ (room3.mono (by omega)) imRun).2.room_after
      (room3.mono (by omega))
  obtain ⟨f, debitRun, -, -, hdrF, legF, othF, -⟩ :=
    multiLeg_debitFreeK_exists qf.pfL h.idx h.slot cT (roomU4.mono (by omega)) h.active h.pnl h.lockLe (by
      show 1 ≤ (h.M.activeLegs + 1).toNat
      rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h.kcnt]
      omega) h.mm h.im h.capFit
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i oi s = .ok () f := by
    exact bind_step (guard (decide_eq_true (lt_iff_toNat.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1.rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun debitRun))))))
  obtain ⟨cu1, cu2⟩ := h.cursors
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h.guards
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i s = .ok () f := by
    unfold TypedLiqPhases.liqTail
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    have oi := h.liveOi
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong h.reads.rm) (rest _ (by simpa only [hs, ↓reduceIte] using oi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort h.reads.rm) (rest _ (by simpa only [hs, ↓reduceIte] using oi))
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read s (legPtrAt h.pT j) := fun j hj ne =>
    (othF j hj ne).trans (foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4))
  have openIn : legIsOpen (Leg.read s (legPtrAt h.pT h.i)) = true :=
    h.reads.rl ▸ (legIsOpen_iff_parts _).mpr ⟨h.active, h.side, h.risk⟩
  have mmEq : (PortfolioHeader.read f h.pT).totalMm.toNat = h.H.totalMm.toNat - h.L.cachedMm.toNat := by
    rw [hdrF, ite_eq_left (le_iff_toNat.mpr h.mmLe), toNat_sub_eq h.mmLe]
  have := h.mmPos
  have := h.mmLe
  exact ⟨f, tail, legF, legF ▸ h.risk, by omega, activeLegCount_after_zero h.idx openIn legF sibs, mmEq, sibs⟩
/-- Construct the actual Mode 1 tail from post-fee account resources. -/
theorem mode1_takeover_exists {s : SvmState} (h : TakeoverResources s) :
    ∃ t, TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
        h.L.rawBasis h.slot h.M.marketId h.freshCtx h.i s = .ok () t ∧
      Leg.read t (legPtrAt h.pT h.i) = zeroLeg ∧
      (Leg.read t (legPtrAt h.pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
      (PortfolioHeader.read t h.pT).totalMm.toNat < h.H.totalMm.toNat ∧
      activeLegCount t h.pT + 1 = activeLegCount s h.pT ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read t (legPtrAt h.pT j) = Leg.read s (legPtrAt h.pT j)) := by
  obtain ⟨t, tail, legF, raw, mm, cnt, -, sibs⟩ := mode1_takeover_exists_exact h
  exact ⟨t, tail, legF, raw, mm, cnt, sibs⟩
structure Mode1MtmWire (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  i : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg,
    ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  nine : decide (nAcc ≥ 9) = true
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : AbstractLiqMode1Base.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s =
    .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt) PErr.marketMismatch
    sIn = .ok () sIn
  frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
  idx : i.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  room : StackRoom sIn 2048
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12
abbrev Mode1MtmWire.d {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) := AccountView.dataPtr h.dex
abbrev Mode1MtmWire.m {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) := AccountView.dataPtr h.mkt
abbrev Mode1MtmWire.p {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) := AccountView.dataPtr h.victim
/-- The real Mode 1 handler suffix after solvent settlement. -/
def mode1MtmNext {input : Ptr} {s : SvmState} (h : Mode1MtmWire input s) (H : PortfolioHeader) (L : Leg) :
    SolanaM Unit := do
  let ctx ← multiLegMode1Setup h.mkt h.pid h.tokProg h.nAcc
  checkAllLegsFreshLoop h.p ctx h.slot 0 false
  TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
    (legPtrAt h.p h.i) L.posPnl h.L.rawBasis 0 H.capital L.lockedMm L.cachedMm 0 1 h.L.side
    (TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side
      h.L.rawBasis h.slot h.M.marketId ctx h.i)
end Percolator.Verify.AbstractLiqMultiFinalE
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiFinalE."
