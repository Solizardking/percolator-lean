/-
  Percolator.Verify.PromiseCoreWaveHandlersTradeC
  Opcode 13 (`ClearDeadLeg`) of the `trade` field of the #200 G1 premise `WaveHandlers`: with `TradeB`, 3 of the 6
  `HandlerPres` obligations of `TradeOpsPres`.
  PROVED here:
  * `closeLong_rel`, `closeShort_rel`, `close_rel`: `closeSingleLegSide` on either side writes three market fields
    of that side, stores an ADL index of at most `ADL_ONE` and satisfies `MktRel`, in both the active and the
    wind-down mode.
  * `clearDeadLeg_pres : HandlerPres w .clearDeadLeg` for every `TypedWorld`, on all six paths (bad-debt
    freshness check taken or not, with or without trailing accounts, long or short leg).
  ASSUMED: nothing beyond the premises of `HandlerPres` itself.
  NOT PROVED: `HandlerPres` for opcodes 11 (`Trade`), 12 (`Liquidate`) and 23 (`TradeWithMatcher`).
  `TradeOpsPres w` needs all six, so it is NOT concluded here and G1 stays open.
-/
import Percolator.Verify.PromiseCoreWaveHandlersTradeB

namespace Percolator.Verify.PromiseCoreWaveHandlersTradeC

open LeanSVM hiding getClockSlot
open LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.PromiseCoreWaveHandlersTradeA
open Percolator.Verify.PromiseCoreWaveHandlersTradeB (settle_dm)
open Percolator.Verify.PromiseCoreKernelFootprints Percolator.Verify.AbstractTradeAndLiqSpecs

set_option hygiene false in
/-- Step `closeSingleLegSide` on one side, given that side's typed setters `setOi`, `setRaw` and the readback
    lemma `readAdl` of its ADL field. -/
local macro "close_side " setOi:ident setRaw:ident readAdl:ident : tactic => `(tactic| (
  unfold closeSingleLegSide at h
  iterate 2 ctx_peel_step h
  cases wd
  all_goals
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  case' false =>
    obtain ⟨cap, s1, hk, h⟩ := (bind_ok_iff ..).mp h
    have st1 := (legCloseCap_spec (hSp.mono (by decide)) hk).2
    have c := c.stackOnly f st1.2.1
    iterate 2 ctx_peel_step h
    have stk := st1.1
  case' true =>
    ctx_peel_step h
    repeat' split at h
  any_goals
    obtain ⟨red, s1, hk, h⟩ := (bind_ok_iff ..).mp h
    have st1 : StepOK s s1 8 := by first
      | exact (mulDiv64_step (hSp.mono (by decide)) hk).2.2
      | exact ((pure_ok_iff ..).mp hk).2 ▸ .refl _ _
    have c := c.stackOnly f st1.2.1
    ctx_peel_step h
    change ($setOi m _ >>= _) s1 = _ at h
    ctx_peel_step h
    have stk := StackStep.of_sp st1.1 (storeU64_sp hk)
  all_goals
    change ($setRaw m _ >>= _) _ = _ at h
    ctx_peel_step h
    have room := StackRoom.of_sp_eq (MathSpecs.StackStep.room_after hSp stk) (storeU64_sp hk)
    obtain ⟨adl, s3, hk, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, le, st3⟩ := deriveAdlU64_spec room hk
    have c := c.stackOnly f st3.2.1
    obtain ⟨r, w⟩ := $readAdl _ _ _ _ f.vm h
    rw [c.rm] at r
    have c := c.wM f (by decide) (by decide) r w
    have le := UInt64.le_iff_toNat_le.mpr (c_adl_one ▸ le)
    exact ⟨_, c, fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨by first | exact le | exact a1, by first | exact le | exact a2, a3,
      a4, a5, a6⟩, rfl, fun _ => rfl, 0, fun _ => rfl, by simp [minU_zero_left], by simp [minU_zero_left]⟩))

/-- **`closeSingleLegSide`, long side**: only `oiLong`, `rawBasisLong` and `adlLong` change, the stored ADL index is
    at most `ADL_ONE`, and the market relation `MktRel` holds with dex, header and leg untouched. -/
theorem closeLong_rel {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {rawB : UInt64} {wd : Bool} (c : Ctx s0 s d m p lp D M H L)
    (hSp : StackRoom s (8 + 8))
    (h : closeSingleLegSide m Market.oiLongOff Market.rawBasisLongOff Market.adlLongOff rawB wd s = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktRel D D M M' := by
  close_side Market.set_oiLong Market.set_rawBasisLong Market.read_after_set_adlLong
/-- **`closeSingleLegSide`, short side**: the same statement for `oiShort`, `rawBasisShort` and `adlShort`. -/
theorem closeShort_rel {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {rawB : UInt64} {wd : Bool} (c : Ctx s0 s d m p lp D M H L)
    (hSp : StackRoom s (8 + 8))
    (h : closeSingleLegSide m Market.oiShortOff Market.rawBasisShortOff Market.adlShortOff rawB wd s = .ok () s') :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktRel D D M M' := by
  close_side Market.set_oiShort Market.set_rawBasisShort Market.read_after_set_adlShort

/-- Either side of `closeSingleLegSide`, selected by its three offsets. -/
theorem close_rel {d m p lp : Ptr} (f : Frame d m p lp) {s0 s s' : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} {oiOff rawOff adlOff rawB : UInt64} {wd : Bool} (c : Ctx s0 s d m p lp D M H L)
    (hSp : StackRoom s (8 + 8)) (h : closeSingleLegSide m oiOff rawOff adlOff rawB wd s = .ok () s')
    (side : (oiOff, rawOff, adlOff) = (Market.oiLongOff, Market.rawBasisLongOff, Market.adlLongOff) ∨
      (oiOff, rawOff, adlOff) = (Market.oiShortOff, Market.rawBasisShortOff, Market.adlShortOff)) :
    ∃ M', Ctx s0 s' d m p lp D M' H L ∧ MktRel D D M M' := by
  rcases side with e | e
  all_goals
    obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using e
  · exact closeLong_rel f c hSp h
  · exact closeShort_rel f c hSp h

/-- **Opcode 13.** The compiled `handleClearDeadLeg` preserves the invariant, the frozen fields and the vault
    ledger inequalities: settle, the optional all-legs freshness check (stack only), the side close, the leg
    flattening, `syncLegMargins` and `freeLegIfEmpty`. -/
theorem clearDeadLeg_pres (w : TypedWorld) : HandlerPres w .clearDeadLeg := by
  intro ch metas signers ix hCpi sPost hB hInv _ _ _ h _
  change handleClearDeadLeg _ _ = _ at h
  unfold handleClearDeadLeg at h
  simp only [DexMarketPortfolioAccs.unpack, unpack3, bind_assoc, pure_bind] at h
  obtain ⟨b, E, h⟩ := dmpEntry hB hInv h
  have pf := E.frame
  svm_symexec h
  peel h with slot clockPost hClock
  have ⟨cf, cs⟩ := getClockSlot_foot (show 40 ≤ STACK_MEM_HI.toNat by decide) hClock
  have clock := E.still.trans_same (cf.to_memStackOr (Nat.le_refl _))
  svm_symexec h 3 using [findLegLoop_spec]
  subst clockPost₁
  have hi : slotIdx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hreq_1
  have f : Frame (AccountView.dataPtr (b.slotPtr 0)) (AccountView.dataPtr (b.slotPtr 1))
    (AccountView.dataPtr (b.slotPtr 2)) (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) := pf.leg hi
  have c := (Ctx.init (s := b.sPre) (d := AccountView.dataPtr (b.slotPtr 0)) (m := AccountView.dataPtr (b.slotPtr 1))
    (p := AccountView.dataPtr (b.slotPtr 2)) (lp := legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx)).stackOnly
      f clock
  generalize hD : Dex.read b.sPre (AccountView.dataPtr (b.slotPtr 0)) = D0 at c
  generalize hM : Market.read b.sPre (AccountView.dataPtr (b.slotPtr 1)) = M0 at c
  generalize hH : PortfolioHeader.read b.sPre (AccountView.dataPtr (b.slotPtr 2)) = H0 at c
  generalize hL : Leg.read b.sPre (legPtrAt (AccountView.dataPtr (b.slotPtr 2)) slotIdx) = L0 at c
  have act : L0.active ≠ 0 := c.rl ▸ FirstRes.active hfindLegLoop_1 hreq_1
  dsimp only at h
  ctx_peel h
  obtain ⟨sf, settled, hSettle, h⟩ := (bind_ok_iff ..).mp h
  have hi8 : STACK_MEM_HI.toNat - 40 ≤ clockPost.stackSp.toNat := cs.1
  have ss := (settleAndRefreshLeg_foot hreq_1 (Nat.le_trans (show 96 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1)
    hSettle).2
  obtain ⟨D1, M1, H1, L1, c, dm, hp, i3, bal⟩ := settle_dm pf hi c act
    ⟨Nat.le_trans (show 56 ≤ STACK_MEM_HI.toNat - 40 by decide) cs.1, cs.2⟩ hSettle
  have big : 1000 ≤ STACK_MEM_HI.toNat := by decide
  have s1 := ss.1
  have s2 := ss.2
  have s3 : clockPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := cs.2
  have up : settled.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  svm_symexec +split h
  any_goals
    have b2 : freshCtx.toNat + 40 ≤ settled.stackSp.toNat := by svm_frame_arith
    obtain ⟨_, sL, hLoop, h⟩ := (bind_ok_iff ..).mp h
    have t1 := hstack.1
    have t2 := hstack.2
    have ⟨lf, ls⟩ := checkAllLegsFreshLoop_foot _ _ _ _ _ _ _ (by omega) hLoop
    have t3 := ls.1
    have t4 := ls.2
    have c := c.stackOnly f (((hframe.weaken_below (V := fun _ => False) (by
      foot_sub [UInt64.toNat_sub _ mktArr, UInt64.toNat_sub _ freshCtx])).to_memStackOr (by omega)).trans_same
      (lf.to_memStackOr (by omega)))
    have up : sL.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
    split at h
  all_goals
    obtain ⟨_, s5, hClose, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨-, st5⟩ := closeSingleLegSide_foot (by omega) hClose
    obtain ⟨M2, c, relC⟩ := close_rel f c ⟨by omega, up⟩ hClose (by first | exact .inl rfl | exact .inr rfl)
    ctx_peel_step h
    have e1 := storeU8_sp hk
    ctx_peel_step h
    have e2 := storeU64_sp hk
    ctx_peel_step h
    have e3 := kSubU64At_sp hk
    obtain ⟨_, s9, hSync, hFree⟩ := (bind_ok_iff ..).mp h
    have eq := e3.trans (e2.trans e1)
    have s4 := st5.1
    have s5 := st5.2
    obtain ⟨newMm, newIm, -, -, c2, lf, -⟩ := syncLegMargins_spec pf hi slot _ _ c.rd c.rm c.rh c.rl
      ⟨eq ▸ (by omega), eq ▸ (by omega)⟩ hSync
    have packed : ∃ M3 H3 L3, Ctx b.sPre s9 _ _ _ _ D1 M3 H3 L3 ∧ DM D1 D1 M2 M3 ∧ (H3.magic, H3.dex) =
        (H1.magic, H1.dex) ∧ L3.active = L1.active ∧
        H3.totalLockedMm.toNat + L1.lockedMm.toNat = H1.totalLockedMm.toNat + L3.lockedMm.toNat :=
      ⟨_, _, _, c.trans c2, ⟨rfl, id, fun ⟨a1, a2, a3, a4, a5, a6⟩ => ⟨a1, a2, a3, a4, a5, a6⟩, rfl⟩, rfl, rfl, lf.2⟩
    obtain ⟨M3, H3, L3, cK, dm3, j2, j3, lk⟩ := packed
    have lock : legLock L0 ≤ H0.totalLockedMm.toNat →
        H3.totalLockedMm.toNat + legLock L0 = H0.totalLockedMm.toNat + legLock L3 := by
      intro hle
      have moved := bal hle
      simp only [legLock, j3, i3, act, ↓reduceIte] at moved hle ⊢
      omega
    subst hD hM hH hL
    exact E.finish hi cK (dm.trans ((DM.ofRel relC rfl rfl).trans dm3)) (j2.trans hp) lock hFree Ctx.init .refl
end Percolator.Verify.PromiseCoreWaveHandlersTradeC
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreWaveHandlersTradeC."
