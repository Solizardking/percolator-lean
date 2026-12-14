/-
  Issue #161 (Constructive Tx 3 Helpers — Alice Settle & `zeroAliceCap` Readback):
  Proves `alice_tx3_settle_ok` (`lockedMm: 49 -> 37`, releasing `12` to `capital`),
  `mode1_setup_bind`, and `zeroAliceCap_read` symbolically (ZERO `decide +kernel` on `SolanaM`).
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx2
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx3Prep

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessTx1Prep
open Percolator.Verify.TypedLiqSameMktWitnessTx2Prep

theorem bind_step_any {α β : Type} {a : SolanaM α} {f : α → SolanaM β} {v : α}
    {s s1 : SvmState} {res : SvmStep β} (h1 : a s = .ok v s1) (h2 : f v s1 = res) :
    (a >>= f) s = res := by
  change (match a s with | .ok x s' => f x s' | .err c s' => .err c s') = res
  rw [h1]
  exact h2

theorem errCodeOf_err {r : SvmStep Unit} {c : UInt64} {s : SvmState}
    (h : r = .err c s) : errCodeOf r = some c := by
  subst h
  rfl

private theorem subTotLock {d m p : Ptr} {i : UInt64} {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p (legPtrAt p i))
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (v : UInt64) (hle : v.toNat ≤ H.totalLockedMm.toNat) :
    ∃ s', (PortfolioHeader.sub_totalLockedMm p v) s = .ok (H.totalLockedMm - v) s' ∧
      s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (legPtrAt p i) D M { H with totalLockedMm := H.totalLockedMm - v } L := by
  refine ⟨s.writeU64 (p + PortfolioHeader.totalLockedMmOff) (H.totalLockedMm - v), ?_,
    writeU64_stackSp .., ?_⟩
  · unfold PortfolioHeader.sub_totalLockedMm
    exact bind_step (fieldRun PortfolioHeader.totalLockedMm c.rh)
      (bind_step (checkedSub64_succeeds H.totalLockedMm v _ s hle) (bind_step rfl rfl))
  · obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_totalLockedMm p (H.totalLockedMm - v) s _ f.vp rfl
    exact c.wH f (by decide) (by decide) (by rw [r, c.rh]) w

private theorem addPflCap {d m p : Ptr} {i : UInt64} {s0 s : SvmState} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (f : Frame d m p (legPtrAt p i))
    (c : Ctx s0 s d m p (legPtrAt p i) D M H L) (v : UInt64)
    (hFit : H.capital.toNat + v.toNat < 2 ^ 64) :
    ∃ s', (PortfolioHeader.add_capital p v) s = .ok (H.capital + v) s' ∧ s'.stackSp = s.stackSp ∧
      Ctx s0 s' d m p (legPtrAt p i) D M { H with capital := H.capital + v } L := by
  refine ⟨s.writeU64 (p + PortfolioHeader.capitalOff) (H.capital + v), ?_, writeU64_stackSp .., ?_⟩
  · unfold PortfolioHeader.add_capital
    exact bind_step (fieldRun PortfolioHeader.capital c.rh)
      (bind_step (checkedAdd64_succeeds H.capital v s hFit) (bind_step rfl rfl))
  · obtain ⟨r, w⟩ := PortfolioHeader.read_after_set_capital p (H.capital + v) s _ f.vp rfl
    exact c.wH f (by decide) (by decide) (by rw [r, c.rh]) w

theorem alice_tx3_settle_ok {d m p : Ptr} (pf : PFrame d m p) {s0 : SvmState}
    (cap : UInt64) (hCap : cap = 11 ∨ cap = 0)
    (c : Ctx s0 s0 d m p (legPtrAt p 0) wD2Val wM2Post { wA1Post with capital := cap } wAL1Post)
    (room : StackRoom s0 64) :
    ∃ t, settleAndRefreshLeg d m p 0 100 false s0 = .ok 0 t ∧
      Ctx s0 t d m p (legPtrAt p 0) wD2Val wM2Post
        { wA1Post with capital := cap + 12, totalLockedMm := 37, totalMm := 37, totalIm := 73 }
        { wAL1Post with cachedMm := 37, cachedIm := 73, lockedMm := 37 } ∧
      StackStep s0 t 56 := by
  have f := pf.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨s0a, r0a, sp0a, c0a⟩ := ctx_set_Leg_entryK f c K_ZERO
  obtain ⟨s0b, r0b, sp0b, c0bRaw⟩ := ctx_set_Leg_posPnl f c0a 0
  have c0b : Ctx s0 s0b d m p (legPtrAt p 0) wD2Val wM2Post { wA1Post with capital := cap } wAL1Post :=
    ⟨c0bRaw.rd, c0bRaw.rm, c0bRaw.rh, by
      rw [c0bRaw.rl]
      decide, c0bRaw.w⟩
  have rm0b : StackRoom s0b 64 := room.of_sp_eq (sp0b.trans sp0a)
  obtain ⟨rE, s1, hE, hvE, _, stE, mE, _⟩ :=
    mulDiv64Ceil_succeeds_full 600000 600000 1000000 s0b (by decide) (by decide) (rm0b.mono (by omega))
  have hrE : rE = 360000 := UInt64.toNat_inj.mp (hvE.trans (by decide))
  subst hrE
  have rm1 : StackRoom s1 56 := stE.room_after rm0b
  obtain ⟨rM1, s2, hM1, hvM1, _, stM1, mM1, _⟩ :=
    mulDiv64Ceil_succeeds_full 360000 1000 POS_SCALE s1 (by decide) (by decide) (rm1.mono (by omega))
  have hrM1 : rM1 = 360 := UInt64.toNat_inj.mp (hvM1.trans (by decide))
  subst hrM1
  have rm2 : StackRoom s2 48 := stM1.room_after rm1
  obtain ⟨rM2, s3, hM2, hvM2, _, stM2, mM2, _⟩ :=
    mulDiv64Ceil_succeeds_full 360 1000 BPS_DEN s2 (by decide) (by decide) (rm2.mono (by omega))
  have hrM2 : rM2 = 36 := UInt64.toNat_inj.mp (hvM2.trans (by decide))
  subst hrM2
  have rm3 : StackRoom s3 40 := stM2.room_after rm2
  obtain ⟨rI1, s4, hI1, hvI1, _, stI1, mI1, _⟩ :=
    mulDiv64Ceil_succeeds_full 360000 1000 POS_SCALE s3 (by decide) (by decide) (rm3.mono (by omega))
  have hrI1 : rI1 = 360 := UInt64.toNat_inj.mp (hvI1.trans (by decide))
  subst hrI1
  have rm4 : StackRoom s4 32 := stI1.room_after rm3
  obtain ⟨rI2, s5, hI2, hvI2, _, stI2, mI2, _⟩ :=
    mulDiv64Ceil_succeeds_full 360 2000 BPS_DEN s4 (by decide) (by decide) (rm4.mono (by omega))
  have hrI2 : rI2 = 72 := UInt64.toNat_inj.mp (hvI2.trans (by decide))
  subst hrI2
  have c1 := c0b.stackOnly f (memStackOr_false_of_stack mE)
  have c3 := c1.stackOnly f ((memStackOr_false_of_stack mM1).trans_same (memStackOr_false_of_stack mM2))
  have c5 := c3.stackOnly f ((memStackOr_false_of_stack mI1).trans_same (memStackOr_false_of_stack mI2))
  obtain ⟨t1, rt1, spt1, ct1⟩ := ctx_set_PortfolioHeader_totalMm f c5 37
  obtain ⟨t2, rt2, spt2, ct2⟩ := ctx_set_PortfolioHeader_totalIm f ct1 73
  obtain ⟨t3, rt3, spt3, ct3⟩ := ctx_set_Leg_cachedMm f ct2 37
  obtain ⟨t4, rt4, spt4, ct4⟩ := ctx_set_Leg_cachedIm f ct3 73
  obtain ⟨t5, rt5, spt5, ct5⟩ := ctx_set_Leg_lastRefreshSlot f ct4 100
  obtain ⟨t6, rt6, spt6, ct6⟩ := ctx_set_Leg_bankruptMark f ct5 0
  obtain ⟨t7, rt7, spt7, ct7⟩ := ctx_set_Leg_postOracle f ct6 1
  obtain ⟨t8, rt8, spt8, ct8⟩ := ctx_set_Leg_lockedMm f ct7 37
  obtain ⟨t9, rt9, spt9, ct9⟩ := subTotLock f ct8 12 (show (12 : UInt64).toNat ≤ (49 : UInt64).toNat from by decide)
  have hFitCap : cap.toNat + (12 : UInt64).toNat < 2 ^ 64 := by
    rcases hCap with rfl | rfl
    · decide
    · decide
  obtain ⟨t, rt10, spt10, ct10⟩ := addPflCap f ct9 12 hFitCap
  have hEff : activeEffQty true 600000 600000 1000000 s0b = .ok 360000 s1 := by
    unfold activeEffQty effQtyCeil
    exact hE
  have hMm : computeMarginWithAdlFloor 360000 600000 1000000 1000 1000 10 s1 = .ok 37 s3 := by
    unfold computeMarginWithAdlFloor computeMarginReq
    simp only [show ((360000 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (bind_step hM1 hM2) (bind_step (checkedAdd64_succeeds 36 1 s3 (by decide)) rfl)
  have hIm : computeMarginWithAdlFloor 360000 600000 1000000 1000 2000 10 s3 = .ok 73 s5 := by
    unfold computeMarginWithAdlFloor computeMarginReq
    simp only [show ((360000 : UInt64) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact bind_step (bind_step hI1 hI2) (bind_step (checkedAdd64_succeeds 72 1 s5 (by decide)) rfl)
  have hSync : syncLegMargins m p 0 100 s0b = .ok () t := by
    unfold syncLegMargins
    refine bind_step (fieldRun Leg.cachedMm c0b.rl) (bind_step (fieldRun Leg.cachedIm c0b.rl)
      (bind_step (fieldRun Leg.side c0b.rl) (bind_step (fieldRun Leg.rawBasis c0b.rl)
      (bind_step (fieldRun Market.oiLong c0b.rm (action := loadU64 _ _))
      (bind_step (fieldRun Market.rawBasisLong c0b.rm (action := loadU64 _ _))
      (bind_step hEff (bind_step (fieldRun Market.markPrice c1.rm) (bind_step (fieldRun Market.minMm c1.rm)
      (bind_step (fieldRun Market.mmBps c1.rm) (bind_step hMm
      (bind_step (fieldRun Market.imBps c3.rm) (bind_step hIm
      (bind_step (fieldRun PortfolioHeader.totalMm c5.rh) (bind_step (fieldRun PortfolioHeader.totalIm c5.rh)
      (bind_step (by
        simp only [wA1Post, wAL1Post, show ((49 : UInt64) >= 49) from by decide, ↓reduceIte,
          show (49 - 49 : UInt64) = 0 from rfl]
        exact checkedAdd64_succeeds 0 37 s5 (by decide))
      (bind_step (by
        simp only [wA1Post, wAL1Post, show ((97 : UInt64) >= 97) from by decide, ↓reduceIte,
          show (97 - 97 : UInt64) = 0 from rfl]
        exact checkedAdd64_succeeds 0 73 s5 (by decide))
      (bind_step rt1 (bind_step rt2 (bind_step rt3 (bind_step rt4 (bind_step rt5 (bind_step rt6
      (bind_step (fieldRun Market.lastOracleSlot ct6.rm) (bind_step rt7
      (bind_step (fieldRun Leg.lockedMm ct7.rl)
      (bind_step rt8 (bind_step rt9 (bind_step rt10 rfl))))))))))))))))))))))))))))
  have hRun : settleAndRefreshLeg d m p 0 100 false s0 = .ok 0 t := by
    unfold settleAndRefreshLeg
    refine bind_step (fieldRun Leg.side c.rl) (bind_step (fieldRun Leg.rawBasis c.rl)
      (bind_step (fieldRun Leg.posPnl c.rl) ?_))
    simp only [wAL1Post]
    refine bind_step (fieldRun Market.kLong c.rm (action := loadU64 _ _))
      (bind_step (fieldRun Leg.entryK c.rl) ?_)
    simp only [wM2Post, wM2Settle, wM1Val, bumped, wAL1Post]
    exact bind_step r0a (bind_step (by
      unfold realizeWinnerPnl
      rfl) (bind_step r0b (bind_step hSync rfl)))
  have hEqH : PortfolioHeader.read t p =
      { wA1Post with capital := cap + 12, totalLockedMm := 37, totalMm := 37, totalIm := 73 } := by
    rw [ct10.rh]
    rcases hCap with rfl | rfl
    · decide
    · decide
  have hEqL : Leg.read t (legPtrAt p 0) =
      { wAL1Post with cachedMm := 37, cachedIm := 73, lockedMm := 37 } := by
    rw [ct10.rl]
    decide
  have hSt : StackStep s0 t 56 := by
    have h1 := ((StackStep.of_sp_eq 0 (sp0b.trans sp0a)).trans
      ((stE.trans ((stM1.trans stM2).trans (stI1.trans stI2))).trans
      (StackStep.of_sp_eq 0 (spt10.trans (spt9.trans (spt8.trans (spt7.trans (spt6.trans
        (spt5.trans (spt4.trans (spt3.trans (spt2.trans spt1))))))))))))
    exact h1.mono (by omega)
  exact ⟨t, hRun, ⟨ct10.rd, ct10.rm, hEqH, hEqL, ct10.w⟩, hSt⟩

private theorem ba_get!_of_lt {ba : ByteArray} {i : Nat} (h : i < ba.size) : ba.get! i = ba[i] := by
  change ba.data[i]! = ba.data[i]
  exact getElem!_pos ba.data i h

private theorem sliceBytes_congr (a b : ByteArray) (off n : Nat)
    (h : ∀ k, k < n → a.get! (off + k) = b.get! (off + k)) :
    sliceBytes a off n = sliceBytes b off n := by
  unfold sliceBytes
  congr 1
  apply Array.ext'
  simp only [Array.toList_ofFn]
  apply List.ext_getElem
  · simp
  · intro k hk _
    simp only [List.getElem_ofFn]
    exact h k (by simpa using hk)

theorem zeroAliceCap_read {a : ChainAcct} (hsz : a.data.size = portfolioLayout.totalSize.toNat)
    (hh : PortfolioHeader.readBytes a.data = wA1Post)
    (hl0 : portfolioLayout.readSlotBytes a.data 0 = wAL1Post)
    (hlo : ∀ j : Nat, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes a.data j = default) :
    (zeroAliceCap a).owner = a.owner ∧
    (zeroAliceCap a).data.size = portfolioLayout.totalSize.toNat ∧
    PortfolioHeader.readBytes (zeroAliceCap a).data = { wA1Post with capital := 0 } ∧
    portfolioLayout.readSlotBytes (zeroAliceCap a).data 0 = wAL1Post ∧
    (∀ j : Nat, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes (zeroAliceCap a).data j = default) := by
  have h976 : a.data.size = 976 := hsz.trans (by decide)
  have hSz : (zeroAliceCap a).data.size = 976 := by
    unfold zeroAliceCap
    simp only [ByteArray.size_append, ByteArray.size_extract, h976, show (wWord 0).size = 8 from rfl]
    omega
  have hPre : (a.data.extract 0 88).size = 88 := by
    simp only [ByteArray.size_extract, h976]
    omega
  have hMid : (a.data.extract 0 88 ++ wWord 0).size = 96 := by
    simp only [ByteArray.size_append, hPre, show (wWord 0).size = 8 from rfl]
  have hByte (i : Nat) (hi : i < 88 ∨ (96 ≤ i ∧ i < 976)) :
      (zeroAliceCap a).data.get! i = a.data.get! i := by
    rw [ba_get!_of_lt (by omega : i < (zeroAliceCap a).data.size),
      ba_get!_of_lt (by omega : i < a.data.size)]
    unfold zeroAliceCap
    rcases hi with hLt | ⟨hGe, hLt⟩
    · have h1 : i < (a.data.extract 0 88 ++ wWord 0).size := by omega
      have h2 : i < (a.data.extract 0 88).size := by omega
      rw [ByteArray.getElem_append_left h1, ByteArray.getElem_append_left h2, ByteArray.getElem_extract]
      simp only [Nat.zero_add]
    · have h1 : (a.data.extract 0 88 ++ wWord 0).size ≤ i := by omega
      rw [ByteArray.getElem_append_right h1, ByteArray.getElem_extract]
      simp only [hMid, show 96 + (i - 96) = i by omega]
  have hCapByte (k : Nat) (hk : k < 8) : (zeroAliceCap a).data.get! (88 + k) = 0 := by
    rw [ba_get!_of_lt (by omega : 88 + k < (zeroAliceCap a).data.size)]
    unfold zeroAliceCap
    have h1 : 88 + k < (a.data.extract 0 88 ++ wWord 0).size := by omega
    have h2 : (a.data.extract 0 88).size ≤ 88 + k := by omega
    rw [ByteArray.getElem_append_left h1, ByteArray.getElem_append_right h2]
    simp only [hPre, show 88 + k - 88 = k by omega]
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  have hU8 {off : Nat} (ho : off < 88 ∨ (96 ≤ off ∧ off < 976)) :
      byteArrayRead (zeroAliceCap a).data off = byteArrayRead a.data off := by
    unfold byteArrayRead
    rw [dite_eq_left (by omega : off < (zeroAliceCap a).data.size),
      dite_eq_left (by omega : off < a.data.size),
      ← ba_get!_of_lt (by omega : off < (zeroAliceCap a).data.size),
      ← ba_get!_of_lt (by omega : off < a.data.size)]
    exact hByte off ho
  have hU32 {off : Nat} (ho : off + 4 ≤ 88 ∨ (96 ≤ off ∧ off + 4 ≤ 976)) :
      byteArrayReadU32 (zeroAliceCap a).data off = byteArrayReadU32 a.data off := by
    unfold byteArrayReadU32
    rw [hU8 (by omega), hU8 (by omega), hU8 (by omega), hU8 (by omega)]
  have hU64 {off : Nat} (ho : off + 8 ≤ 88 ∨ (96 ≤ off ∧ off + 8 ≤ 976)) :
      byteArrayReadU64 (zeroAliceCap a).data off = byteArrayReadU64 a.data off := by
    unfold byteArrayReadU64
    rw [hU32 (by omega), hU32 (by omega)]
  have hPk {off : Nat} (ho : off + 32 ≤ 88 ∨ (96 ≤ off ∧ off + 32 ≤ 976)) :
      byteArrayReadPubkey (zeroAliceCap a).data off = byteArrayReadPubkey a.data off := by
    unfold byteArrayReadPubkey
    rw [hU64 (by omega), hU64 (by omega), hU64 (by omega), hU64 (by omega)]
  have hCapR (k : Nat) (hk : k < 8) : byteArrayRead (zeroAliceCap a).data (88 + k) = 0 := by
    unfold byteArrayRead
    rw [dite_eq_left (by omega : 88 + k < (zeroAliceCap a).data.size),
      ← ba_get!_of_lt (by omega : 88 + k < (zeroAliceCap a).data.size)]
    exact hCapByte k hk
  have hCapU32 (d : Nat) (hd : d + 4 ≤ 8) : byteArrayReadU32 (zeroAliceCap a).data (88 + d) = 0 := by
    unfold byteArrayReadU32
    rw [hCapR d (by omega), show 88 + d + 1 = 88 + (d + 1) by omega, hCapR (d + 1) (by omega),
      show 88 + d + 2 = 88 + (d + 2) by omega, hCapR (d + 2) (by omega),
      show 88 + d + 3 = 88 + (d + 3) by omega, hCapR (d + 3) (by omega)]
    rfl
  have hCap0 : byteArrayReadU64 (zeroAliceCap a).data 88 = 0 := by
    unfold byteArrayReadU64
    rw [show (88 : Nat) = 88 + 0 from rfl, hCapU32 0 (by omega),
      show (88 + 0) + 4 = 88 + 4 from rfl, hCapU32 4 (by omega)]
    rfl
  have hHdrEq : PortfolioHeader.readBytes (zeroAliceCap a).data = { wA1Post with capital := 0 } := by
    rw [← hh]
    unfold PortfolioHeader.readBytes
    simp only [PortfolioHeader.magicOff, PortfolioHeader.legCountOff, PortfolioHeader.portfolioIdOff,
      PortfolioHeader.totalLockedMmOff, PortfolioHeader.dexOff, PortfolioHeader.ownerOff,
      PortfolioHeader.capitalOff, PortfolioHeader.totalMmOff, PortfolioHeader.totalImOff,
      PortfolioHeader.matcherCtxOff, UInt64.toNat_ofNat]
    rw [hU32 (by omega), hU8 (by omega), hU64 (by omega), hU64 (by omega), hPk (by omega),
      hPk (by omega), hCap0, hU64 (by omega), hU64 (by omega), hPk (by omega)]
  have hLegEq (j : Nat) (hj : j < 8) :
      portfolioLayout.readSlotBytes (zeroAliceCap a).data j = portfolioLayout.readSlotBytes a.data j := by
    have hOff : portfolioLayout.slotOffNat j = 144 + j * 104 := rfl
    have hLs : Leg.size.toNat = 104 := rfl
    exact congrArg portfolioLayout.elem.readBytes
      (sliceBytes_congr (zeroAliceCap a).data a.data (portfolioLayout.slotOffNat j) Leg.size.toNat
        fun k hk => hByte (portfolioLayout.slotOffNat j + k) (by omega))
  exact ⟨rfl, hSz.trans (by decide), hHdrEq, (hLegEq 0 (by omega)).trans hl0,
    fun j hj hne => (hLegEq j hj).trans (hlo j hj hne)⟩

end Percolator.Verify.TypedLiqSameMktWitnessTx3Prep

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx3Prep."
