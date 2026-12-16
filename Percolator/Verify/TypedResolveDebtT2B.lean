import Percolator.Verify.TypedResolveDebtT2A
import LeanSVM.Verify.Hygiene

/-!
# Liquidation Mode-1 Takeover Phase (`mode1Rest`, Issue #158)

Proves `mode1_debt`: `mode1Rest` preserves `MktDebtOk` with exact takeover `slotSatExcess`,
preserves `LegWellFormed` for both victim and takeover portfolios, and preserves all
other markets' `svmPflLegs` sums.
-/

namespace Percolator.Verify.TypedResolveDebtT2B

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt
open TypedTradeWire1 TypedTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId
open TypedKernelInvPfl
open TypedResolveDebtBase TypedResolveDebtKernelsA TypedResolveDebtLegOps
open TypedResolveDebtLegKernels TypedResolveDebtDmp
open TypedResolveDebtRawDeltaA TypedResolveDebtRawDelta

private theorem kSide_eq_of_toNat {M : Market} {L : Leg} {sd : UInt8}
    (hSd : sd = SIDE_LONG ∨ sd = SIDE_SHORT)
    (h : L.entryK.toNat = TypedChainComposition.kSideOf M sd) :
    L.entryK = Percolator.Core.Kernels.Specs.kSideOf M sd := by
  apply UInt64.toNat_inj.mp
  rw [h]
  rcases hSd with rfl | rfl
  · simp [TypedChainComposition.kSideOf, Percolator.Core.Kernels.Specs.kSideOf]
  · simp [TypedChainComposition.kSideOf, Percolator.Core.Kernels.Specs.kSideOf,
      show (SIDE_SHORT == SIDE_LONG) = false by decide]

private theorem svm_eq_of_legs {mk : Pubkey} {p : Ptr} {s1 s2 : SvmState}
    (h : ∀ j : UInt64, j.toNat < 8 → Leg.read s2 (legPtrAt p j) = Leg.read s1 (legPtrAt p j)) :
    svmPflLegs mk s2 p = svmPflLegs mk s1 p := by
  unfold svmPflLegs
  exact congrArg (List.filter _) (List.map_congr_left fun j hj =>
    h (UInt64.ofNat j) (by
      have hj8 : j < 8 := List.mem_range.mp hj
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj8))

private theorem perm_swap_app {α : Type} (a b c : List α) : (a ++ b ++ c).Perm (b ++ (a ++ c)) := by
  simpa only [List.append_assoc] using (List.perm_append_comm (l₁ := a) (l₂ := b)).append_right c

private theorem mktDebtOk_with_activeLegs {M : Market} {a : UInt64} {legs : List Leg} {u : Nat}
    (ok : MktDebtOk M legs u) : MktDebtOk { M with activeLegs := a } legs u := ok

/-- `mode1Rest` preserves `MktDebtOk` with exact takeover `slotSatExcess`. -/
theorem mode1_debt {pid mk : Pubkey} {db : AccountDb} {dex mkt victim takeover : AccountView}
    (pf : PFrame dex.dataPtr mkt.dataPtr victim.dataPtr) {i : UInt64} (hi : i.toNat < 8)
    (tf : TakerFrameU dex.dataPtr mkt.dataPtr victim.dataPtr takeover.dataPtr mkt.keyPtr)
    {side : UInt8} {raw cur mid fresh oi : UInt64} {s t : SvmState} (room : StackRoom s 456)
    {mA pA : ChainAcct} {ext : List Leg} {u : Nat}
    (hAct : (Leg.read s (legPtrAt victim.dataPtr i)).active ≠ 0)
    (hMk : (Leg.read s (legPtrAt victim.dataPtr i)).market = mk)
    (hSideEq : (Leg.read s (legPtrAt victim.dataPtr i)).side = side)
    (hSide : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hPos : 0 < raw.toNat)
    (hLe : raw.toNat ≤ (Leg.read s (legPtrAt victim.dataPtr i)).rawBasis.toNat)
    (hSettled : (Leg.read s (legPtrAt victim.dataPtr i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s mkt.dataPtr) side)
    (hMktKey : readPubkey s mkt.keyPtr = mk)
    (hMktAlive : ∃ m0, db.accts mk = some m0 ∧ (IsMktAcct pid m0 ∨ IsRetiredAcct pid m0))
    (hMid : mid = (mktOf mA).marketId)
    (hKL : (Market.read s mkt.dataPtr).kLong = (mktOf mA).kLong)
    (hKS : (Market.read s mkt.dataPtr).kShort = (mktOf mA).kShort)
    (hQLegs : ∀ j < 8, Leg.read s (legPtrAt takeover.dataPtr (UInt64.ofNat j)) = legOf pA j)
    (h : mode1Rest dex mkt victim takeover side raw cur mid fresh i oi s = .ok () t)
    (ok : MktDebtOk (Market.read s mkt.dataPtr)
      (svmPflLegs mk s victim.dataPtr ++ svmPflLegs mk s takeover.dataPtr ++ ext) u)
    (hWfP : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read s (legPtrAt victim.dataPtr j)))
    (hWfQ : ∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read s (legPtrAt takeover.dataPtr j))) :
    MktDebtOk (Market.read t mkt.dataPtr)
      (svmPflLegs mk t victim.dataPtr ++ svmPflLegs mk t takeover.dataPtr ++ ext)
      (u + slotSatExcess mk mA pA) ∧
    (∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read t (legPtrAt victim.dataPtr j))) ∧
    (∀ j : UInt64, j.toNat < 8 → LegWellFormed pid db (Leg.read t (legPtrAt takeover.dataPtr j))) ∧
    (∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t victim.dataPtr) = sideRaw SIDE_LONG (svmPflLegs mk' s victim.dataPtr) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t victim.dataPtr) = sideRaw SIDE_SHORT (svmPflLegs mk' s victim.dataPtr) ∧
      unrealLong M' (svmPflLegs mk' t victim.dataPtr) = unrealLong M' (svmPflLegs mk' s victim.dataPtr) ∧
      unrealShort M' (svmPflLegs mk' t victim.dataPtr) = unrealShort M' (svmPflLegs mk' s victim.dataPtr)) ∧
    (∀ mk' M', mk' ≠ mk →
      sideRaw SIDE_LONG (svmPflLegs mk' t takeover.dataPtr) = sideRaw SIDE_LONG (svmPflLegs mk' s takeover.dataPtr) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' t takeover.dataPtr) = sideRaw SIDE_SHORT (svmPflLegs mk' s takeover.dataPtr) ∧
      unrealLong M' (svmPflLegs mk' t takeover.dataPtr) = unrealLong M' (svmPflLegs mk' s takeover.dataPtr) ∧
      unrealShort M' (svmPflLegs mk' t takeover.dataPtr) = unrealShort M' (svmPflLegs mk' s takeover.dataPtr)) := by
  let p := victim.dataPtr
  let q := takeover.dataPtr
  let m := mkt.dataPtr
  obtain ⟨j, s4, find, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok h).2
  obtain ⟨hj, hM4, hActQ4, hOthQ4, hNewQ4, hSumsQ4⟩ :=
    findOrAllocLegSlot_debt tf.pf tf.keyDisj tf.keyNW find
  obtain ⟨hMkQ4, hSatQ4⟩ :=
    findOrAllocLegSlot_satExcess tf.pf tf.keyDisj tf.keyNW hQLegs hMid hKL hKS find
  rw [hMktKey] at hMkQ4 hSatQ4
  obtain ⟨_, _, _, _, hW4⟩ := findOrAllocLegSlot_preserves_lockedMm tf.pf tf.keyDisj tf.keyNW s s4 find
  obtain ⟨_, hA4, _, _, _, _, sp4, _⟩ := TypedTradeWire3.findOrAllocLegSlot_pres tf.pf _ _ find
  have room4 := room.of_sp_eq sp4
  have hPLegs4 := (pfl_read_frame pf hW4 (pflFoot_disj pf tf.disj)).2
  have hWfQ4 : ∀ k : UInt64, k.toNat < 8 → LegWellFormed pid db (Leg.read s4 (legPtrAt q k)) := by
    intro k hk
    by_cases hkj : k = j
    · subst k
      rcases hNewQ4 with rfl | ⟨_, _, hMkN, _, hFlN, hRawN⟩
      · exact hWfQ j hj
      · exact ⟨Or.inr (Or.inr hFlN), ⟨fun _ => hRawN, fun _ => hFlN⟩,
          fun _ => (hMktKey ▸ hMkN) ▸ hMktAlive⟩
    · rw [hOthQ4 k hk hkj]
      exact hWfQ k hk
  have ok4 : MktDebtOk (Market.read s4 m) (svmPflLegs mk s4 q ++ (svmPflLegs mk s4 p ++ ext)) u := by
    have okSwap := mktDebtOk_perm (perm_swap_app _ _ _) ok
    rw [hM4, svm_eq_of_legs hPLegs4]
    apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ okSwap
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSumsQ4 mk (Market.read s m)).1
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (· + _) (hSumsQ4 mk (Market.read s m)).2.1
    · simp only [unrealLong, sideUnreal_append]
      exact congrArg (· + _) (hSumsQ4 mk (Market.read s m)).2.2.1
    · simp only [unrealShort, sideUnreal_append]
      exact congrArg (· + _) (hSumsQ4 mk (Market.read s m)).2.2.2
  obtain ⟨hSideReq, h⟩ := SvmPeel.bind_require_ok (bind_loadU8_ok h)
  have hPreSide4 : (Leg.read s4 (legPtrAt q j)).side = SIDE_FLAT ∨
      (Leg.read s4 (legPtrAt q j)).side = side := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hSideReq
    exact hSideReq
  obtain ⟨_, s6, settle, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, hOk6, hMktPos6, _, hLegPos6, hSettled6, hOthQ6, hOtherQ6⟩ :=
    settle_svmPflLegs_step tf.pf hj (room4.mono (by omega)) hActQ4 hMkQ4 (hWfQ4 j hj).1 settle ok4
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hOk6
  have hSatEq6 : refreshSatExcess (Market.read s4 m) (Leg.read s4 (legPtrAt q j)) = slotSatExcess mk mA pA := by
    rw [hM4]
    exact hSatQ4
  rw [hSatEq6] at hOk6
  obtain ⟨cert6, step6, _⟩ := o13_settle_cert tf.pf hj (room4.mono (by omega)) hA4 settle
  have room6 := step6.room_after (need := 400) room4
  have hPLegs6 := (pfl_read_frame pf cert6.1 (pflFoot_disj pf tf.disj)).2
  have hWfQ6 : ∀ k : UInt64, k.toNat < 8 → LegWellFormed pid db (Leg.read s6 (legPtrAt q k)) := by
    intro k hk
    by_cases hkj : k = j
    · subst k
      have w0 := hWfQ4 j hj
      exact ⟨hLegPos6.2.2.2.1 ▸ w0.1,
        ⟨fun hf => hLegPos6.2.2.2.2 ▸ w0.2.1.mp (hLegPos6.2.2.2.1 ▸ hf),
         fun hz => hLegPos6.2.2.2.1 ▸ w0.2.1.mpr (hLegPos6.2.2.2.2 ▸ hz)⟩,
        fun ha => hLegPos6.2.1 ▸ w0.2.2 (hLegPos6.1 ▸ ha)⟩
    · rw [hOthQ6 k hk hkj]
      exact hWfQ4 k hk
  obtain ⟨_, s7, cr, h⟩ := (bind_ok_iff ..).mp h
  have hSetQ6 : (Leg.read s6 (legPtrAt q j)).side = side →
      (Leg.read s6 (legPtrAt q j)).entryK = Percolator.Core.Kernels.Specs.kSideOf (Market.read s6 m) side := by
    intro hSq
    have hNeFl : (Leg.read s6 (legPtrAt q j)).side ≠ SIDE_FLAT := by
      rw [hSq]
      rcases hSide with rfl | rfl
      all_goals decide
    have hRawPos : 0 < (Leg.read s6 (legPtrAt q j)).rawBasis.toNat := by
      have hNe0 : (Leg.read s6 (legPtrAt q j)).rawBasis ≠ 0 := fun hz => hNeFl ((hWfQ6 j hj).2.1.mpr hz)
      have h0 : (Leg.read s6 (legPtrAt q j)).rawBasis.toNat ≠ 0 := fun hn => hNe0 (UInt64.toNat_inj.mp hn)
      omega
    exact kSide_eq_of_toNat hSide (hSq ▸ hSettled6 hNeFl hRawPos)
  obtain ⟨⟨a7, hM7⟩, _, _, _, _, hCRL7, hCRS7, hCUL7, hCUS7, hCOth7, hCWf7⟩ :=
    creditLegRaw_svmDelta (pid := pid) (mk := mk) (db := db) tf.pf hj side raw cur (room6.mono (by omega)) hPos
      (hLegPos6.1 ▸ hActQ4) (hLegPos6.2.1 ▸ hMkQ4) hSide (hLegPos6.2.2.2.1 ▸ hPreSide4)
      (hWfQ6 j hj).2.1.mp hSetQ6 cr
  have hWfQ7 := hCWf7 hWfQ6
  have hW7 := (creditLegRaw_preserves_inv tf.pf hj s6 s7 (room6.mono (by omega)) cr).2.2.2
  have hPLegs7 := (pfl_read_frame pf hW7 (pflFoot_disj pf tf.disj)).2
  obtain ⟨_, _, _, _, _, _, step7, _⟩ := TypedTradeWire3.creditLegRaw_pres tf.pf hj side raw cur
    ((settleAndRefreshLeg_id tf.pf hj (room4.mono (by omega)) settle).2 ▸ hA4) (room6.mono (by omega)) cr
  have room7 := step7.room_after (need := 360) room6
  obtain ⟨_, s8, im, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨mem8, step8⟩ := requirePortfolioIm_stack _ _ _ (room7.mono (by omega)) im
  have hM8 : Market.read s8 m = Market.read s7 m := Market.read_eq_of_memStackOr pf.vm mem8 fun _ _ f => f
  have hPLegs8 := (pfl_read_frame pf mem8 fun _ _ f => f).2
  have hQLegs8 := (pfl_read_frame tf.pf mem8 fun _ _ f => f).2
  have hPLegAll : ∀ k : UInt64, k.toNat < 8 → Leg.read s8 (legPtrAt p k) = Leg.read s (legPtrAt p k) :=
    fun k hk => (hPLegs8 k hk).trans ((hPLegs7 k hk).trans ((hPLegs6 k hk).trans (hPLegs4 k hk)))
  obtain ⟨_, v, debit, free⟩ := (bind_ok_iff ..).mp h
  have hSetP8 : (Leg.read s8 (legPtrAt p i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read s8 m) (Leg.read s8 (legPtrAt p i)).side := by
    rw [hPLegAll i hi, hSideEq, hSettled, hM8, hM7]
    unfold Percolator.Core.Kernels.Specs.kSideOf
    dsimp only [m]
    dsimp only [MktPosFieldsEq] at hMktPos6
    rw [← hM4, ← hMktPos6.2.2.2.1, ← hMktPos6.2.2.2.2.1]
  obtain ⟨⟨aV, hMV⟩, hDRL, hDRS, hDUL, hDUS, hDOth, hDWf⟩ := debitLegRaw_svmDelta (pid := pid) (mk := mk) (db := db)
    pf hi raw cur (step8.room_after (room7.mono (by omega)))
    ((hPLegAll i hi).symm ▸ hLe) ((hPLegAll i hi).symm ▸ hAct)
    ((hPLegAll i hi).symm ▸ hMk) (by rw [hPLegAll i hi, hSideEq]
                                     exact hSide) hSetP8 debit
  have hW9 := (debitLegRaw_preserves_inv pf hi s8 v (step8.room_after (room7.mono (by omega))) debit).2.2.2
  have hQLegsV := (pfl_read_frame tf.pf hW9 (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))).2
  obtain ⟨hMF, hOthF, hLegF, hSumsF⟩ := freeLegIfEmpty_debt pf hi free
  have hWF := (o13_free_cert pf hi free).1
  have hQLegsT := (pfl_read_frame tf.pf hWF (pflFoot_disj tf.pf (spansDisjoint_symm tf.disj))).2
  have hWfV := hDWf (fun k hk => (hPLegAll k hk).symm ▸ hWfP k hk)
  have hOkV : MktDebtOk (Market.read v m) (svmPflLegs mk v p ++ svmPflLegs mk v q ++ ext)
      (u + slotSatExcess mk mA pA) := by
    have hOk6Swap := mktDebtOk_perm (perm_swap_app _ _ _).symm hOk6
    rw [← svm_eq_of_legs hPLegs6] at hOk6Swap
    have hEqP6 : svmPflLegs mk s6 p = svmPflLegs mk s8 p :=
      (svm_eq_of_legs hPLegs7).symm.trans (svm_eq_of_legs hPLegs8).symm
    have hEqQV : svmPflLegs mk v q = svmPflLegs mk s7 q :=
      (svm_eq_of_legs hQLegsV).trans (svm_eq_of_legs hQLegs8)
    have hMktSame : Market.read v m = { Market.read s6 m with activeLegs := aV } := by
      rw [hMV, hM8, hM7]
    have hRLV : sideRaw SIDE_LONG (svmPflLegs mk v p ++ svmPflLegs mk v q ++ ext) =
        sideRaw SIDE_LONG (svmPflLegs mk s6 p ++ svmPflLegs mk s6 q ++ ext) := by
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      rw [hEqQV, hEqP6]
      dsimp only [p, q] at hDRL hCRL7 ⊢
      rw [hPLegAll i hi, hSideEq] at hDRL
      unfold sideRaw PureChainInvariants.sumBy at hDRL hCRL7
      omega
    have hRSV : sideRaw SIDE_SHORT (svmPflLegs mk v p ++ svmPflLegs mk v q ++ ext) =
        sideRaw SIDE_SHORT (svmPflLegs mk s6 p ++ svmPflLegs mk s6 q ++ ext) := by
      simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      rw [hEqQV, hEqP6]
      dsimp only [p, q] at hDRS hCRS7 ⊢
      rw [hPLegAll i hi, hSideEq] at hDRS
      unfold sideRaw PureChainInvariants.sumBy at hDRS hCRS7
      omega
    have hDUL' : sideUnreal SIDE_LONG (Market.read s6 m).kLong.toNat (svmPflLegs mk v p) =
        sideUnreal SIDE_LONG (Market.read s6 m).kLong.toNat (svmPflLegs mk s8 p) := by
      have hKL8 : (Market.read s8 mkt.dataPtr).kLong = (Market.read s6 mkt.dataPtr).kLong := by
        rw [hM8, hM7]
      dsimp only [p, m]
      simpa only [unrealLong, hKL8] using hDUL
    have hDUS' : sideUnreal SIDE_SHORT (Market.read s6 m).kShort.toNat (svmPflLegs mk v p) =
        sideUnreal SIDE_SHORT (Market.read s6 m).kShort.toNat (svmPflLegs mk s8 p) := by
      have hKS8 : (Market.read s8 mkt.dataPtr).kShort = (Market.read s6 mkt.dataPtr).kShort := by
        rw [hM8, hM7]
      dsimp only [p, m]
      simpa only [unrealShort, hKS8] using hDUS
    have hULV : unrealLong (Market.read s6 m) (svmPflLegs mk v p ++ svmPflLegs mk v q ++ ext) =
        unrealLong (Market.read s6 m) (svmPflLegs mk s6 p ++ svmPflLegs mk s6 q ++ ext) := by
      simp only [unrealLong, sideUnreal_append, hEqQV, hEqP6]
      rw [hDUL', show sideUnreal SIDE_LONG (Market.read s6 m).kLong.toNat (svmPflLegs mk s7 q) =
        sideUnreal SIDE_LONG (Market.read s6 m).kLong.toNat (svmPflLegs mk s6 q) from hCUL7]
    have hUSV : unrealShort (Market.read s6 m) (svmPflLegs mk v p ++ svmPflLegs mk v q ++ ext) =
        unrealShort (Market.read s6 m) (svmPflLegs mk s6 p ++ svmPflLegs mk s6 q ++ ext) := by
      simp only [unrealShort, sideUnreal_append, hEqQV, hEqP6]
      rw [hDUS', show sideUnreal SIDE_SHORT (Market.read s6 m).kShort.toNat (svmPflLegs mk s7 q) =
        sideUnreal SIDE_SHORT (Market.read s6 m).kShort.toNat (svmPflLegs mk s6 q) from hCUS7]
    rw [hMktSame]
    exact mktDebtOk_with_activeLegs (a := aV) (mktDebtOk_of_same_sums hRLV hRSV hULV hUSV hOk6Swap)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hMF, svm_eq_of_legs hQLegsT]
    apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hOkV
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (fun x => x + _ + _) (hSumsF mk (Market.read v m)).1
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      exact congrArg (fun x => x + _ + _) (hSumsF mk (Market.read v m)).2.1
    · simp only [unrealLong, sideUnreal_append]
      exact congrArg (fun x => x + _ + _) (hSumsF mk (Market.read v m)).2.2.1
    · simp only [unrealShort, sideUnreal_append]
      exact congrArg (fun x => x + _ + _) (hSumsF mk (Market.read v m)).2.2.2
  · intro k hk
    by_cases hki : k = i
    · subst k
      rcases hLegF with hEq | ⟨hZ, _, _⟩
      · rw [hEq]
        exact hWfV i hi
      · rw [hZ]
        exact ⟨Or.inr (Or.inr rfl), ⟨fun _ => rfl, fun _ => rfl⟩, fun ha => absurd rfl ha⟩
    · rw [hOthF k hk hki]
      exact hWfV k hk
  · intro k hk
    rw [hQLegsT k hk, hQLegsV k hk, hQLegs8 k hk]
    exact hWfQ7 k hk
  · intro mk' M' hNe
    have h1 := hSumsF mk' M'
    have h2 := hDOth mk' M' hNe
    rw [svm_eq_of_legs hPLegAll] at h2
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  · intro mk' M' hNe
    rw [svm_eq_of_legs hQLegsT, svm_eq_of_legs hQLegsV, svm_eq_of_legs hQLegs8]
    have hC := hCOth7 mk' M' hNe
    rw [hOtherQ6 mk' hNe] at hC
    have h4 := hSumsQ4 mk' M'
    exact ⟨hC.1.trans h4.1, hC.2.1.trans h4.2.1, hC.2.2.1.trans h4.2.2.1, hC.2.2.2.trans h4.2.2.2⟩

#print axioms mode1_debt

end Percolator.Verify.TypedResolveDebtT2B

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtT2B."
