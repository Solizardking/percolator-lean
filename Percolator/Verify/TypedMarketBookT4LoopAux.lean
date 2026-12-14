import Percolator.Verify.TypedMarketBookT3
import Percolator.Verify.TypedPoolBucketT4Loop

/-! Multi-market settlement loop `MultiMktBookRel` induction for Op 23 (`tradeWithMatcher`). -/

namespace Percolator.Verify.TypedMarketBookT4LoopAux

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.ChainLegSum LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedChainComposition TypedTradeWire3 TypedMarketSumsT1 TypedMarketSumsT3
open TypedMarketSumsT4 TypedChainSums TypedMarketSumsTransport TxCommitFrame Classical
open TypedMarketBookBase TypedMarketBookKernels1 TypedMarketBookTwoPfl TypedMarketBookTradeCore1
open TypedMarketBookTradeCore TypedMarketBookT3Commit TypedMarketBookT3

def rPoolSum {c metas signers ix progId}
    (b : TxSlotBundle c metas signers ix progId metas.length) (k : Nat) (s : SvmState) : Nat :=
  ((List.range k).map fun j => (Market.read s (b.dataPtr (6 + j))).realizedPool.toNat).sum

theorem rPoolSum_update {c metas signers ix progId}
    (b : TxSlotBundle c metas signers ix progId metas.length) {k i : Nat} (hi : i < k) {s t : SvmState}
    (same : ∀ j, j < k → j ≠ i → Market.read t (b.dataPtr (6 + j)) = Market.read s (b.dataPtr (6 + j))) :
    rPoolSum b k t + (Market.read s (b.dataPtr (6 + i))).realizedPool.toNat =
      rPoolSum b k s + (Market.read t (b.dataPtr (6 + i))).realizedPool.toNat := by
  have upd := sumListMap_update_nodup (fun j => (Market.read s (b.dataPtr (6 + j))).realizedPool.toNat)
    (List.range k) i (Market.read t (b.dataPtr (6 + i))).realizedPool.toNat List.nodup_range (List.mem_range.mpr hi)
  have eq := sumListMap_congr (fun j => (Market.read t (b.dataPtr (6 + j))).realizedPool.toNat)
    (fun j => if j = i then (Market.read t (b.dataPtr (6 + i))).realizedPool.toNat
      else (Market.read s (b.dataPtr (6 + j))).realizedPool.toNat) (List.range k) fun j hj => by
      by_cases e : j = i
      · simp only [e, ite_true]
      · simp only [e, ite_false, same j (List.mem_range.mp hj) e]
  unfold rPoolSum
  rw [TypedMarketBookTransport3.sumListMap_eq_list_sum, TypedMarketBookTransport3.sumListMap_eq_list_sum] at upd eq
  omega

structure MultiMktBookRel {c metas signers ix progId}
    (b : TxSlotBundle c metas signers ix progId metas.length) (k : Nat) (hMLen : 6 + k ≤ metas.length)
    (s t : SvmState) : Prop where
  res : (Dex.read t (b.dataPtr 0)).totalResidual.toNat + rPoolSum b k s =
    (Dex.read s (b.dataPtr 0)).totalResidual.toNat + rPoolSum b k t
  nextId : (Dex.read t (b.dataPtr 0)).nextMarketId = (Dex.read s (b.dataPtr 0)).nextMarketId
  mid : ∀ j, j < k → (Market.read t (b.dataPtr (6 + j))).marketId = (Market.read s (b.dataPtr (6 + j))).marketId
  resInv : ∀ j, j < k → ResolvedMktInv (Market.read s (b.dataPtr (6 + j))) →
    ResolvedMktInv (Market.read t (b.dataPtr (6 + j)))
  wf1 : SvmPflWf s (b.dataPtr 1) → SvmPflWf t (b.dataPtr 1)
  wf2 : SvmPflWf s (b.dataPtr 3) → SvmPflWf t (b.dataPtr 3)
  slot1 : ∀ u : UInt64, u.toNat < 8 →
    Leg.read t (legPtrAt (b.dataPtr 1) u) = Leg.read s (legPtrAt (b.dataPtr 1) u) ∨
    (Leg.read t (legPtrAt (b.dataPtr 1) u)).active = 0 ∨
    ∃ j, ∃ hj : j < k, (Leg.read t (legPtrAt (b.dataPtr 1) u)).market = b.key ⟨6 + j, by omega⟩ ∧
      (Leg.read t (legPtrAt (b.dataPtr 1) u)).marketId = (Market.read s (b.dataPtr (6 + j))).marketId
  slot2 : ∀ u : UInt64, u.toNat < 8 →
    Leg.read t (legPtrAt (b.dataPtr 3) u) = Leg.read s (legPtrAt (b.dataPtr 3) u) ∨
    (Leg.read t (legPtrAt (b.dataPtr 3) u)).active = 0 ∨
    ∃ j, ∃ hj : j < k, (Leg.read t (legPtrAt (b.dataPtr 3) u)).market = b.key ⟨6 + j, by omega⟩ ∧
      (Leg.read t (legPtrAt (b.dataPtr 3) u)).marketId = (Market.read s (b.dataPtr (6 + j))).marketId
  other1 : ∀ mk', (∀ j (hj : j < k), mk' ≠ b.key ⟨6 + j, by omega⟩) →
    svmPflLong t (b.dataPtr 1) mk' = svmPflLong s (b.dataPtr 1) mk' ∧
    svmPflShort t (b.dataPtr 1) mk' = svmPflShort s (b.dataPtr 1) mk' ∧
    svmPflActive t (b.dataPtr 1) mk' = svmPflActive s (b.dataPtr 1) mk' ∧
    svmPflPosPnl t (b.dataPtr 1) mk' = svmPflPosPnl s (b.dataPtr 1) mk'
  other2 : ∀ mk', (∀ j (hj : j < k), mk' ≠ b.key ⟨6 + j, by omega⟩) →
    svmPflLong t (b.dataPtr 3) mk' = svmPflLong s (b.dataPtr 3) mk' ∧
    svmPflShort t (b.dataPtr 3) mk' = svmPflShort s (b.dataPtr 3) mk' ∧
    svmPflActive t (b.dataPtr 3) mk' = svmPflActive s (b.dataPtr 3) mk' ∧
    svmPflPosPnl t (b.dataPtr 3) mk' = svmPflPosPnl s (b.dataPtr 3) mk'
  deltaL : SvmPflWf s (b.dataPtr 1) → SvmPflWf s (b.dataPtr 3) → ∀ j (hj : j < k),
    (Market.read t (b.dataPtr (6 + j))).rawBasisLong.toNat +
      svmPflLong s (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflLong s (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩) =
    (Market.read s (b.dataPtr (6 + j))).rawBasisLong.toNat +
      svmPflLong t (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflLong t (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩)
  deltaS : SvmPflWf s (b.dataPtr 1) → SvmPflWf s (b.dataPtr 3) → ∀ j (hj : j < k),
    (Market.read t (b.dataPtr (6 + j))).rawBasisShort.toNat +
      svmPflShort s (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflShort s (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩) =
    (Market.read s (b.dataPtr (6 + j))).rawBasisShort.toNat +
      svmPflShort t (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflShort t (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩)
  deltaA : SvmPflWf s (b.dataPtr 1) → SvmPflWf s (b.dataPtr 3) → ∀ j (hj : j < k),
    (Market.read t (b.dataPtr (6 + j))).activeLegs.toNat +
      svmPflActive s (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflActive s (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩) =
    (Market.read s (b.dataPtr (6 + j))).activeLegs.toNat +
      svmPflActive t (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflActive t (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩)
  deltaP : SvmPflWf s (b.dataPtr 1) → SvmPflWf s (b.dataPtr 3) → ∀ j (hj : j < k),
    (Market.read t (b.dataPtr (6 + j))).totalPosPnl.toNat +
      svmPflPosPnl s (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflPosPnl s (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩) =
    (Market.read s (b.dataPtr (6 + j))).totalPosPnl.toNat +
      svmPflPosPnl t (b.dataPtr 1) (b.key ⟨6 + j, by omega⟩) +
      svmPflPosPnl t (b.dataPtr 3) (b.key ⟨6 + j, by omega⟩)

theorem MultiMktBookRel.refl {c metas signers ix progId}
    (b : TxSlotBundle c metas signers ix progId metas.length) (k : Nat) (hMLen : 6 + k ≤ metas.length)
    (s : SvmState) : MultiMktBookRel b k hMLen s s :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => id, id, id, fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl,
    fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem MultiMktBookRel.trans {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {k : Nat} {hMLen : 6 + k ≤ metas.length}
    {s u t : SvmState} (a : MultiMktBookRel b k hMLen s u) (r : MultiMktBookRel b k hMLen u t) :
    MultiMktBookRel b k hMLen s t := by
  refine ⟨by
      have := a.res
      have := r.res
      omega, r.nextId.trans a.nextId,
    fun j hj => (r.mid j hj).trans (a.mid j hj),
    fun j hj h => r.resInv j hj (a.resInv j hj h),
    fun h => r.wf1 (a.wf1 h), fun h => r.wf2 (a.wf2 h),
    fun u0 hu => ?_, fun u0 hu => ?_,
    fun mk' hne => ?_, fun mk' hne => ?_,
    fun w1 w2 j hj => ?_, fun w1 w2 j hj => ?_, fun w1 w2 j hj => ?_, fun w1 w2 j hj => ?_⟩
  · rcases r.slot1 u0 hu with heq | h0 | ⟨j, hj, hm, hi⟩
    · rcases a.slot1 u0 hu with ha | ha0 | ⟨j, hj, hm, hi⟩
      · exact Or.inl (heq.trans ha)
      · exact Or.inr (Or.inl (by rw [heq, ha0]))
      · exact Or.inr (Or.inr ⟨j, hj, by rw [heq, hm], by rw [heq, hi]⟩)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨j, hj, hm, hi.trans (a.mid j hj)⟩)
  · rcases r.slot2 u0 hu with heq | h0 | ⟨j, hj, hm, hi⟩
    · rcases a.slot2 u0 hu with ha | ha0 | ⟨j, hj, hm, hi⟩
      · exact Or.inl (heq.trans ha)
      · exact Or.inr (Or.inl (by rw [heq, ha0]))
      · exact Or.inr (Or.inr ⟨j, hj, by rw [heq, hm], by rw [heq, hi]⟩)
    · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr ⟨j, hj, hm, hi.trans (a.mid j hj)⟩)
  · have x := a.other1 mk' hne
    have y := r.other1 mk' hne
    exact ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.trans x.2.2.2⟩
  · have x := a.other2 mk' hne
    have y := r.other2 mk' hne
    exact ⟨y.1.trans x.1, y.2.1.trans x.2.1, y.2.2.1.trans x.2.2.1, y.2.2.2.trans x.2.2.2⟩
  · have h1 := a.deltaL w1 w2 j hj
    have h2 := r.deltaL (a.wf1 w1) (a.wf2 w2) j hj
    omega
  · have h1 := a.deltaS w1 w2 j hj
    have h2 := r.deltaS (a.wf1 w1) (a.wf2 w2) j hj
    omega
  · have h1 := a.deltaA w1 w2 j hj
    have h2 := r.deltaA (a.wf1 w1) (a.wf2 w2) j hj
    omega
  · have h1 := a.deltaP w1 w2 j hj
    have h2 := r.deltaP (a.wf1 w1) (a.wf2 w2) j hj
    omega

theorem MultiMktBookRel.of_step {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {k i : Nat} {hMLen : 6 + k ≤ metas.length}
    (hi : i < k) {s t : SvmState}
    (R : TwoPflBookRel (b.dataPtr 0) (b.dataPtr (6 + i)) (b.dataPtr 1) (b.dataPtr 3)
      (b.key ⟨6 + i, by omega⟩) s t)
    (hNR : (Market.read s (b.dataPtr (6 + i))).status ≠ STATUS_RESOLVED)
    (other : ∀ j, j < k → j ≠ i → Market.read t (b.dataPtr (6 + j)) = Market.read s (b.dataPtr (6 + j)))
    (keyNe : ∀ j (hj : j < k), j ≠ i → b.key ⟨6 + j, by omega⟩ ≠ b.key ⟨6 + i, by omega⟩) :
    MultiMktBookRel b k hMLen s t := by
  have hUpd := rPoolSum_update b hi other
  have hRes := R.res
  unfold ResidualDelta at hRes
  refine ⟨by omega, R.nextId, fun j hj => by
      by_cases e : j = i
      · subst e
        exact R.mid
      · exact congrArg Market.marketId (other j hj e),
    fun j hj hInv => by
      by_cases e : j = i
      · subst e
        exact fun hSt => absurd hSt (R.notRes hNR)
      · rw [other j hj e]
        exact hInv,
    R.wf1, R.wf2,
    fun u hu => (R.slot1 u hu).imp id fun h => h.imp id fun ⟨hm, hid⟩ => ⟨i, hi, hm, hid⟩,
    fun u hu => (R.slot2 u hu).imp id fun h => h.imp id fun ⟨hm, hid⟩ => ⟨i, hi, hm, hid⟩,
    fun mk' hne => R.other1 mk' (hne i hi),
    fun mk' hne => R.other2 mk' (hne i hi),
    fun w1 w2 j hj => ?_, fun w1 w2 j hj => ?_, fun w1 w2 j hj => ?_, fun w1 w2 j hj => ?_⟩
  all_goals
    by_cases e : j = i
    · subst e
      first | exact R.deltaL w1 w2 | exact R.deltaS w1 w2 | exact R.deltaA w1 w2 | exact R.deltaP w1 w2
    · have o1 := R.other1 (b.key ⟨6 + j, by omega⟩) (keyNe j hj e)
      have o2 := R.other2 (b.key ⟨6 + j, by omega⟩) (keyNe j hj e)
      first
        | rw [other j hj e, o1.1, o2.1]
        | rw [other j hj e, o1.2.1, o2.2.1]
        | rw [other j hj e, o1.2.2.1, o2.2.2.1]
        | rw [other j hj e, o1.2.2.2, o2.2.2.2]

theorem mktKeyOk_slot {c metas signers ix progId n}
    {b : TxSlotBundle c metas signers ix progId n} {iD iM iL iR : Fin n} {s : SvmState}
    (dex : Owned b iD Dex.size MAGIC_DEX) (mkt : Owned b iM Market.size MAGIC_MARKET)
    (left : Owned b iL PflOff.size MAGIC_PORTFOLIO) (right : Owned b iR PflOff.size MAGIC_PORTFOLIO)
    (hRd : readPubkey s (AccountView.keyPtr (b.slotPtr iM.val)) = b.key iM) :
    MktKeyOk (b.dataPtr iD.val) (b.dataPtr iM.val) (b.dataPtr iL.val) (b.dataPtr iR.val)
      (AccountView.keyPtr (b.slotPtr iM.val)) (b.key iM) s :=
  ⟨b.keyPtr_spanValid mkt.nd, keyPtr_disj_data mkt.nd dex.nd dex.fits,
    keyPtr_disj_data mkt.nd mkt.nd mkt.fits, keyPtr_disj_data mkt.nd left.nd left.fits,
    keyPtr_disj_data mkt.nd right.nd right.fits, hRd⟩

theorem keyPtr_pres_dirty {c metas signers ix progId}
    {b : TxSlotBundle c metas signers ix progId metas.length} {bound idx : Nat} {s t : SvmState}
    {slots : List Nat} {j : Fin metas.length} (hEqSlot : j.val = idx) (hBound : bound ≤ STACK_MEM_HI.toNat)
    (hMem : MemBelowBoundOr bound s t (b.inDirtyDataSlots slots))
    (hNd : b.nonDup j = true) (hNot : j.val ∉ slots)
    (hRd : readPubkey s (AccountView.keyPtr (b.slotPtr idx)) = b.key j) :
    readPubkey t (AccountView.keyPtr (b.slotPtr idx)) = b.key j := by
  subst hEqSlot
  have hVal := b.keyPtr_spanValid hNd
  have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
  have hEq : readPubkey t (AccountView.keyPtr (b.slotPtr j.val)) =
      readPubkey s (AccountView.keyPtr (b.slotPtr j.val)) := by
    refine readPubkey_eq_of_memEqRange (Nat.le_of_lt hVal.2) fun x hx => ?_
    have hTotStack := hMem.to_memStackOr hBound
    refine hTotStack x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans hVal.1 hx.1), fun hHit => ?_⟩)
    obtain ⟨r, hrMem, hrNd, hrIn⟩ := hHit
    have hneR : r ≠ j := fun h => hNot (h ▸ hrMem)
    have hI := b.slot_info hNd
    have hR := b.slot_info hrNd
    have hKI := keyPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    have hDR : (b.dataPtr r.val).toNat = (b.slotPtr r.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr r.val) (by omega)
    rcases serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
        (Nat.lt_of_lt_of_le j.isLt b.hLen) (Nat.lt_of_lt_of_le r.isLt b.hLen)
        (fun he => hneR (Fin.ext he.symm)) (b.hNonDup j hNd) (b.hNonDup r hrNd) with h | h
    · change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr r.val).toNat at h
      simp only [inSpan, UInt64.reduceToNat] at hx
      unfold inSpanNat at hrIn
      omega
    · change (b.slotPtr r.val).toNat + 88 + (b.acct r).data.size +
        ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr j.val).toNat at h
      simp only [inSpan, UInt64.reduceToNat] at hx
      unfold inSpanNat at hrIn
      omega
  exact hEq.trans hRd


end Percolator.Verify.TypedMarketBookT4LoopAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT4LoopAux."
