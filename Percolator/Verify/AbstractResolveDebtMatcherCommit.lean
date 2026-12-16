import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtMatcherFrame
/-!
# Op 23 (`tradeWithMatcher`): commit lifting (Issue #171)

Lifts the settle-loop debt output and the commit frame to `DebtChainInv` on the committed database
(step-free statement and proof of the former `AbstractResolveDebtT40`).
-/
namespace Percolator.Verify.AbstractResolveDebtMatcherCommit
open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxCommitAuto LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto
open Percolator
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition AbstractTradeWire3 AbstractMarketSumsT1 AbstractMarketSumsT3
open AbstractMarketSumsT4 TypedChainSums AbstractMarketSumsTransport TxCommitFrame Classical
open AbstractResolveFrontedDebt TypedPnlSolvent
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels
open AbstractResolveDebtLegOps AbstractResolveDebtLegRaw AbstractResolveDebtDmp
open AbstractResolveDebtClaim AbstractResolveDebtDust AbstractResolveDebtT2D AbstractResolveDebtT2E
open AbstractResolveDebtVault
open AbstractResolveDebtTradeRules AbstractResolveDebtTradeCoreA AbstractResolveDebtNettedTop
open AbstractResolveDebtTradeOp AbstractResolveDebtMatcherLoop AbstractResolveDebtMatcherPre
open AbstractResolveDebtMatcherRun
open AbstractResolveDebtMatcherFrame AbstractResolveDebtMatcherBase
/-- Commit lifting for Op 23: loop output and commit frame give `DebtChainInv` after the transaction. -/
theorem op23_debt_commit {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {pKeys : List Pubkey} {U : Pubkey → Nat}
    (b : TxSlotBundle c metas signers ix w.progId metas.length)
    (inv : DebtChainInv w.progId c pKeys U) (p : Op23DebtPre b sPost)
    (l : Op23LoopOut (pKeys := pKeys) (U := U) b p) (m : Op23FrameOut b p) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recSatDebt ⟨.live .tradeWithMatcher, c, commitTx c metas signers sPost, metas, ix⟩ mk) := by
  have hMLen := p.hMLen
  let k := p.k8.toUInt64.toNat
  let post := commitTx c metas signers sPost
  let kf := op23Kf b
  have hkf (j : Nat) (hj : j < k) : kf j = b.key ⟨6 + j, by omega⟩ := by
    simp only [kf, op23Kf, show 6 + j < metas.length by omega, dite_true]
  let D := op23Dirty b k hMLen
  have hMktMono : ∀ mk mA, c.accts mk = some mA → (IsMktAcct w.progId mA ∨ IsRetiredAcct w.progId mA) →
      ∃ mA', post.accts mk = some mA' ∧ (IsMktAcct w.progId mA' ∨ IsRetiredAcct w.progId mA') := by
    intro mk mA hmA hLive
    by_cases hM : mk ∈ (List.range k).map kf
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hM
      have hj := List.mem_range.mp hjR
      rw [hkf j hj]
      exact ⟨_, (m.rm j hj).lookup, Or.inl (m.hPostM j hj)⟩
    by_cases e5 : mk = b.key ⟨5, by omega⟩
    · subst mk
      have hOld5 : c.accts (b.key ⟨5, by omega⟩) = some (b.acct ⟨5, by omega⟩) := by
        cases hC : c.accts (b.key ⟨5, by omega⟩) with
        | none => cases hC.symm.trans hmA
        | some x =>
          have hx : b.acct ⟨5, by omega⟩ = x := by
            change c.acctOrEmpty (b.key ⟨5, by omega⟩) = x
            simp [Chain.acctOrEmpty, hC]
          rw [hx]
      cases Option.some.inj (hOld5.symm.trans hmA)
      exact (p.hOwn5Ne (hLive.elim (·.1) (·.1))).elim
    by_cases e0 : mk = b.key ⟨0, by omega⟩
    · subst mk
      cases Option.some.inj (p.dex.old.symm.trans hmA)
      exact hLive.elim (fun h => absurd (p.dex.is.2.1.symm.trans h.2.1) (by decide))
        (fun h => absurd (p.dex.is.2.2.symm.trans h.2.2) (by decide))
    by_cases e1 : mk = b.key ⟨1, by omega⟩
    · subst mk
      cases Option.some.inj (p.taker.old.symm.trans hmA)
      exact (hLive.elim (pfl_not_mkt_or_ret p.taker.is).1 (pfl_not_mkt_or_ret p.taker.is).2).elim
    by_cases e3 : mk = b.key ⟨3, by omega⟩
    · subst mk
      cases Option.some.inj (p.lp.old.symm.trans hmA)
      exact (hLive.elim (pfl_not_mkt_or_ret p.lp.is).1 (pfl_not_mkt_or_ret p.lp.is).2).elim
    obtain ⟨mA', hmA', ho, hd⟩ :=
      m.fr.present mk mA (fun hD => hD.elim e5 fun hD => hD.elim e0 fun hD => hD.elim e1 fun hD => hD.elim e3 hM) hmA
    exact ⟨mA', hmA', hLive.elim (fun h => Or.inl (isMkt_of_eq ho hd h)) (fun h => Or.inr (isRet_of_eq ho hd h))⟩
  have hLegsPostT : ∀ j < 8, legOf (post.acctOrEmpty (b.key ⟨1, by omega⟩)) j =
      Leg.read sPost (legPtrAt (b.dataPtr 1) (UInt64.ofNat j)) := fun j hj =>
    (m.rt.readArray portfolioLayout p.taker.fits).2 j hj
  have hLegsPostL : ∀ j < 8, legOf (post.acctOrEmpty (b.key ⟨3, by omega⟩)) j =
      Leg.read sPost (legPtrAt (b.dataPtr 3) (UInt64.ofNat j)) := fun j hj =>
    (m.rl.readArray portfolioLayout p.lp.fits).2 j hj
  have hSvmPostT (mk : Pubkey) : pflLegsFor mk (post.acctOrEmpty (b.key ⟨1, by omega⟩)) =
      svmPflLegs mk sPost (b.dataPtr 1) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPostT j hj).symm).symm
  have hSvmPostL (mk : Pubkey) : pflLegsFor mk (post.acctOrEmpty (b.key ⟨3, by omega⟩)) =
      svmPflLegs mk sPost (b.dataPtr 3) :=
    (svmPflLegs_eq_pflLegsFor fun j hj => (hLegsPostL j hj).symm).symm
  have hRestEq : ∀ mk, progOtherLegs2 w.progId mk post pKeys (b.key ⟨1, by omega⟩) (b.key ⟨3, by omega⟩) =
      progOtherLegs2 w.progId mk c pKeys (b.key ⟨1, by omega⟩) (b.key ⟨3, by omega⟩) := fun mk => by
    unfold progOtherLegs2
    apply flatMap_eq_of_pfl_eq
    intro pk hpk
    have hF : pk ≠ b.key ⟨1, by omega⟩ ∧ pk ≠ b.key ⟨3, by omega⟩ := by simpa using (List.mem_filter.mp hpk).2
    by_cases hM : pk ∈ (List.range k).map kf
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hM
      have hj := List.mem_range.mp hjR
      rw [hkf j hj]
      refine ⟨fun a' ha' hp => ?_, fun a ha hp => ?_⟩
      · cases Option.some.inj ((m.rm j hj).lookup.symm.trans ha')
        exact absurd (hp.2.1.symm.trans (m.hPostM j hj).2.1) (by decide)
      · cases Option.some.inj ((p.mkts j hj).old.symm.trans ha)
        exact absurd (hp.2.1.symm.trans (p.mkts j hj).is.2.1) (by decide)
    by_cases e5 : pk = b.key ⟨5, by omega⟩
    · subst pk
      refine ⟨fun a' ha' hp => ((m.hNotSlot5Post a' ha').2.2 hp).elim, fun a ha hp => ?_⟩
      have hOld5 : b.acct ⟨5, by omega⟩ = a := by
        change c.acctOrEmpty (b.key ⟨5, by omega⟩) = a
        simp [Chain.acctOrEmpty, ha]
      exact (p.hOwn5Ne (hOld5 ▸ hp.1)).elim
    by_cases e0 : pk = b.key ⟨0, by omega⟩
    · subst pk
      refine ⟨fun a' ha' hp => ?_, fun a ha hp => ?_⟩
      · cases Option.some.inj (m.rd.lookup.symm.trans ha')
        exact absurd (hp.2.1.symm.trans m.hPostD) (by decide)
      · cases Option.some.inj (p.dex.old.symm.trans ha)
        exact absurd (hp.2.1.symm.trans p.dex.is.2.1) (by decide)
    have hCl : ¬ D pk := fun hD => hD.elim e5 fun hD => hD.elim e0 fun hD => hD.elim hF.1 fun hD => hD.elim hF.2 hM
    exact ⟨fun a' ha' hp => by
        obtain ⟨a, ha, ho, hd⟩ := creditFrame_clean_ge4 m.fr hCl ha' (by
          have hS := hp.2.1
          change a'.data.size = portfolioLayout.totalSize.toNat at hS
          have : 4 ≤ portfolioLayout.totalSize.toNat := by decide
          omega)
        exact ⟨a, ha, isPfl_of_eq ho.symm hd.symm hp, hd⟩,
      fun a ha hp => by
        obtain ⟨a', ha', ho, hd⟩ := m.fr.present pk a hCl ha
        exact ⟨a', ha', isPfl_of_eq ho hd hp, hd⟩⟩
  refine ⟨inv.1, ?_, ?_, ?_⟩
  · intro pk a' ha' hP
    by_cases e1 : pk = b.key ⟨1, by omega⟩
    · exact e1 ▸ l.hTMem
    by_cases e3 : pk = b.key ⟨3, by omega⟩
    · exact e3 ▸ l.hLMem
    by_cases e5 : pk = b.key ⟨5, by omega⟩
    · subst pk
      exact ((m.hNotSlot5Post a' ha').2.2 hP).elim
    by_cases e0 : pk = b.key ⟨0, by omega⟩
    · subst pk
      cases Option.some.inj (m.rd.lookup.symm.trans ha')
      exact absurd (hP.2.1.symm.trans m.hPostD) (by decide)
    by_cases hM : pk ∈ (List.range k).map kf
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hM
      have hj := List.mem_range.mp hjR
      rw [hkf j hj] at ha'
      cases Option.some.inj ((m.rm j hj).lookup.symm.trans ha')
      exact absurd (hP.2.1.symm.trans (m.hPostM j hj).2.1) (by decide)
    have hCl : ¬ D pk := fun hD => hD.elim e5 fun hD => hD.elim e0 fun hD => hD.elim e1 fun hD => hD.elim e3 hM
    obtain ⟨a, ha, ho, hd⟩ := creditFrame_clean_ge4 m.fr hCl ha' (by
      have hS := hP.2.1
      change a'.data.size = portfolioLayout.totalSize.toNat at hS
      have : 4 ≤ portfolioLayout.totalSize.toNat := by decide
      omega)
    exact inv.2.1 pk a ha (isPfl_of_eq ho.symm hd.symm hP)
  · intro pk a' ha' hP j hj
    have hJ8 : (UInt64.ofNat j).toNat < 8 := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      exact hj
    by_cases e1 : pk = b.key ⟨1, by omega⟩
    · subst pk
      cases Option.some.inj (m.rt.lookup.symm.trans ha')
      rw [hLegsPostT j hj]
      exact legWellFormed_of_mkt_mono hMktMono (l.hWfT_end (UInt64.ofNat j) hJ8)
    by_cases e3 : pk = b.key ⟨3, by omega⟩
    · subst pk
      cases Option.some.inj (m.rl.lookup.symm.trans ha')
      rw [hLegsPostL j hj]
      exact legWellFormed_of_mkt_mono hMktMono (l.hWfL_end (UInt64.ofNat j) hJ8)
    by_cases e5 : pk = b.key ⟨5, by omega⟩
    · subst pk
      exact ((m.hNotSlot5Post a' ha').2.2 hP).elim
    by_cases e0 : pk = b.key ⟨0, by omega⟩
    · subst pk
      cases Option.some.inj (m.rd.lookup.symm.trans ha')
      exact absurd (hP.2.1.symm.trans m.hPostD) (by decide)
    by_cases hM : pk ∈ (List.range k).map kf
    · obtain ⟨j', hjR, rfl⟩ := List.mem_map.mp hM
      have hj' := List.mem_range.mp hjR
      rw [hkf j' hj'] at ha'
      cases Option.some.inj ((m.rm j' hj').lookup.symm.trans ha')
      exact absurd (hP.2.1.symm.trans (m.hPostM j' hj').2.1) (by decide)
    have hCl : ¬ D pk := fun hD => hD.elim e5 fun hD => hD.elim e0 fun hD => hD.elim e1 fun hD => hD.elim e3 hM
    obtain ⟨a, ha, ho, hd⟩ := creditFrame_clean_ge4 m.fr hCl ha' (by
      have hS := hP.2.1
      change a'.data.size = portfolioLayout.totalSize.toNat at hS
      have : 4 ≤ portfolioLayout.totalSize.toNat := by decide
      omega)
    have hLegEq : legOf a' j = legOf a j := by
      unfold legOf
      rw [hd]
    rw [hLegEq]
    exact legWellFormed_of_mkt_mono hMktMono (inv.2.2.1 pk a ha (isPfl_of_eq ho.symm hd.symm hP) j hj)
  · intro mk a ha hM
    have hP2Post := progMarketLegs_perm_split2 (mk := mk) inv.1 l.hNe13 l.hTMem l.hLMem
      m.rt.lookup m.hPostT m.rl.lookup m.hPostL
    have hP2Pre := progMarketLegs_perm_split2 (mk := mk) inv.1 l.hNe13 l.hTMem l.hLMem
      p.taker.old p.taker.is p.lp.old p.lp.is
    by_cases hMem : mk ∈ (List.range k).map kf
    · obtain ⟨j, hjR, rfl⟩ := List.mem_map.mp hMem
      have hj := List.mem_range.mp hjR
      rw [hkf j hj] at ha ⊢ hP2Post
      cases Option.some.inj ((m.rm j hj).lookup.symm.trans ha)
      have hSatLe : op23SatCap b (by omega) (b.key ⟨6 + j, by omega⟩) ≤
          recSatDebt ⟨.live .tradeWithMatcher, c, post, metas, ix⟩ (b.key ⟨6 + j, by omega⟩) := by
        unfold recSatDebt
        rw [← p.hK8Ix]
        have hMemSum : op23SatCap b (by omega) (b.key ⟨6 + j, by omega⟩) ∈ (List.range k).map (fun j' =>
            if metaKeyAt metas (6 + j') == some (b.key ⟨6 + j, by omega⟩) then
              (match metaKeyAt metas 1 with
                | some pT => acctPairDebt pflSatExcess c (b.key ⟨6 + j, by omega⟩) pT | none => 0) +
              (match metaKeyAt metas 3 with
                | some pL => acctPairDebt pflSatExcess c (b.key ⟨6 + j, by omega⟩) pL | none => 0)
            else 0) := by
          refine List.mem_map.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
          have hK1 : metaKeyAt metas 1 = some (b.key ⟨1, by omega⟩) := by
            unfold metaKeyAt
            simp [TxSlotBundle.key, TxSlotBundle.accMeta, show 1 < metas.length by omega]
          have hK3 : metaKeyAt metas 3 = some (b.key ⟨3, by omega⟩) := by
            unfold metaKeyAt
            simp [TxSlotBundle.key, TxSlotBundle.accMeta, show 3 < metas.length by omega]
          have hKJ : metaKeyAt metas (6 + j) = some (b.key ⟨6 + j, by omega⟩) := by
            unfold metaKeyAt
            simp [TxSlotBundle.key, TxSlotBundle.accMeta, show 6 + j < metas.length by omega]
          simp only [hK1, hK3, hKJ, beq_self_eq_true, ↓reduceIte, op23SatCap]
        exact list_le_sum_of_mem hMemSum
      have hOk := mktDebtOk_mono (Nat.add_le_add_left hSatLe _) (l.hMktEnd j hj)
      have hRd : mktOf (post.acctOrEmpty (b.key ⟨6 + j, by omega⟩)) = Market.read sPost (b.dataPtr (6 + j)) :=
        (m.rm j hj).readStruct (svm_codec Market) (p.mkts j hj).fits
      rw [← hRd, ← hSvmPostT, ← hSvmPostL, ← hRestEq] at hOk
      exact mktDebtOk_perm hP2Post.symm hOk
    by_cases e5 : mk = b.key ⟨5, by omega⟩
    · subst mk
      exact ((m.hNotSlot5Post a ha).1 hM).elim
    by_cases e0 : mk = b.key ⟨0, by omega⟩
    · subst mk
      cases Option.some.inj (m.rd.lookup.symm.trans ha)
      exact absurd (hM.2.1.symm.trans m.hPostD) (by decide)
    by_cases e1 : mk = b.key ⟨1, by omega⟩
    · subst mk
      cases Option.some.inj (m.rt.lookup.symm.trans ha)
      exact ((pfl_not_mkt_or_ret m.hPostT).1 hM).elim
    by_cases e3 : mk = b.key ⟨3, by omega⟩
    · subst mk
      cases Option.some.inj (m.rl.lookup.symm.trans ha)
      exact ((pfl_not_mkt_or_ret m.hPostL).1 hM).elim
    have hCl : ¬ D mk := fun hD => hD.elim e5 fun hD => hD.elim e0 fun hD => hD.elim e1 fun hD => hD.elim e3 hMem
    obtain ⟨a0, ha0, ho, hd⟩ := creditFrame_clean_ge4 m.fr hCl ha (by
      have hS := hM.2.1
      change a.data.size = Market.size.toNat at hS
      have : 4 ≤ Market.size.toNat := by decide
      omega)
    have hM0 : IsMktAcct w.progId a0 := isMkt_of_eq ho.symm hd.symm hM
    have hMktEq : mktOf a = mktOf a0 := by
      unfold mktOf
      rw [hd]
    rw [hMktEq]
    have hPre := mktDebtOk_perm hP2Pre (inv.2.2.2 mk a0 ha0 hM0)
    have hNotIn : ∀ j (hj : j < k), 0 ≤ j → mk ≠ b.key ⟨6 + j, by omega⟩ := fun j hj _ e =>
      hMem (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, (hkf j hj).trans e.symm⟩)
    have hO := l.hOthEnd mk (mktOf a0) hNotIn
    apply mktDebtOk_mono (Nat.le_add_right _ _)
    apply mktDebtOk_perm hP2Post.symm
    rw [hRestEq mk, hSvmPostT mk, hSvmPostL mk]
    rw [l.hSvmPreT mk, l.hSvmPreL mk] at hPre
    apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ hPre
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      have h1 := hO.1.1
      have h2 := hO.2.1
      unfold sideRaw PureChainInvariants.sumBy at h1 h2
      rw [h1, h2]
    · simp only [sideRaw, PureChainInvariants.sumBy, List.filter_append, List.map_append, List.sum_append]
      have h1 := hO.1.2.1
      have h2 := hO.2.2.1
      unfold sideRaw PureChainInvariants.sumBy at h1 h2
      rw [h1, h2]
    · simp only [unrealLong, sideUnreal_append]
      have h1 : sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk sPost (b.dataPtr 1)) =
          sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk p.settlePre (b.dataPtr 1)) := hO.1.2.2.1
      have h2 : sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk sPost (b.dataPtr 3)) =
          sideUnreal SIDE_LONG (mktOf a0).kLong.toNat (svmPflLegs mk p.settlePre (b.dataPtr 3)) := hO.2.2.2.1
      rw [h1, h2]
    · simp only [unrealShort, sideUnreal_append]
      have h1 : sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk sPost (b.dataPtr 1)) =
          sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk p.settlePre (b.dataPtr 1)) := hO.1.2.2.2
      have h2 : sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk sPost (b.dataPtr 3)) =
          sideUnreal SIDE_SHORT (mktOf a0).kShort.toNat (svmPflLegs mk p.settlePre (b.dataPtr 3)) := hO.2.2.2.2
      rw [h1, h2]
end Percolator.Verify.AbstractResolveDebtMatcherCommit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtMatcherCommit."