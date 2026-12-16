import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractResolveDebtDmp0
import Percolator.Verify.AbstractResolveDebtLegRaw
import Percolator.Verify.AbstractResolveDebtSimpleA
import Percolator.Verify.AbstractOiLeRawKernels
import LeanSVM.Verify.Hygiene
/-! Main module `AbstractResolveDebtDmp` (Issue #158). -/
namespace Percolator.Verify.AbstractResolveDebtDmp
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.TypedAccounts
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt AbstractResolveDebtBase
open AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtSimpleA AbstractTradeWire1 AbstractMarketSumsT1
open AbstractOiLeRawBase AbstractOiLeRawKernels AgaveAuto TxCommitFrame Classical
open Percolator.Verify.AbstractResolveDebtDmp0
export Percolator.Verify.AbstractResolveDebtDmp0 (settle_svmPflLegs_step closeSingleLegSide_debt)
/-- Shared 3-account (`dex`, `mkt`, `pfl`) commit transport for `DebtChainInv`. -/
theorem dmp_debtChainInv {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState} {pKeys : List Pubkey}
    {U : Pubkey → Nat} {dU : Nat} (u : DMPCtx c metas signers ix w.progId)
    (inv : DebtChainInv w.progId c pKeys U)
    (mem : MemStackOr u.b.sPre sPost (AbstractKernelInvPfl.PflFoot (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (ident : DMId u.b.sPre sPost (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2))
    (hWfPost : ∀ j < 8,
      let l := Leg.read sPost (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j))
      (l.side = SIDE_LONG ∨ l.side = SIDE_SHORT ∨ l.side = SIDE_FLAT) ∧
      (l.side = SIDE_FLAT ↔ l.rawBasis = 0) ∧
      (l.active ≠ 0 → l.market = u.b.key 1 ∨
        ∃ m, c.accts l.market = some m ∧ (IsMktAcct w.progId m ∨ IsRetiredAcct w.progId m)))
    (hOtherMkts : ∀ mk M, mk ≠ u.b.key 1 →
      sideRaw SIDE_LONG (svmPflLegs mk sPost (u.b.dataPtr 2)) =
        sideRaw SIDE_LONG (svmPflLegs mk u.b.sPre (u.b.dataPtr 2)) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk sPost (u.b.dataPtr 2)) =
        sideRaw SIDE_SHORT (svmPflLegs mk u.b.sPre (u.b.dataPtr 2)) ∧
      unrealLong M (svmPflLegs mk sPost (u.b.dataPtr 2)) =
        unrealLong M (svmPflLegs mk u.b.sPre (u.b.dataPtr 2)) ∧
      unrealShort M (svmPflLegs mk sPost (u.b.dataPtr 2)) =
        unrealShort M (svmPflLegs mk u.b.sPre (u.b.dataPtr 2)))
    (hMktStep : ∀ ext,
      MktDebtOk (Market.read u.b.sPre (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) u.b.sPre (u.b.dataPtr 2) ++ ext) (U (u.b.key 1)) →
      MktDebtOk (Market.read sPost (u.b.dataPtr 1))
        (svmPflLegs (u.b.key 1) sPost (u.b.dataPtr 2) ++ ext) (U (u.b.key 1) + dU)) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun k => if k = u.b.key 1 then U k + dU else U k) := by
  let post := commitTx c metas signers sPost
  have frame := mem.weaken (fun _ => dmp_foot_dirty u)
  obtain ⟨aD, haD, _, hSzD0, _, _⟩ := Dex.readBytes_commitTx u.b rfl frame (u.hnd 0) u.hD
    (u.szD ▸ Nat.le_refl _) u.wD
  obtain ⟨aM, haM, hOwnM, hSzM0, _, mp⟩ := Market.readBytes_commitTx u.b rfl frame (u.hnd 1) u.hM
    (u.szM ▸ Nat.le_refl _) u.wM
  obtain ⟨aP, haP, hOwnP, hSzP0, _, hpHdr, hLegPost0, _⟩ :=
    portfolioLayout.readBytes_commitTx u.b rfl frame (u.hnd 2) u.hP (u.szP ▸ Nat.le_refl _) u.wP
  have oldP := dmp_acct_eq u.b u.hP
  have hSzD : aD.data.size = Dex.size.toNat := hSzD0.trans u.szD
  have hSzM : aM.data.size = Market.size.toNat := hSzM0.trans u.szM
  have hSzP : aP.data.size = portfolioLayout.totalSize.toNat := hSzP0.trans u.szP
  have hLegPre : ∀ j < 8, Leg.read u.b.sPre (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf u.oP j := by
    intro j hj
    have hSzLe : portfolioLayout.totalSize.toNat ≤ (u.b.acct 2).data.size := by
      rw [oldP, u.szP]
      exact Nat.le_refl _
    have hR := (portfolioLayout.readBytes_pre u.b (u.hnd 2) hSzLe).2.1 j hj
    rw [oldP] at hR
    exact hR.symm
  have hLegPost : ∀ j < 8, Leg.read sPost (legPtrAt (u.b.dataPtr 2) (UInt64.ofNat j)) = legOf aP j :=
    fun j hj => (hLegPost0 j hj).symm
  have hPflPre : IsPflAcct w.progId u.oP := ⟨u.ownP, u.szP, u.magP⟩
  have hPflPost : IsPflAcct w.progId aP :=
    ⟨hOwnP.trans u.ownP, hSzP, (congrArg PortfolioHeader.magic hpHdr).trans
      (ident.2.2.2.1.trans ((congrArg PortfolioHeader.magic u.rdP).symm.trans u.magP))⟩
  have hMktPre : IsMktAcct w.progId u.oM := ⟨u.ownM, u.szM, u.magM⟩
  have hMktPost : IsMktAcct w.progId aM :=
    ⟨hOwnM.trans u.ownM, hSzM, (congrArg Market.magic mp).trans
      (ident.2.1.trans ((congrArg Market.magic u.rdM).symm.trans u.magM))⟩
  have fr := AbstractMarketSumsTransport.avoid_frame u.b.hB frame
    (SlotsAvoid.of_dirtyDataSlots (b := u.b) (slots := [0, 1, 2])
      (dirty := fun k => k = u.b.key 0 ∨ k = u.b.key 1 ∨ k = u.b.key 2) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg u.b.key (Fin.ext e))
        rcases List.mem_cons.mp e with e | e
        · exact Or.inr (Or.inl (congrArg u.b.key (Fin.ext e)))
        · exact Or.inr (Or.inr (congrArg u.b.key (Fin.ext (List.mem_singleton.mp e)))))
  have hPflMem : u.b.key 2 ∈ pKeys := inv.2.1 (u.b.key 2) u.oP u.hP hPflPre
  have hOtherEq : ∀ mk, progOtherLegs1 w.progId mk post pKeys (u.b.key 2) =
      progOtherLegs1 w.progId mk c pKeys (u.b.key 2) := by
    intro mk
    unfold progOtherLegs1
    have hMap : ∀ q ∈ pKeys.filter (fun x => x != u.b.key 2),
        (match post.accts q with | none => [] | some p => if IsPflAcct w.progId p then pflLegsFor mk p else []) =
        (match c.accts q with | none => [] | some p => if IsPflAcct w.progId p then pflLegsFor mk p else []) := by
      intro q hq
      have hNe2 : q ≠ u.b.key 2 := bne_iff_ne.mp (List.mem_filter.mp hq).2
      by_cases h0 : q = u.b.key 0
      · subst h0
        have hNP0 : ¬ IsPflAcct w.progId u.oD := fun h =>
          (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (u.szD.symm.trans h.2.1)
        have hNP1 : ¬ IsPflAcct w.progId aD := fun h =>
          (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSzD.symm.trans h.2.1)
        rw [haD, u.hD]
        simp only [ite_eq_right hNP1, ite_eq_right hNP0]
      by_cases h1 : q = u.b.key 1
      · subst h1
        have hNP0 : ¬ IsPflAcct w.progId u.oM := fun h =>
          (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (u.szM.symm.trans h.2.1)
        have hNP1 : ¬ IsPflAcct w.progId aM := fun h =>
          (by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSzM.symm.trans h.2.1)
        rw [haM, u.hM]
        simp only [ite_eq_right hNP1, ite_eq_right hNP0]
      have hClean : ¬ (q = u.b.key 0 ∨ q = u.b.key 1 ∨ q = u.b.key 2) := by
        intro hBad
        rcases hBad with e | e | e
        · exact h0 e
        · exact h1 e
        · exact hNe2 e
      cases hOld : c.accts q with
      | none =>
        cases hNew : post.accts q with
        | none => rfl
        | some a' =>
          have hSz := (fr.absent q hClean hOld a' hNew).2
          have hNP : ¬ IsPflAcct w.progId a' := fun h =>
            (by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1)
          simp [hNP]
      | some a =>
        obtain ⟨a', ha', ho, hd⟩ := fr.present q a hClean hOld
        rw [ha']
        have hIff : IsPflAcct w.progId a' ↔ IsPflAcct w.progId a :=
          ⟨fun h => isPflAcct_of_eq ho hd h, fun h => isPflAcct_of_eq ho.symm hd.symm h⟩
        by_cases hP : IsPflAcct w.progId a
        · simp only [hIff.mpr hP, hP, ↓reduceIte]
          exact pflLegsFor_of_data_eq hd
        · simp only [mt hIff.mp hP, hP, ↓reduceIte]
    generalize pKeys.filter (fun x => x != u.b.key 2) = qs at hMap ⊢
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.flatMap_cons]
      have h1 := hMap q List.mem_cons_self
      have h2 := ih fun x hx => hMap x (List.mem_cons_of_mem _ hx)
      exact congr (congrArg List.append h1) h2
  have hMktMono : ∀ k m, c.accts k = some m → (IsMktAcct w.progId m ∨ IsRetiredAcct w.progId m) →
      ∃ m', post.accts k = some m' ∧ (IsMktAcct w.progId m' ∨ IsRetiredAcct w.progId m') := by
    intro k m hm hL
    by_cases h0 : k = u.b.key 0
    · subst h0
      cases Option.some.inj (u.hD.symm.trans hm)
      rcases hL with hM | hR
      · exact ((by decide : Dex.size.toNat ≠ Market.size.toNat) (u.szD.symm.trans hM.2.1)).elim
      · exact ((by decide : MAGIC_DEX ≠ MAGIC_CLOSED) (u.magD.symm.trans hR.2.2)).elim
    by_cases h1 : k = u.b.key 1
    · subst h1
      exact ⟨aM, haM, Or.inl hMktPost⟩
    by_cases h2 : k = u.b.key 2
    · subst h2
      cases Option.some.inj (u.hP.symm.trans hm)
      rcases hL with hM | hR
      · exact ((by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat) (u.szP.symm.trans hM.2.1)).elim
      · exact ((by decide : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED) (u.magP.symm.trans hR.2.2)).elim
    obtain ⟨m', hm', ho, hd⟩ := fr.present k m (not_or.mpr ⟨h0, not_or.mpr ⟨h1, h2⟩⟩) hm
    exact ⟨m', hm', hL.imp (fun h => isMktAcct_of_eq ho.symm hd.symm h)
      (fun h => ⟨ho.trans h.1, hd ▸ h.2.1, by simp [hd, h.2.2]⟩)⟩
  refine debtChainInv_of_creditFrame inv fr inv.1 (fun _ h => h) ?_ ?_ (fun k m _ => hMktMono k m) ?_
  · intro k a' hD ha' hP
    rcases hD with rfl | rfl | rfl
    · cases Option.some.inj (haD.symm.trans ha')
      exact ((by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSzD.symm.trans hP.2.1)).elim
    · cases Option.some.inj (haM.symm.trans ha')
      exact ((by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSzM.symm.trans hP.2.1)).elim
    · cases Option.some.inj (haP.symm.trans ha')
      refine ⟨hPflMem, fun j hj => ?_⟩
      rw [← hLegPost j hj]
      obtain ⟨hS, hF, hA⟩ := hWfPost j hj
      refine ⟨hS, hF, fun hAct => ?_⟩
      rcases hA hAct with hEq1 | ⟨m0, hm0, hLive0⟩
      · exact ⟨aM, hEq1 ▸ haM, Or.inl hMktPost⟩
      · exact hMktMono _ m0 hm0 hLive0
  · intro k a' hD ha' hM
    rcases hD with rfl | rfl | rfl
    · cases Option.some.inj (haD.symm.trans ha')
      exact ((by decide : Dex.size.toNat ≠ Market.size.toNat) (hSzD.symm.trans hM.2.1)).elim
    · cases Option.some.inj (haM.symm.trans ha')
      simp only [↓reduceIte]
      have hP1 := progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1 hPflMem u.hP hPflPre
      have hP2 := progMarketLegs_perm_split1 (mk := u.b.key 1) inv.1 hPflMem haP hPflPost
      have okPre := mktDebtOk_perm hP1 (inv.2.2.2 (u.b.key 1) u.oM u.hM hMktPre)
      change MktDebtOk (Market.readBytes u.oM.data) _ _ at okPre
      rw [u.rdM, ← svmPflLegs_eq_pflLegsFor hLegPre] at okPre
      have okStep := hMktStep (progOtherLegs1 w.progId (u.b.key 1) c pKeys (u.b.key 2)) okPre
      have mp' : mktOf aM = Market.read sPost (u.b.dataPtr 1) := mp
      rw [← mp', svmPflLegs_eq_pflLegsFor hLegPost, ← hOtherEq (u.b.key 1)] at okStep
      exact mktDebtOk_perm hP2.symm okStep
    · cases Option.some.inj (haP.symm.trans ha')
      exact ((by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat) (hSzP.symm.trans hM.2.1)).elim
  · intro k a0 hClean ha0 hM0
    have hNe1 : k ≠ u.b.key 1 := fun e => hClean (Or.inr (Or.inl e))
    simp only [hNe1, ↓reduceIte]
    have hP1 := progMarketLegs_perm_split1 (mk := k) inv.1 hPflMem u.hP hPflPre
    have hP2 := progMarketLegs_perm_split1 (mk := k) inv.1 hPflMem haP hPflPost
    have okPre := mktDebtOk_perm hP1 (inv.2.2.2 k a0 ha0 hM0)
    have hSums := hOtherMkts k (mktOf a0) hNe1
    rw [svmPflLegs_eq_pflLegsFor hLegPost, svmPflLegs_eq_pflLegsFor hLegPre] at hSums
    apply mktDebtOk_perm hP2.symm
    rw [hOtherEq k]
    apply mktDebtOk_of_same_sums ?_ ?_ ?_ ?_ okPre
    · have e := hSums.1
      unfold sideRaw PureChainInvariants.sumBy at e ⊢
      simp only [List.filter_append, List.map_append, List.sum_append, e]
    · have e := hSums.2.1
      unfold sideRaw PureChainInvariants.sumBy at e ⊢
      simp only [List.filter_append, List.map_append, List.sum_append, e]
    · have e := hSums.2.2.1
      unfold unrealLong at e ⊢
      rw [sideUnreal_append, sideUnreal_append, e]
    · have e := hSums.2.2.2
      unfold unrealShort at e ⊢
      rw [sideUnreal_append, sideUnreal_append, e]

#print axioms settle_svmPflLegs_step
#print axioms closeSingleLegSide_debt
#print axioms dmp_debtChainInv

end Percolator.Verify.AbstractResolveDebtDmp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtDmp."
