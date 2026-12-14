import Percolator.Verify.TypedMarketBookTransport

/-!
# AccountDb Transport Combinators Part 2 for `MarketBookInv` (Issue #146)

Provides `of_single_mkt_update` (`resolveMarket`), `of_single_mp_update` (`refreshLeg`,
`clearDeadLeg`, `claimResolved`, `liquidate` mode 0), and `of_two_p_update` (`trade`, `liquidate` mode 1).
-/

namespace Percolator.Verify.TypedMarketBookTransport2

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport TypedMarketBookBase TypedMarketBookTransport Classical

/-- Single-portfolio leg-mutation obligations for a market `mk` with `mid`. -/
structure PflUpdOk (mk : Pubkey) (mid : UInt64) (pPre pPost : ChainAcct) : Prop where
  wf : ∀ j < 8, LegWf (legOf pPost j)
  dm : PflDistinctMids pPost
  slot : ∀ j < 8, legOf pPost j = legOf pPre j ∨
    (legOf pPost j).active = 0 ∨ ((legOf pPost j).market = mk ∧ (legOf pPost j).marketId = mid)
  other : ∀ mk', mk' ≠ mk →
    pflMktLong mk' pPost = pflMktLong mk' pPre ∧ pflMktShort mk' pPost = pflMktShort mk' pPre ∧
    pflMktActive mk' pPost = pflMktActive mk' pPre ∧ pflMktPosPnl mk' pPost = pflMktPosPnl mk' pPre

/-- Combinator: one live market `mk` updates residual/resolved fields (no portfolios change). -/
theorem MarketBookInv.of_single_mkt_update {p d mk : Pubkey} {db post : AccountDb}
    {mPre mPost : ChainAcct} (h : MarketBookInv p d db)
    (hNext : (dexOf (post.acctOrEmpty d)).nextMarketId = (dexOf (db.acctOrEmpty d)).nextMarketId)
    (hMPre : MarketAt p d db mk mPre) (hMPost : MarketAt p d post mk mPost)
    (hMktOther : ∀ k, k ≠ mk → MktBijAt p d db post k) (hPflBij : ∀ k, PflBijAt p d db post k)
    (hResDelta : (dexOf (post.acctOrEmpty d)).totalResidual.toNat + (mktOf mPre).realizedPool.toNat =
      (dexOf (db.acctOrEmpty d)).totalResidual.toNat + (mktOf mPost).realizedPool.toNat)
    (hResolved : ResolvedMktInv (mktOf mPost))
    (hEq : (mktOf mPost).marketId = (mktOf mPre).marketId ∧
      (mktOf mPost).rawBasisLong = (mktOf mPre).rawBasisLong ∧
      (mktOf mPost).rawBasisShort = (mktOf mPre).rawBasisShort ∧
      (mktOf mPost).activeLegs = (mktOf mPre).activeLegs ∧
      (mktOf mPost).totalPosPnl = (mktOf mPre).totalPosPnl) :
    MarketBookInv p d post := by
  obtain ⟨hRS, hRes, ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩⟩ := h
  have hMktBack : ∀ k a, MarketAt p d post k a →
      ∃ old, MarketAt p d db k old ∧ (mktOf a).marketId = (mktOf old).marketId := fun k a ha => by
    by_cases eq : k = mk
    · subst eq
      cases Option.some.inj (hMPost.1.symm.trans ha.1)
      exact ⟨mPre, hMPre, hEq.1⟩
    · exact ((hMktOther k eq).1 a ha).imp fun _ ho => ⟨ho.1, ho.2.1⟩
  have hMktFwd : ∀ k old, MarketAt p d db k old → ∃ a, MarketAt p d post k a := fun k old ho =>
    if eq : k = mk then eq ▸ ⟨mPost, hMPost⟩ else ((hMktOther k eq).2 old ho).imp fun _ ha => ha.1
  have pfEq (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b) :=
    sumListMap_congr (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g post)
      (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g db)
      pkeys fun k _ => pflAt_eq_of_bij hg (hPflBij k)
  refine ⟨hRS.of_single_update (key := mk)
      (fun k a ha => if eq : k = mk then Or.inl eq else Or.inr (((hMktOther k eq).1 a ha).imp fun _ ho => ho.1))
      (fun k ne => resAt_eq_of_bij (hMktOther k ne))
      (by
        rw [resCredit_lookup hMPre.1, resCredit_lookup hMPost.1, ite_eq_left hMPre.2, ite_eq_left hMPost.2]
        exact hResDelta),
    fun k a ha => by
      by_cases eq : k = mk
      · subst eq
        cases Option.some.inj (hMPost.1.symm.trans ha.1)
        exact hResolved
      · exact ((hMktOther k eq).1 a ha).elim fun old ho => ho.2.2.2.2.2.2.2 (hRes k old ho.1),
    pkeys, pnd, fun k a ha => ((hPflBij k).1 a ha).elim fun old ho => pcov k old ho.1,
    fun mk1 mk2 m1 m2 h1 h2 heq => by
      obtain ⟨o1, ho1, e1⟩ := hMktBack mk1 m1 h1
      obtain ⟨o2, ho2, e2⟩ := hMktBack mk2 m2 h2
      exact hMdm mk1 mk2 o1 o2 ho1 ho2 (e1.symm.trans (heq.trans e2)),
    fun pk pA hp => by
      obtain ⟨old, hold, hlegs⟩ := (hPflBij pk).1 pA hp
      obtain ⟨hwf, hdm, hbd⟩ := hPfl pk old hold
      refine ⟨fun j hj => (hlegs j hj).symm ▸ hwf j hj, fun i j hi hj => by
          rw [hlegs i hi, hlegs j hj]
          exact hdm i j hi hj,
        fun j hj hact => ?_⟩
      rw [hlegs j hj] at hact ⊢
      obtain ⟨h1, h2, m, hm⟩ := hbd j hj hact
      exact ⟨h1, hNext.symm ▸ h2, hMktFwd _ m hm⟩,
    fun mk' m' hm' => by
      by_cases eqM : mk' = mk
      · subst mk'
        cases Option.some.inj (hMPost.1.symm.trans hm'.1)
        obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk mPre hMPre
        refine ⟨hEq.1.symm ▸ h1, hNext.symm ▸ hEq.1.symm ▸ h2, fun pk pA hp j hj hact => ?_,
          (pfEq (pflMktLong mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs1.trans (congrArg UInt64.toNat hEq.2.1.symm)),
          (pfEq (pflMktShort mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs2.trans (congrArg UInt64.toNat hEq.2.2.1.symm)),
          (pfEq (pflMktActive mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs3.trans (congrArg UInt64.toNat hEq.2.2.2.1.symm)),
          (pfEq (pflMktPosPnl mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs4.trans (congrArg UInt64.toNat hEq.2.2.2.2.symm))⟩
        obtain ⟨pold, hpold, hlegs⟩ := (hPflBij pk).1 pA hp
        rw [hlegs j hj] at hact ⊢
        rw [hEq.1]
        exact hbi pk pold hpold j hj hact
      · obtain ⟨old, ho, heq⟩ := (hMktOther mk' eqM).1 m' hm'
        obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk' old ho
        refine ⟨heq.1.symm ▸ h1, hNext.symm ▸ heq.1.symm ▸ h2, fun pk pA hp j hj hact => ?_,
          (pfEq (pflMktLong mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs1.trans (congrArg UInt64.toNat heq.2.1.symm)),
          (pfEq (pflMktShort mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs2.trans (congrArg UInt64.toNat heq.2.2.1.symm)),
          (pfEq (pflMktActive mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs3.trans (congrArg UInt64.toNat heq.2.2.2.1.symm)),
          (pfEq (pflMktPosPnl mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs4.trans (congrArg UInt64.toNat heq.2.2.2.2.1.symm))⟩
        obtain ⟨pold, hpold, hlegs⟩ := (hPflBij pk).1 pA hp
        rw [hlegs j hj] at hact ⊢
        rw [heq.1]
        exact hbi pk pold hpold j hj hact⟩

/-- Combinator 2: one live market `mk` and one live portfolio `pk` mutate. -/
theorem MarketBookInv.of_single_mp_update {p d mk pk : Pubkey} {db post : AccountDb}
    {mPre mPost pPre pPost : ChainAcct} (h : MarketBookInv p d db)
    (hNext : (dexOf (post.acctOrEmpty d)).nextMarketId = (dexOf (db.acctOrEmpty d)).nextMarketId)
    (hMPre : MarketAt p d db mk mPre) (hMPost : MarketAt p d post mk mPost)
    (hPPre : PortfolioAt p d db pk pPre) (hPPost : PortfolioAt p d post pk pPost)
    (hMktOther : ∀ k, k ≠ mk → MktBijAt p d db post k)
    (hPflOther : ∀ k, k ≠ pk → PflBijAt p d db post k)
    (hResDelta : (dexOf (post.acctOrEmpty d)).totalResidual.toNat + (mktOf mPre).realizedPool.toNat =
      (dexOf (db.acctOrEmpty d)).totalResidual.toNat + (mktOf mPost).realizedPool.toNat)
    (hResolved : ResolvedMktInv (mktOf mPost)) (hMidEq : (mktOf mPost).marketId = (mktOf mPre).marketId)
    (hUpd : PflUpdOk mk (mktOf mPre).marketId pPre pPost)
    (hDeltaL : (mktOf mPost).rawBasisLong.toNat + pflMktLong mk pPre =
      (mktOf mPre).rawBasisLong.toNat + pflMktLong mk pPost)
    (hDeltaS : (mktOf mPost).rawBasisShort.toNat + pflMktShort mk pPre =
      (mktOf mPre).rawBasisShort.toNat + pflMktShort mk pPost)
    (hDeltaA : (mktOf mPost).activeLegs.toNat + pflMktActive mk pPre =
      (mktOf mPre).activeLegs.toNat + pflMktActive mk pPost)
    (hDeltaP : (mktOf mPost).totalPosPnl.toNat + pflMktPosPnl mk pPre =
      (mktOf mPre).totalPosPnl.toNat + pflMktPosPnl mk pPost) :
    MarketBookInv p d post := by
  obtain ⟨hRS, hRes, ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩⟩ := h
  have hMktBack : ∀ k a, MarketAt p d post k a →
      ∃ old, MarketAt p d db k old ∧ (mktOf a).marketId = (mktOf old).marketId := fun k a ha => by
    by_cases eq : k = mk
    · subst eq
      cases Option.some.inj (hMPost.1.symm.trans ha.1)
      exact ⟨mPre, hMPre, hMidEq⟩
    · exact ((hMktOther k eq).1 a ha).imp fun _ ho => ⟨ho.1, ho.2.1⟩
  have hMktFwd : ∀ k old, MarketAt p d db k old → ∃ a, MarketAt p d post k a := fun k old ho =>
    if eq : k = mk then eq ▸ ⟨mPost, hMPost⟩ else ((hMktOther k eq).2 old ho).imp fun _ ha => ha.1
  obtain ⟨hM1, hM2, hMBi, hMS1, hMS2, hMS3, hMS4⟩ := hMkt mk mPre hMPre
  have hPkMem : pk ∈ pkeys := pcov pk pPre hPPre
  refine ⟨hRS.of_single_update (key := mk)
      (fun k a ha => if eq : k = mk then Or.inl eq else Or.inr (((hMktOther k eq).1 a ha).imp fun _ ho => ho.1))
      (fun k ne => resAt_eq_of_bij (hMktOther k ne))
      (by
        rw [resCredit_lookup hMPre.1, resCredit_lookup hMPost.1, ite_eq_left hMPre.2, ite_eq_left hMPost.2]
        exact hResDelta),
    fun k a ha => by
      by_cases eq : k = mk
      · subst eq
        cases Option.some.inj (hMPost.1.symm.trans ha.1)
        exact hResolved
      · exact ((hMktOther k eq).1 a ha).elim fun old ho => ho.2.2.2.2.2.2.2 (hRes k old ho.1),
    pkeys, pnd,
    fun k a ha => if eq : k = pk then eq ▸ hPkMem else ((hPflOther k eq).1 a ha).elim fun old ho => pcov k old ho.1,
    fun mk1 mk2 m1 m2 h1 h2 heq => by
      obtain ⟨o1, ho1, e1⟩ := hMktBack mk1 m1 h1
      obtain ⟨o2, ho2, e2⟩ := hMktBack mk2 m2 h2
      exact hMdm mk1 mk2 o1 o2 ho1 ho2 (e1.symm.trans (heq.trans e2)),
    fun k a ha => by
      by_cases eq : k = pk
      · subst eq
        cases Option.some.inj (hPPost.1.symm.trans ha.1)
        refine ⟨hUpd.wf, hUpd.dm, fun j hj hact => ?_⟩
        rcases hUpd.slot j hj with hEq | h0 | ⟨hMk, hMid⟩
        · rw [hEq] at hact ⊢
          obtain ⟨h1, h2, m, hm⟩ := (hPfl k pPre hPPre).2.2 j hj hact
          exact ⟨h1, hNext.symm ▸ h2, hMktFwd _ m hm⟩
        · exact absurd h0 hact
        · exact ⟨hMid.symm ▸ hM1, hNext.symm ▸ hMid.symm ▸ hM2, mPost, hMk.symm ▸ hMPost⟩
      · obtain ⟨old, ho, hlegs⟩ := (hPflOther k eq).1 a ha
        obtain ⟨hwf, hdm, hbd⟩ := hPfl k old ho
        refine ⟨fun j hj => (hlegs j hj).symm ▸ hwf j hj, fun i j hi hj => by
            rw [hlegs i hi, hlegs j hj]
            exact hdm i j hi hj,
          fun j hj hact => ?_⟩
        rw [hlegs j hj] at hact ⊢
        obtain ⟨h1, h2, m, hm⟩ := hbd j hj hact
        exact ⟨h1, hNext.symm ▸ h2, hMktFwd _ m hm⟩,
    fun mk' m' hm' => by
      by_cases eqM : mk' = mk
      · subst mk'
        cases Option.some.inj (hMPost.1.symm.trans hm'.1)
        have sd (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b) :=
          sumListMap_single_delta pnd hPkMem fun k ne =>
            pflAt_eq_of_bij (f := g) hg (hPflOther k ne)
        have s1 := sd (pflMktLong mk) fun _ _ hl => pflSlotSum_congr hl
        have s2 := sd (pflMktShort mk) fun _ _ hl => pflSlotSum_congr hl
        have s3 := sd (pflMktActive mk) fun _ _ hl => pflSlotSum_congr hl
        have s4 := sd (pflMktPosPnl mk) fun _ _ hl => pflSlotSum_congr hl
        rw [pflAt_of_live hPPre, pflAt_of_live hPPost] at s1 s2 s3 s4
        change sumListMap (pflMktLongAt p d mk post) pkeys + _ = sumListMap (pflMktLongAt p d mk db) pkeys + _ at s1
        change sumListMap (pflMktShortAt p d mk post) pkeys + _ = sumListMap (pflMktShortAt p d mk db) pkeys + _ at s2
        change sumListMap (pflMktActiveAt p d mk post) pkeys + _ = sumListMap (pflMktActiveAt p d mk db) pkeys + _ at s3
        change sumListMap (pflMktPosPnlAt p d mk post) pkeys + _ = sumListMap (pflMktPosPnlAt p d mk db) pkeys + _ at s4
        refine ⟨hMidEq.symm ▸ hM1, hNext.symm ▸ hMidEq.symm ▸ hM2, fun k a ha j hj hact => ?_,
          by omega, by omega, by omega, by omega⟩
        rw [hMidEq]
        by_cases eqP : k = pk
        · subst eqP
          cases Option.some.inj (hPPost.1.symm.trans ha.1)
          rcases hUpd.slot j hj with hEq | h0 | ⟨hMk, hMid⟩
          · rw [hEq] at hact ⊢
            exact hMBi k pPre hPPre j hj hact
          · exact absurd h0 hact
          · simp [hMk, hMid]
        · obtain ⟨old, ho, hlegs⟩ := (hPflOther k eqP).1 a ha
          rw [hlegs j hj] at hact ⊢
          exact hMBi k old ho j hj hact
      · obtain ⟨old, ho, heq⟩ := (hMktOther mk' eqM).1 m' hm'
        obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk' old ho
        have hMidNe : (mktOf old).marketId ≠ (mktOf mPre).marketId := fun he => eqM (hMdm mk' mk old mPre ho hMPre he)
        have otherEq (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b)
            (hpEq : g pPost = g pPre) :=
          sumListMap_congr (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g post)
            (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g db) pkeys fun k _ =>
              if eqP : k = pk then by
                subst eqP
                rw [pflAt_of_live hPPost, pflAt_of_live hPPre, hpEq]
              else pflAt_eq_of_bij hg (hPflOther k eqP)
        refine ⟨heq.1.symm ▸ h1, hNext.symm ▸ heq.1.symm ▸ h2, fun k a ha j hj hact => ?_,
          (otherEq (pflMktLong mk') (fun _ _ hl => pflSlotSum_congr hl) (hUpd.other mk' eqM).1).trans
            (hs1.trans (congrArg UInt64.toNat heq.2.1.symm)),
          (otherEq (pflMktShort mk') (fun _ _ hl => pflSlotSum_congr hl) (hUpd.other mk' eqM).2.1).trans
            (hs2.trans (congrArg UInt64.toNat heq.2.2.1.symm)),
          (otherEq (pflMktActive mk') (fun _ _ hl => pflSlotSum_congr hl) (hUpd.other mk' eqM).2.2.1).trans
            (hs3.trans (congrArg UInt64.toNat heq.2.2.2.1.symm)),
          (otherEq (pflMktPosPnl mk') (fun _ _ hl => pflSlotSum_congr hl) (hUpd.other mk' eqM).2.2.2).trans
            (hs4.trans (congrArg UInt64.toNat heq.2.2.2.2.1.symm))⟩
        rw [heq.1]
        by_cases eqP : k = pk
        · subst eqP
          cases Option.some.inj (hPPost.1.symm.trans ha.1)
          rcases hUpd.slot j hj with hEq | h0 | ⟨hMk, hMid⟩
          · rw [hEq] at hact ⊢
            exact hbi k pPre hPPre j hj hact
          · exact absurd h0 hact
          · rw [hMk, hMid]
            exact ⟨fun h => absurd h.symm eqM, fun h => absurd h.symm hMidNe⟩
        · obtain ⟨pold, hpo, hlegs⟩ := (hPflOther k eqP).1 a ha
          rw [hlegs j hj] at hact ⊢
          exact hbi k pold hpo j hj hact⟩

#print axioms MarketBookInv.of_single_mkt_update
#print axioms MarketBookInv.of_single_mp_update

end Percolator.Verify.TypedMarketBookTransport2

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTransport2."
