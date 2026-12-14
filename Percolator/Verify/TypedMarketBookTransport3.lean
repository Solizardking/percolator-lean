import Percolator.Verify.TypedMarketBookTransport2

/-! AccountDb multi-market transport (`of_multi_mp_update`, `pflSlotSum_single_slot`) for `MarketBookInv`. -/

namespace Percolator.Verify.TypedMarketBookTransport3

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 Classical

/-- `sumListMap` equals `(l.map f).sum`. -/
theorem sumListMap_eq_list_sum {α : Type} (f : α → Nat) (l : List α) :
    sumListMap f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih => simp [sumListMap, ih]

/-- Single-slot update formula for `pflSlotSum` when only slot `idx < 8` changes. -/
theorem pflSlotSum_single_slot {f : Leg → Nat} {a b : ChainAcct} {idx : Nat} (hi : idx < 8)
    (hOther : ∀ j < 8, j ≠ idx → legOf b j = legOf a j) :
    pflSlotSum f b + f (legOf a idx) = pflSlotSum f a + f (legOf b idx) := by
  unfold pflSlotSum
  have hupd := sumListMap_update_nodup (fun j => f (legOf a j)) (List.range 8) idx (f (legOf b idx))
    List.nodup_range (List.mem_range.mpr hi)
  have heq := sumListMap_congr (fun j => f (legOf b j))
    (fun j => if j = idx then f (legOf b idx) else f (legOf a j)) (List.range 8) fun j hj => by
      by_cases h : j = idx
      · simp [h]
      · simp [h, hOther j (List.mem_range.mp hj) h]
  rw [sumListMap_eq_list_sum, sumListMap_eq_list_sum] at hupd heq
  omega

/-- Helper: `ResidualSum` across a list of distinct updated markets. -/
theorem ResidualSum.of_multi_update {p d : Pubkey} {db post : AccountDb}
    (h : ResidualSum p db d) (mks : List Pubkey) (hndM : mks.Nodup)
    (cover : ∀ k a, MarketAt p d post k a → k ∈ mks ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ∉ mks → residualCreditAt p d post k = residualCreditAt p d db k)
    (delta : (dexOf (post.acctOrEmpty d)).totalResidual.toNat + sumListMap (residualCreditAt p d db) mks =
      (dexOf (db.acctOrEmpty d)).totalResidual.toNat + sumListMap (residualCreditAt p d post) mks) :
    ResidualSum p post d := by
  obtain ⟨keys0, nd0, cov0, sum0⟩ := h
  have extend : ∀ (ms : List Pubkey), ms.Nodup →
      ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k ∈ ms, k ∈ keys) ∧
        (∀ k a, MarketAt p d db k a → k ∈ keys) ∧
        sumListMap (residualCreditAt p d db) keys = (dexOf (db.acctOrEmpty d)).totalResidual.toNat := by
    intro ms
    induction ms with
    | nil => exact fun _ => ⟨keys0, nd0, (fun _ hm => by cases hm), cov0, sum0⟩
    | cons m ms ih =>
      intro hnd
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨ks, ksNd, ksMs, ksCov, ksSum⟩ := ih hnd'
      by_cases mem : m ∈ ks
      · exact ⟨ks, ksNd, fun k hk => (List.mem_cons.mp hk).elim (· ▸ mem) (ksMs k), ksCov, ksSum⟩
      · have z : residualCreditAt p d db m = 0 := by
          unfold residualCreditAt accountCreditAt
          cases ha : db.accts m with
          | none => rfl
          | some a => exact ite_eq_right fun hl => mem (ksCov m a ⟨ha, hl⟩)
        exact ⟨m :: ks, List.nodup_cons.mpr ⟨mem, ksNd⟩,
          fun k hk => (List.mem_cons.mp hk).elim (· ▸ List.mem_cons_self ..)
            fun h' => List.mem_cons_of_mem _ (ksMs k h'),
          fun k a live => List.mem_cons_of_mem _ (ksCov k a live), by simp [sumListMap, z, ksSum]⟩
  obtain ⟨ks, ksNd, ksMks, ksCov, ksSum⟩ := extend mks hndM
  have splitSum : ∀ (f1 f2 : Pubkey → Nat) (ms : List Pubkey), ms.Nodup → (∀ k ∈ ms, k ∈ ks) →
      (∀ k, k ∉ ms → f2 k = f1 k) →
      sumListMap f2 ks + sumListMap f1 ms = sumListMap f1 ks + sumListMap f2 ms := by
    intro f1 f2 ms
    induction ms generalizing f1 with
    | nil =>
      intro _ _ hEq
      simp only [sumListMap, Nat.add_zero]
      exact sumListMap_congr f2 f1 ks fun k _ => hEq k (by simp)
    | cons m ms ih =>
      intro hnd hsub hEq
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      let fm : Pubkey → Nat := fun k => if k = m then f2 m else f1 k
      have hfm0 : fm m = f2 m := ite_eq_left rfl
      have step1 : sumListMap fm ks + f1 m = sumListMap f1 ks + f2 m := by
        have s : sumListMap fm ks + f1 m = sumListMap f1 ks + fm m :=
          sumListMap_single_delta ksNd (hsub m (List.mem_cons_self ..)) fun k ne => ite_eq_right ne
        rwa [hfm0] at s
      have step2 := ih fm hnd' (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) fun k hk => by
        by_cases hm : k = m
        · exact hm ▸ hfm0.symm
        · exact (hEq k (by simp [hm, hk])).trans (ite_eq_right hm).symm
      have hfm : sumListMap fm ms = sumListMap f1 ms :=
        sumListMap_congr fm f1 ms fun k hk => ite_eq_right fun (eq : k = m) => hnot (eq ▸ hk)
      rw [hfm] at step2
      simp only [sumListMap] at step2 ⊢
      omega
  have hSp := splitSum (residualCreditAt p d db) (residualCreditAt p d post) mks hndM ksMks other
  refine ⟨ks, ksNd, fun k a live => ?_, by omega⟩
  rcases cover k a live with hm | ⟨old, ho⟩
  · exact ksMks k hm
  · exact ksCov k old ho

/-- One updated market entry in `of_multi_mp_update`. -/
structure MktUpdEntry (p d : Pubkey) (db post : AccountDb) (p1Pre p1Post p2Pre p2Post : ChainAcct) where
  key : Pubkey
  mPre : ChainAcct
  mPost : ChainAcct
  hPre : MarketAt p d db key mPre
  hPost : MarketAt p d post key mPost
  hResolved : ResolvedMktInv (mktOf mPost)
  hMidEq : (mktOf mPost).marketId = (mktOf mPre).marketId
  hDeltaL : (mktOf mPost).rawBasisLong.toNat + pflMktLong key p1Pre + pflMktLong key p2Pre =
    (mktOf mPre).rawBasisLong.toNat + pflMktLong key p1Post + pflMktLong key p2Post
  hDeltaS : (mktOf mPost).rawBasisShort.toNat + pflMktShort key p1Pre + pflMktShort key p2Pre =
    (mktOf mPre).rawBasisShort.toNat + pflMktShort key p1Post + pflMktShort key p2Post
  hDeltaA : (mktOf mPost).activeLegs.toNat + pflMktActive key p1Pre + pflMktActive key p2Pre =
    (mktOf mPre).activeLegs.toNat + pflMktActive key p1Post + pflMktActive key p2Post
  hDeltaP : (mktOf mPost).totalPosPnl.toNat + pflMktPosPnl key p1Pre + pflMktPosPnl key p2Pre =
    (mktOf mPre).totalPosPnl.toNat + pflMktPosPnl key p1Post + pflMktPosPnl key p2Post

/-- Multi-market portfolio leg-mutation obligations. -/
structure MultiPflUpdOk (p d : Pubkey) (db post : AccountDb) {p1Pre p1Post p2Pre p2Post : ChainAcct}
    (entries : List (MktUpdEntry p d db post p1Pre p1Post p2Pre p2Post)) (pPre pPost : ChainAcct) : Prop where
  wf : ∀ j < 8, LegWf (legOf pPost j)
  dm : PflDistinctMids pPost
  slot : ∀ j < 8, legOf pPost j = legOf pPre j ∨ (legOf pPost j).active = 0 ∨
    ∃ e ∈ entries, (legOf pPost j).market = e.key ∧ (legOf pPost j).marketId = (mktOf e.mPre).marketId
  other : ∀ mk', mk' ∉ entries.map MktUpdEntry.key →
    pflMktLong mk' pPost = pflMktLong mk' pPre ∧ pflMktShort mk' pPost = pflMktShort mk' pPre ∧
    pflMktActive mk' pPost = pflMktActive mk' pPre ∧ pflMktPosPnl mk' pPost = pflMktPosPnl mk' pPre

/-- Combinator 3: `k` distinct markets and two distinct portfolios `pk1 ≠ pk2` mutate. -/
theorem MarketBookInv.of_multi_mp_update {p d pk1 pk2 : Pubkey} {db post : AccountDb}
    {p1Pre p1Post p2Pre p2Post : ChainAcct}
    (entries : List (MktUpdEntry p d db post p1Pre p1Post p2Pre p2Post))
    (h : MarketBookInv p d db) (hneP : pk1 ≠ pk2) (hndE : (entries.map MktUpdEntry.key).Nodup)
    (hNext : (dexOf (post.acctOrEmpty d)).nextMarketId = (dexOf (db.acctOrEmpty d)).nextMarketId)
    (hP1Pre : PortfolioAt p d db pk1 p1Pre) (hP1Post : PortfolioAt p d post pk1 p1Post)
    (hP2Pre : PortfolioAt p d db pk2 p2Pre) (hP2Post : PortfolioAt p d post pk2 p2Post)
    (hMktOther : ∀ k, k ∉ entries.map MktUpdEntry.key → MktBijAt p d db post k)
    (hPflOther : ∀ k, k ≠ pk1 → k ≠ pk2 → PflBijAt p d db post k)
    (hResDelta : (dexOf (post.acctOrEmpty d)).totalResidual.toNat +
        (entries.map fun e => (mktOf e.mPre).realizedPool.toNat).sum =
      (dexOf (db.acctOrEmpty d)).totalResidual.toNat +
        (entries.map fun e => (mktOf e.mPost).realizedPool.toNat).sum)
    (hUpd1 : MultiPflUpdOk p d db post entries p1Pre p1Post)
    (hUpd2 : MultiPflUpdOk p d db post entries p2Pre p2Post) :
    MarketBookInv p d post := by
  obtain ⟨hRS, hRes, ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩⟩ := h
  have hEntryLookup {k} (hk : k ∈ entries.map MktUpdEntry.key) : ∃ e ∈ entries, e.key = k :=
    List.mem_map.mp hk
  have hMktBack (k : Pubkey) (a : ChainAcct) (ha : MarketAt p d post k a) :
      ∃ old, MarketAt p d db k old ∧ (mktOf a).marketId = (mktOf old).marketId := by
    by_cases hm : k ∈ entries.map MktUpdEntry.key
    · obtain ⟨e, _, rfl⟩ := hEntryLookup hm
      cases Option.some.inj (e.hPost.1.symm.trans ha.1)
      exact ⟨e.mPre, e.hPre, e.hMidEq⟩
    · exact ((hMktOther k hm).1 a ha).imp fun _ ho => ⟨ho.1, ho.2.1⟩
  have hMktFwd (k : Pubkey) (old : ChainAcct) (ho : MarketAt p d db k old) : ∃ a, MarketAt p d post k a := by
    by_cases hm : k ∈ entries.map MktUpdEntry.key
    · obtain ⟨e, _, rfl⟩ := hEntryLookup hm
      exact ⟨e.mPost, e.hPost⟩
    · exact ((hMktOther k hm).2 old ho).imp fun _ ha => ha.1
  have hResMap (sel : MktUpdEntry p d db post p1Pre p1Post p2Pre p2Post → ChainAcct) (s : AccountDb)
      (hSel : ∀ e ∈ entries, MarketAt p d s e.key (sel e)) :
      sumListMap (residualCreditAt p d s) (entries.map MktUpdEntry.key) =
        (entries.map fun e => (mktOf (sel e)).realizedPool.toNat).sum := by
    rw [sumListMap_eq_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun e he => by
      have hm := hSel e he
      rw [Function.comp_apply, resCredit_lookup hm.1, ite_eq_left hm.2])
  have hRes' : ResidualSum p post d := ResidualSum.of_multi_update hRS (entries.map MktUpdEntry.key) hndE
    (fun k a ha => if hm : k ∈ entries.map MktUpdEntry.key then Or.inl hm
      else Or.inr (((hMktOther k hm).1 a ha).imp fun _ ho => ho.1))
    (fun k hnot => resAt_eq_of_bij (hMktOther k hnot))
    (by
      rw [hResMap (fun e => e.mPre) db (fun e _ => e.hPre), hResMap (fun e => e.mPost) post (fun e _ => e.hPost)]
      exact hResDelta)
  have hAllRes' : AllMarketsResolvedInv p d post := fun k a ha => by
    by_cases hm : k ∈ entries.map MktUpdEntry.key
    · obtain ⟨e, _, rfl⟩ := hEntryLookup hm
      cases Option.some.inj (e.hPost.1.symm.trans ha.1)
      exact e.hResolved
    · exact ((hMktOther k hm).1 a ha).elim fun old ho => ho.2.2.2.2.2.2.2 (hRes k old ho.1)
  have hP1Mem : pk1 ∈ pkeys := pcov pk1 p1Pre hP1Pre
  have hP2Mem : pk2 ∈ pkeys := pcov pk2 p2Pre hP2Pre
  have hPflStep : ∀ {pk pPre pPost}, PortfolioAt p d db pk pPre →
      MultiPflUpdOk p d db post entries pPre pPost →
      (∀ j < 8, LegWf (legOf pPost j)) ∧ PflDistinctMids pPost ∧
      (∀ j < 8, (legOf pPost j).active ≠ 0 →
        0 < (legOf pPost j).marketId.toNat ∧
        (legOf pPost j).marketId.toNat < (dexOf (post.acctOrEmpty d)).nextMarketId.toNat ∧
        ∃ m, MarketAt p d post (legOf pPost j).market m) := fun {pk pPre pPost} hPre hUpd => by
    refine ⟨hUpd.wf, hUpd.dm, fun j hj hact => ?_⟩
    rcases hUpd.slot j hj with hEq | h0 | ⟨e, _, hMk, hMid⟩
    · rw [hEq] at hact ⊢
      obtain ⟨h1, h2, m, hm⟩ := (hPfl pk pPre hPre).2.2 j hj hact
      exact ⟨h1, hNext.symm ▸ h2, hMktFwd _ m hm⟩
    · exact absurd h0 hact
    · obtain ⟨h1, h2, _⟩ := hMkt e.key e.mPre e.hPre
      exact ⟨hMid.symm ▸ h1, hNext.symm ▸ hMid.symm ▸ h2, e.mPost, hMk.symm ▸ e.hPost⟩
  have hSlotBi : ∀ {mk' mOld pk pPre pPost}, MarketAt p d db mk' mOld → PortfolioAt p d db pk pPre →
      MultiPflUpdOk p d db post entries pPre pPost → ∀ j < 8, (legOf pPost j).active ≠ 0 →
      ((legOf pPost j).market = mk' ↔ (legOf pPost j).marketId = (mktOf mOld).marketId) :=
    fun {mk' mOld pk pPre pPost} hMOld hPre hUpd j hj hact => by
      rcases hUpd.slot j hj with hEq | h0 | ⟨e, _, hMk, hMid⟩
      · rw [hEq] at hact ⊢
        exact (hMkt mk' mOld hMOld).2.2.1 pk pPre hPre j hj hact
      · exact absurd h0 hact
      · rw [hMk, hMid]
        exact ⟨fun he => by
            subst he
            cases Option.some.inj (e.hPre.1.symm.trans hMOld.1)
            rfl,
          fun hm => hMdm e.key mk' e.mPre mOld e.hPre hMOld hm⟩
  refine ⟨hRes', hAllRes', pkeys, pnd,
    fun k a ha => if e1 : k = pk1 then e1 ▸ hP1Mem else if e2 : k = pk2 then e2 ▸ hP2Mem
      else ((hPflOther k e1 e2).1 a ha).elim fun old ho => pcov k old ho.1,
    fun mk1 mk2 m1 m2 h1 h2 heq => by
      obtain ⟨o1, ho1, e1⟩ := hMktBack mk1 m1 h1
      obtain ⟨o2, ho2, e2⟩ := hMktBack mk2 m2 h2
      exact hMdm mk1 mk2 o1 o2 ho1 ho2 (e1.symm.trans (heq.trans e2)),
    fun k a ha => by
      by_cases e1 : k = pk1
      · subst e1
        cases Option.some.inj (hP1Post.1.symm.trans ha.1)
        exact hPflStep hP1Pre hUpd1
      by_cases e2 : k = pk2
      · subst e2
        cases Option.some.inj (hP2Post.1.symm.trans ha.1)
        exact hPflStep hP2Pre hUpd2
      obtain ⟨old, ho, hlegs⟩ := (hPflOther k e1 e2).1 a ha
      obtain ⟨hwf, hdm, hbd⟩ := hPfl k old ho
      refine ⟨fun j hj => (hlegs j hj).symm ▸ hwf j hj, fun i j hi hj => by
          rw [hlegs i hi, hlegs j hj]
          exact hdm i j hi hj,
        fun j hj hact => ?_⟩
      rw [hlegs j hj] at hact ⊢
      obtain ⟨h1, h2, m, hm⟩ := hbd j hj hact
      exact ⟨h1, hNext.symm ▸ h2, hMktFwd _ m hm⟩,
    fun mk' m' hm' => by
      have biHelper : ∀ mOld, MarketAt p d db mk' mOld → (mktOf m').marketId = (mktOf mOld).marketId →
          ∀ k a, PortfolioAt p d post k a → ∀ j < 8, (legOf a j).active ≠ 0 →
          ((legOf a j).market = mk' ↔ (legOf a j).marketId = (mktOf m').marketId) := by
        intro mOld hMOld hMid k a ha j hj hact
        rw [hMid]
        by_cases e1 : k = pk1
        · subst e1
          cases Option.some.inj (hP1Post.1.symm.trans ha.1)
          exact hSlotBi hMOld hP1Pre hUpd1 j hj hact
        by_cases e2 : k = pk2
        · subst e2
          cases Option.some.inj (hP2Post.1.symm.trans ha.1)
          exact hSlotBi hMOld hP2Pre hUpd2 j hj hact
        obtain ⟨old, ho, hlegs⟩ := (hPflOther k e1 e2).1 a ha
        rw [hlegs j hj] at hact ⊢
        exact (hMkt mk' mOld hMOld).2.2.1 k old ho j hj hact
      by_cases hm : mk' ∈ entries.map MktUpdEntry.key
      · obtain ⟨e, _, rfl⟩ := hEntryLookup hm
        cases Option.some.inj (e.hPost.1.symm.trans hm'.1)
        obtain ⟨h1, h2, _, hs1, hs2, hs3, hs4⟩ := hMkt e.key e.mPre e.hPre
        have td (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b) :
            sumListMap (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g post) pkeys +
              g p1Pre + g p2Pre =
            sumListMap (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g db) pkeys +
              g p1Post + g p2Post := by
          have s := sumListMap_two_delta pnd hP1Mem hP2Mem hneP fun k n1 n2 =>
            pflAt_eq_of_bij (f := g) hg (hPflOther k n1 n2)
          rwa [pflAt_of_live hP1Pre, pflAt_of_live hP1Post, pflAt_of_live hP2Pre, pflAt_of_live hP2Post] at s
        have s1 := td (pflMktLong e.key) fun _ _ hl => pflSlotSum_congr hl
        have s2 := td (pflMktShort e.key) fun _ _ hl => pflSlotSum_congr hl
        have s3 := td (pflMktActive e.key) fun _ _ hl => pflSlotSum_congr hl
        have s4 := td (pflMktPosPnl e.key) fun _ _ hl => pflSlotSum_congr hl
        simp only [pflMktLongAt, pflMktShortAt, pflMktActiveAt, pflMktPosPnlAt] at hs1 hs2 hs3 hs4 ⊢
        have ⟨d1, d2, d3, d4⟩ := And.intro e.hDeltaL (And.intro e.hDeltaS (And.intro e.hDeltaA e.hDeltaP))
        exact ⟨e.hMidEq.symm ▸ h1, hNext.symm ▸ e.hMidEq.symm ▸ h2, biHelper e.mPre e.hPre e.hMidEq,
          by omega, by omega, by omega, by omega⟩
      · obtain ⟨old, ho, heq⟩ := (hMktOther mk' hm).1 m' hm'
        obtain ⟨h1, h2, _, hs1, hs2, hs3, hs4⟩ := hMkt mk' old ho
        have oEq (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b)
            (hp1 : g p1Post = g p1Pre) (hp2 : g p2Post = g p2Pre) :=
          sumListMap_congr (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g post)
            (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g db) pkeys fun k _ =>
              if e1 : k = pk1 then e1 ▸ by rw [pflAt_of_live hP1Post, pflAt_of_live hP1Pre, hp1]
              else if e2 : k = pk2 then e2 ▸ by rw [pflAt_of_live hP2Post, pflAt_of_live hP2Pre, hp2]
              else pflAt_eq_of_bij hg (hPflOther k e1 e2)
        have hC {f : Leg → Nat} (a b : ChainAcct) (hl : ∀ j < 8, legOf a j = legOf b j) :
            pflSlotSum f a = pflSlotSum f b := pflSlotSum_congr hl
        have hO1 := hUpd1.other mk' hm
        have hO2 := hUpd2.other mk' hm
        exact ⟨heq.1.symm ▸ h1, hNext.symm ▸ heq.1.symm ▸ h2, biHelper old ho heq.1,
          (oEq _ hC hO1.1 hO2.1).trans (hs1.trans (congrArg UInt64.toNat heq.2.1.symm)),
          (oEq _ hC hO1.2.1 hO2.2.1).trans (hs2.trans (congrArg UInt64.toNat heq.2.2.1.symm)),
          (oEq _ hC hO1.2.2.1 hO2.2.2.1).trans (hs3.trans (congrArg UInt64.toNat heq.2.2.2.1.symm)),
          (oEq _ hC hO1.2.2.2 hO2.2.2.2).trans (hs4.trans (congrArg UInt64.toNat heq.2.2.2.2.1.symm))⟩⟩

end Percolator.Verify.TypedMarketBookTransport3

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTransport3."
