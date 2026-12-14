import Percolator.Verify.TypedMarketBookBase

/-!
# AccountDb Transport Combinators Part 1 for `MarketBookInv` (Issue #146)

Provides slot-sum helpers, `MktBookEq`, `of_preserved_fields`, and `of_single_mkt_update`.
-/

namespace Percolator.Verify.TypedMarketBookTransport

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport TypedMarketBookBase Classical

theorem pflSlotSum_congr {f : Leg → Nat} {a b : ChainAcct}
    (h : ∀ j < 8, legOf a j = legOf b j) : pflSlotSum f a = pflSlotSum f b :=
  congrArg List.sum (List.map_congr_left fun j hj => congrArg f (h j (List.mem_range.mp hj)))

theorem pflMkt_eq_of_legs {mk : Pubkey} {a b : ChainAcct} (h : ∀ j < 8, legOf a j = legOf b j) :
    pflMktLong mk a = pflMktLong mk b ∧ pflMktShort mk a = pflMktShort mk b ∧
    pflMktActive mk a = pflMktActive mk b ∧ pflMktPosPnl mk a = pflMktPosPnl mk b :=
  ⟨pflSlotSum_congr h, pflSlotSum_congr h, pflSlotSum_congr h, pflSlotSum_congr h⟩

theorem pflMkt_zero_of_all_inactive {mk : Pubkey} {a : ChainAcct}
    (h : ∀ j < 8, (legOf a j).active = 0) :
    pflMktLong mk a = 0 ∧ pflMktShort mk a = 0 ∧ pflMktActive mk a = 0 ∧ pflMktPosPnl mk a = 0 := by
  have hz : ∀ (f : Leg → Nat), (∀ L, L.active = 0 → f L = 0) → pflSlotSum f a = 0 := by
    intro f hf
    unfold pflSlotSum
    have heq : (List.range 8).map (fun j => f (legOf a j)) = (List.range 8).map (fun _ => 0) :=
      List.map_congr_left fun j hj => hf _ (h j (List.mem_range.mp hj))
    rw [heq]
    decide
  exact ⟨hz _ fun L h0 => by simp [slotLong, h0], hz _ fun L h0 => by simp [slotShort, h0],
    hz _ fun L h0 => by simp [slotActive, h0], hz _ fun L h0 => by simp [slotPosPnl, h0]⟩

theorem pflAt_lookup {p d : Pubkey} {f : ChainAcct → Nat} {db : AccountDb} {k : Pubkey} {a : ChainAcct}
    (ha : db.accts k = some a) :
    accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) f db k =
      if IsPflAcct p a ∧ (pflOf a).dex = d then f a else 0 := by
  unfold accountCreditAt
  rw [ha]
  by_cases hl : IsPflAcct p a ∧ (pflOf a).dex = d
  · simp [hl]
  · simp [hl]

theorem pflAt_zero_of_not_live {p d : Pubkey} {f : ChainAcct → Nat} {db : AccountDb} {k : Pubkey}
    (h : ∀ a, ¬ PortfolioAt p d db k a) :
    accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) f db k = 0 := by
  unfold accountCreditAt
  cases ha : db.accts k with
  | none => rfl
  | some a =>
    have hno : ¬ (IsPflAcct p a ∧ (pflOf a).dex = d) := fun hl => h a ⟨ha, hl⟩
    simp [hno]

theorem pflAt_of_live {p d : Pubkey} {f : ChainAcct → Nat} {db : AccountDb} {k : Pubkey} {a : ChainAcct}
    (hl : PortfolioAt p d db k a) :
    accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) f db k = f a := by
  rw [pflAt_lookup hl.1, ite_eq_left hl.2]

theorem sumListMap_single_delta {f1 f2 : Pubkey → Nat} {ks : List Pubkey} {k0 : Pubkey}
    (nd : ks.Nodup) (mem : k0 ∈ ks) (other : ∀ k, k ≠ k0 → f2 k = f1 k) :
    sumListMap f2 ks + f1 k0 = sumListMap f1 ks + f2 k0 := by
  have upd := sumListMap_update_nodup f1 ks k0 (f2 k0) nd mem
  have eq := sumListMap_congr f2 (fun k => if k = k0 then f2 k0 else f1 k) ks fun k _ => by
    by_cases h : k = k0
    · simp [h]
    · simp [h, other k h]
  omega

theorem sumListMap_two_delta {f1 f2 : Pubkey → Nat} {ks : List Pubkey} {k1 k2 : Pubkey}
    (nd : ks.Nodup) (m1 : k1 ∈ ks) (m2 : k2 ∈ ks) (hne : k1 ≠ k2)
    (other : ∀ k, k ≠ k1 → k ≠ k2 → f2 k = f1 k) :
    sumListMap f2 ks + f1 k1 + f1 k2 = sumListMap f1 ks + f2 k1 + f2 k2 := by
  let fm : Pubkey → Nat := fun k => if k = k1 then f2 k1 else f1 k
  have hfm1 : fm k1 = f2 k1 := ite_eq_left rfl
  have hfm2 : fm k2 = f1 k2 := ite_eq_right (Ne.symm hne)
  have s1 : sumListMap fm ks + f1 k1 = sumListMap f1 ks + fm k1 :=
    sumListMap_single_delta nd m1 fun k h => ite_eq_right h
  have s2 : sumListMap f2 ks + fm k2 = sumListMap fm ks + f2 k2 :=
    sumListMap_single_delta nd m2 fun k h => by
      by_cases h1 : k = k1
      · subst h1
        exact hfm1.symm
      · exact (other k h1 h).trans (ite_eq_right h1).symm
  rw [hfm1] at s1
  rw [hfm2] at s2
  omega

def MktBookEq (A B : Market) : Prop :=
  B.marketId = A.marketId ∧ B.rawBasisLong = A.rawBasisLong ∧ B.rawBasisShort = A.rawBasisShort ∧
  B.activeLegs = A.activeLegs ∧ B.totalPosPnl = A.totalPosPnl ∧ B.realizedPool = A.realizedPool ∧
  (ResolvedMktInv A → ResolvedMktInv B)

theorem MktBookEq.refl (A : Market) : MktBookEq A A := ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩

def MktBijAt (p d : Pubkey) (db post : AccountDb) (k : Pubkey) : Prop :=
  (∀ a, MarketAt p d post k a → ∃ old, MarketAt p d db k old ∧ MktBookEq (mktOf old) (mktOf a)) ∧
  (∀ old, MarketAt p d db k old → ∃ a, MarketAt p d post k a ∧ MktBookEq (mktOf old) (mktOf a))

def PflBijAt (p d : Pubkey) (db post : AccountDb) (k : Pubkey) : Prop :=
  (∀ a, PortfolioAt p d post k a → ∃ old, PortfolioAt p d db k old ∧ ∀ j < 8, legOf a j = legOf old j) ∧
  (∀ old, PortfolioAt p d db k old → ∃ a, PortfolioAt p d post k a ∧ ∀ j < 8, legOf a j = legOf old j)

theorem mktBij_of_framed {p d k : Pubkey} {db post : AccountDb} {D : Pubkey → Prop}
    (fr : CreditFrame db post D) (clean : ¬ D k) : MktBijAt p d db post k := by
  refine ⟨fun a ha => ?_, fun old ho => ?_⟩
  · cases h0 : db.accts k with
    | none =>
      have sz := (fr.absent k clean h0 a ha.1).2
      exact absurd (sz.symm.trans ha.2.1.2.1) (by decide)
    | some old =>
      obtain ⟨b, hb, ho, hd⟩ := fr.present k old clean h0
      cases Option.some.inj (hb.symm.trans ha.1)
      have hl : IsMktAcct p old ∧ (mktOf old).dex = d := by
        have hm := ha.2
        simp only [IsMktAcct, mktOf, ho, hd] at hm
        exact hm
      exact ⟨old, ⟨h0, hl⟩, by simpa only [mktOf, hd] using MktBookEq.refl (mktOf old)⟩
  · obtain ⟨b, hb, ho', hd⟩ := fr.present k old clean ho.1
    have hl : IsMktAcct p b ∧ (mktOf b).dex = d := by
      have hm := ho.2
      simp only [IsMktAcct, mktOf, ho', hd]
      exact hm
    exact ⟨b, ⟨hb, hl⟩, by simpa only [mktOf, hd] using MktBookEq.refl (mktOf old)⟩

theorem pflBij_of_framed {p d k : Pubkey} {db post : AccountDb} {D : Pubkey → Prop}
    (fr : CreditFrame db post D) (clean : ¬ D k) : PflBijAt p d db post k := by
  refine ⟨fun a ha => ?_, fun old ho => ?_⟩
  · cases h0 : db.accts k with
    | none =>
      have sz := (fr.absent k clean h0 a ha.1).2
      exact absurd (sz.symm.trans ha.2.1.2.1) (by decide)
    | some old =>
      obtain ⟨b, hb, ho, hd⟩ := fr.present k old clean h0
      cases Option.some.inj (hb.symm.trans ha.1)
      have hl : IsPflAcct p old ∧ (pflOf old).dex = d := by
        have hp := ha.2
        simp only [IsPflAcct, pflOf, ho, hd] at hp
        exact hp
      exact ⟨old, ⟨h0, hl⟩, fun j _ => by simp [legOf, hd]⟩
  · obtain ⟨b, hb, ho', hd⟩ := fr.present k old clean ho.1
    have hl : IsPflAcct p b ∧ (pflOf b).dex = d := by
      have hp := ho.2
      simp only [IsPflAcct, pflOf, ho', hd]
      exact hp
    exact ⟨b, ⟨hb, hl⟩, fun j _ => by simp [legOf, hd]⟩

theorem mktBij_of_sized {p d k : Pubkey} {db post : AccountDb} {a b : ChainAcct} {sz : Nat}
    (ha : db.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz) (ne : sz ≠ Market.size.toNat) :
    MktBijAt p d db post k :=
  ⟨fun x hx => by
      cases Option.some.inj (hb.symm.trans hx.1)
      exact absurd (sb.symm.trans hx.2.1.2.1) ne,
   fun x hx => by
      cases Option.some.inj (ha.symm.trans hx.1)
      exact absurd (sa.symm.trans hx.2.1.2.1) ne⟩

theorem pflBij_of_sized {p d k : Pubkey} {db post : AccountDb} {a b : ChainAcct} {sz : Nat}
    (ha : db.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz) (ne : sz ≠ portfolioLayout.totalSize.toNat) :
    PflBijAt p d db post k :=
  ⟨fun x hx => by
      cases Option.some.inj (hb.symm.trans hx.1)
      exact absurd (sb.symm.trans hx.2.1.2.1) ne,
   fun x hx => by
      cases Option.some.inj (ha.symm.trans hx.1)
      exact absurd (sa.symm.trans hx.2.1.2.1) ne⟩

theorem resAt_eq_of_bij {p d k : Pubkey} {db post : AccountDb} (hb : MktBijAt p d db post k) :
    residualCreditAt p d post k = residualCreditAt p d db k := by
  by_cases hp : ∃ a, MarketAt p d post k a
  · obtain ⟨a, ha⟩ := hp
    obtain ⟨old, hold, heq⟩ := hb.1 a ha
    rw [resCredit_lookup ha.1, resCredit_lookup hold.1, ite_eq_left ha.2, ite_eq_left hold.2, heq.2.2.2.2.2.1]
  · have h0 : ∀ old, ¬ MarketAt p d db k old := fun old hold =>
      let ⟨a, ha, _⟩ := hb.2 old hold
      hp ⟨a, ha⟩
    have zp : residualCreditAt p d post k = 0 := by
      unfold residualCreditAt accountCreditAt
      cases ha : post.accts k with
      | none => rfl
      | some a => exact ite_eq_right fun hl => hp ⟨a, ha, hl⟩
    have zd : residualCreditAt p d db k = 0 := by
      unfold residualCreditAt accountCreditAt
      cases ha : db.accts k with
      | none => rfl
      | some a => exact ite_eq_right fun hl => h0 a ⟨ha, hl⟩
    rw [zp, zd]

theorem pflAt_eq_of_bij {p d k : Pubkey} {f : ChainAcct → Nat} {db post : AccountDb}
    (hf : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → f a = f b) (hb : PflBijAt p d db post k) :
    accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) f post k =
      accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) f db k := by
  by_cases hp : ∃ a, PortfolioAt p d post k a
  · obtain ⟨a, ha⟩ := hp
    obtain ⟨old, hold, hlegs⟩ := hb.1 a ha
    rw [pflAt_of_live ha, pflAt_of_live hold, hf a old hlegs]
  · have h0 : ∀ old, ¬ PortfolioAt p d db k old := fun old hold =>
      let ⟨a, ha, _⟩ := hb.2 old hold
      hp ⟨a, ha⟩
    rw [pflAt_zero_of_not_live fun a ha => hp ⟨a, ha⟩, pflAt_zero_of_not_live h0]

/-- Combinator 1: all live markets and portfolios correspond 1-to-1 with unchanged book fields and legs. -/
theorem MarketBookInv.of_preserved_fields {p d : Pubkey} {db post : AccountDb}
    (h : MarketBookInv p d db)
    (hResDex : (dexOf (post.acctOrEmpty d)).totalResidual = (dexOf (db.acctOrEmpty d)).totalResidual)
    (hNext : (dexOf (db.acctOrEmpty d)).nextMarketId.toNat ≤ (dexOf (post.acctOrEmpty d)).nextMarketId.toNat)
    (hMktBij : ∀ k, MktBijAt p d db post k) (hPflBij : ∀ k, PflBijAt p d db post k) :
    MarketBookInv p d post := by
  obtain ⟨⟨mkeys, mnd, mcov, msum⟩, hRes, ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩⟩ := h
  refine ⟨⟨mkeys, mnd, fun k a ha => ((hMktBij k).1 a ha).elim fun old ho => mcov k old ho.1,
      by rw [sumListMap_congr _ _ mkeys fun k _ => resAt_eq_of_bij (hMktBij k), msum, hResDex]⟩,
    fun k a ha => ((hMktBij k).1 a ha).elim fun old ho => ho.2.2.2.2.2.2.2 (hRes k old ho.1),
    ⟨pkeys, pnd, fun k a ha => ((hPflBij k).1 a ha).elim fun old ho => pcov k old ho.1,
      fun mk1 mk2 m1 m2 h1 h2 heq => by
        obtain ⟨o1, ho1, e1⟩ := (hMktBij mk1).1 m1 h1
        obtain ⟨o2, ho2, e2⟩ := (hMktBij mk2).1 m2 h2
        exact hMdm mk1 mk2 o1 o2 ho1 ho2 (e1.1.symm.trans (heq.trans e2.1)),
      fun pk pA hp => by
        obtain ⟨old, hold, hlegs⟩ := (hPflBij pk).1 pA hp
        obtain ⟨hwf, hdm, hbd⟩ := hPfl pk old hold
        refine ⟨fun j hj => (hlegs j hj).symm ▸ hwf j hj, fun i j hi hj => by
            rw [hlegs i hi, hlegs j hj]
            exact hdm i j hi hj,
          fun j hj hact => ?_⟩
        rw [hlegs j hj] at hact ⊢
        obtain ⟨h1, h2, m, hm⟩ := hbd j hj hact
        obtain ⟨m', hm', _⟩ := (hMktBij _).2 m hm
        exact ⟨h1, Nat.lt_of_lt_of_le h2 hNext, m', hm'⟩,
      fun mk m hm => by
        obtain ⟨old, hold, heq⟩ := (hMktBij mk).1 m hm
        obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk old hold
        have pfEq (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b) :
            sumListMap (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g post) pkeys =
            sumListMap (accountCreditAt (fun x => IsPflAcct p x ∧ (pflOf x).dex = d) g db) pkeys :=
          sumListMap_congr _ _ pkeys fun k _ => pflAt_eq_of_bij hg (hPflBij k)
        refine ⟨heq.1.symm ▸ h1, Nat.lt_of_lt_of_le (heq.1.symm ▸ h2) hNext, fun pk pA hp j hj hact => ?_,
          (pfEq (pflMktLong mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs1.trans (congrArg UInt64.toNat heq.2.1.symm)),
          (pfEq (pflMktShort mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs2.trans (congrArg UInt64.toNat heq.2.2.1.symm)),
          (pfEq (pflMktActive mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs3.trans (congrArg UInt64.toNat heq.2.2.2.1.symm)),
          (pfEq (pflMktPosPnl mk) fun _ _ hl => pflSlotSum_congr hl).trans
            (hs4.trans (congrArg UInt64.toNat heq.2.2.2.2.1.symm))⟩
        obtain ⟨pold, hpold, hlegs⟩ := (hPflBij pk).1 pA hp
        rw [hlegs j hj] at hact ⊢
        rw [heq.1]
        exact hbi pk pold hpold j hj hact⟩⟩

#print axioms MarketBookInv.of_preserved_fields

end Percolator.Verify.TypedMarketBookTransport

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookTransport."
