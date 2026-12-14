import Percolator.Verify.TypedMarketBookInitPfl

/-!
# All Simple Lifecycle Ops Preserve `MarketBookInv` (Issue #146)

Handles `initPortfolio`, `createMarket`, and `closeAccount`, then combines with
`TypedMarketBookVault` and `TypedMarketBookSimple1` into `simple_preserves_marketBookInv`.
-/

namespace Percolator.Verify.TypedMarketBookSimple

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame
open TypedSimpleWire TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2
open TypedMarketBookTransport3 TypedMarketBookVault TypedMarketBookSimple1
open TypedMarketBookCreate TypedMarketBookCloseAux TypedChainSums.Transport

open TypedMarketBookInitPfl
export TypedMarketBookInitPfl (initPortfolio_preserves_marketBookInv)

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {t : SvmState}

theorem createMarket_preserves_marketBookInv (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (hNextPos : 0 < (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    0 < (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId.toNat := by
  obtain ⟨b, d, m, hd, hm, dl, sm, magic0, wi, wj, mem, rdDex, incNext, _, _⟩ := createMarket_effect bounds run
  obtain ⟨b', d', hd', hMktDex, hMktMid, hMktSt, hRL0, hRS0, hAL0, hPP0, hRP0⟩ := create_book_fields bounds run
  have hEqD : b'.dexKey = b.dexKey := rfl
  have hEqM : b'.mktData = b.mktData := rfl
  rw [hEqD] at hd' hMktDex
  rw [hEqM] at hMktDex hMktMid hMktSt hRL0 hRS0 hAL0 hPP0 hRP0
  cases Option.some.inj (hd'.symm.trans hd)
  have frame := mem.weaken (dirty01_slots b.tx (i := 0) (j := 1) (b.allNonDup 0) (b.allNonDup 1) hd hm dl.2.1 sm)
  have fr := TypedMarketSumsTransport.avoid_frame bounds frame
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0, 1])
      (dirty := fun k => k = b.dexKey ∨ k = b.mktKey) fun i hi => by
        rcases List.mem_cons.mp hi with e | e
        · exact Or.inl (congrArg b.tx.key (Fin.ext e))
        · exact Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp e))))
  have rd0 := (readback_of_header (b := b.tx) (i := 0) ⟨b.allNonDup 0, wi⟩
    (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 0))).1
  have rm1 := (readback_of_header (b := b.tx) (i := 1) ⟨b.allNonDup 1, wj⟩
    (b.tx.hdr_unchanged_of_inDirtyDataSlots frame (b.allNonDup 1))).1
  have oldD : b.tx.acct 0 = d := acctOrEmpty_eq_of_lookup hd
  have oldM : b.tx.acct 1 = m := acctOrEmpty_eq_of_lookup hm
  have hDPost : dexOf ((commitTx c metas signers t).acctOrEmpty b.dexKey) = Dex.read t b.dexData :=
    rd0.readStruct (svm_codec Dex) (by simpa only [oldD, dl.2.1] using Nat.le_refl Dex.size.toNat)
  have hMPost : mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey) = Market.read t b.mktData :=
    rm1.readStruct (svm_codec Market) (by simpa only [oldM, sm] using Nat.le_refl Market.size.toNat)
  have hRm1 : (commitTx c metas signers t).accts b.mktKey =
      some ((commitTx c metas signers t).acctOrEmpty b.mktKey) := rm1.lookup
  have hOldNoMkt : ∀ x, ¬ MarketAt w.progId w.dexKey c b.mktKey x := fun x hx => by
    cases Option.some.inj (hm.symm.trans hx.1)
    exact (by decide : MAGIC_MARKET ≠ 0) (hx.2.1.2.2.symm.trans magic0)
  have hDexNoMkt : ∀ a, ¬ MarketAt w.progId w.dexKey (commitTx c metas signers t) b.dexKey a := fun a ha => by
    obtain ⟨o, ho, _⟩ := (mktBij_of_sized hd rd0.lookup dl.2.1 (rd0.data_size_eq.trans (oldD ▸ dl.2.1))
      (by decide)).1 a ha
    cases Option.some.inj (hd.symm.trans ho.1)
    exact (by decide : Dex.size.toNat ≠ Market.size.toNat) (dl.2.1.symm.trans ho.2.1.2.1)
  have hPflBij : ∀ k, PflBijAt w.progId w.dexKey c (commitTx c metas signers t) k := fun k => by
    by_cases eqD : k = b.dexKey
    · subst k
      exact pflBij_of_sized hd rd0.lookup dl.2.1 (rd0.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide)
    by_cases eqM : k = b.mktKey
    · subst k
      exact pflBij_of_sized hm rm1.lookup sm (rm1.data_size_eq.trans (oldM ▸ sm)) (by decide)
    exact pflBij_of_framed fr (not_or.mpr ⟨eqD, eqM⟩)
  have hResDex : (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).totalResidual =
      (dexOf (c.acctOrEmpty w.dexKey)).totalResidual ∧
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat ≤
        (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId.toNat := by
    by_cases eqW : w.dexKey = b.dexKey
    · rw [eqW, hDPost, rdDex, acctOrEmpty_eq_of_lookup hd]
      exact ⟨rfl, by
        have := incNext
        rw [rdDex] at this
        omega⟩
    · have neM : w.dexKey ≠ b.mktKey := key_ne_dex b.tx 1 inv hm (sm ▸ by decide)
      have hDex := dex_unchanged_of_framed inv fr (not_or.mpr ⟨eqW, neM⟩)
      rw [hDex]
      exact ⟨rfl, Nat.le_refl _⟩
  obtain ⟨hRS, hRes, ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩⟩ := h
  have hRS' : ResidualSum w.progId (commitTx c metas signers t) w.dexKey :=
    hRS.of_single_update (key := b.mktKey)
      (fun k a ha => by
        by_cases eqM : k = b.mktKey
        · exact Or.inl eqM
        by_cases eqD : k = b.dexKey
        · subst k
          exact absurd ha (hDexNoMkt a)
        · exact Or.inr (((mktBij_of_framed fr (not_or.mpr ⟨eqD, eqM⟩)).1 a ha).imp fun _ ho => ho.1))
      (fun k ne => by
        by_cases eqD : k = b.dexKey
        · subst k
          exact resAt_eq_of_bij (mktBij_of_sized hd rd0.lookup dl.2.1
            (rd0.data_size_eq.trans (oldD ▸ dl.2.1)) (by decide))
        · exact resAt_eq_of_bij (mktBij_of_framed fr (not_or.mpr ⟨eqD, ne⟩)))
      (by
        rw [resCredit_lookup hm, resCredit_lookup hRm1, hResDex.1]
        have hno : ¬ (IsMktAcct w.progId m ∧ (mktOf m).dex = w.dexKey) := fun hl => hOldNoMkt m ⟨hm, hl⟩
        rw [ite_eq_right hno, hMPost, hRP0, UInt64.toNat_zero, ite_self])
  refine ⟨⟨hRS', fun k a ha => by
      by_cases eqM : k = b.mktKey
      · subst k
        cases Option.some.inj (hRm1.symm.trans ha.1)
        intro hSt
        rw [hMPost, hMktSt] at hSt
        exact absurd hSt (by decide)
      by_cases eqD : k = b.dexKey
      · subst k
        exact absurd ha (hDexNoMkt a)
      · exact ((mktBij_of_framed fr (not_or.mpr ⟨eqD, eqM⟩)).1 a ha).elim fun o ho => ho.2.2.2.2.2.2.2 (hRes k o ho.1),
    pkeys, pnd, fun k a ha => ((hPflBij k).1 a ha).elim fun o ho => pcov k o ho.1,
    fun mk1 mk2 m1 m2 h1 h2 heq => by
      have hMidInfo (mk : Pubkey) (a : ChainAcct) (ha : MarketAt w.progId w.dexKey (commitTx c metas signers t) mk a) :
          (mk = b.mktKey ∧ (mktOf a).marketId = (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId) ∨
          (∃ o, MarketAt w.progId w.dexKey c mk o ∧ (mktOf a).marketId = (mktOf o).marketId) := by
        by_cases eqM : mk = b.mktKey
        · subst mk
          cases Option.some.inj (hRm1.symm.trans ha.1)
          have hW : b.dexKey = w.dexKey := by
            have := ha.2.2
            rw [hMPost, hMktDex] at this
            exact this
          exact Or.inl ⟨rfl, by rw [hMPost, hMktMid, ← hW, acctOrEmpty_eq_of_lookup hd]⟩
        by_cases eqD : mk = b.dexKey
        · subst mk
          exact absurd ha (hDexNoMkt a)
        · exact Or.inr (((mktBij_of_framed fr (not_or.mpr ⟨eqD, eqM⟩)).1 a ha).imp fun _ ho => ⟨ho.1, ho.2.1⟩)
      rcases hMidInfo mk1 m1 h1 with ⟨rfl, hm1⟩ | ⟨o1, ho1, e1⟩
      · rcases hMidInfo mk2 m2 h2 with ⟨rfl, _⟩ | ⟨o2, ho2, e2⟩
        · rfl
        · have hlt := (hMkt mk2 o2 ho2).2.1
          have := congrArg UInt64.toNat (hm1.symm.trans (heq.trans e2))
          omega
      · rcases hMidInfo mk2 m2 h2 with ⟨rfl, hm2⟩ | ⟨o2, ho2, e2⟩
        · have hlt := (hMkt mk1 o1 ho1).2.1
          have := congrArg UInt64.toNat (e1.symm.trans (heq.trans hm2))
          omega
        · exact hMdm mk1 mk2 o1 o2 ho1 ho2 (e1.symm.trans (heq.trans e2)),
    fun pk pA hp => by
      obtain ⟨o, ho, hlegs⟩ := (hPflBij pk).1 pA hp
      obtain ⟨hwf, hdm, hbd⟩ := hPfl pk o ho
      refine ⟨fun j hj => (hlegs j hj).symm ▸ hwf j hj, fun i j hi hj => by
          rw [hlegs i hi, hlegs j hj]
          exact hdm i j hi hj,
        fun j hj hact => ?_⟩
      rw [hlegs j hj] at hact ⊢
      obtain ⟨h1, h2, mo, hmo⟩ := hbd j hj hact
      have neM : (legOf o j).market ≠ b.mktKey := fun eq => hOldNoMkt mo (eq ▸ hmo)
      have neD : (legOf o j).market ≠ b.dexKey := fun eq => by
        cases Option.some.inj (hd.symm.trans (eq ▸ hmo.1))
        exact (by decide : Dex.size.toNat ≠ Market.size.toNat) (dl.2.1.symm.trans hmo.2.1.2.1)
      obtain ⟨m', hm', _⟩ := (mktBij_of_framed fr (not_or.mpr ⟨neD, neM⟩)).2 mo hmo
      exact ⟨h1, Nat.lt_of_lt_of_le h2 hResDex.2, m', hm'⟩,
    fun mk' m' hm' => by
      by_cases eqM : mk' = b.mktKey
      · subst mk'
        cases Option.some.inj (hRm1.symm.trans hm'.1)
        have hW : b.dexKey = w.dexKey := by
          have := hm'.2.2
          rw [hMPost, hMktDex] at this
          exact this
        have hMidW : (mktOf ((commitTx c metas signers t).acctOrEmpty b.mktKey)).marketId =
            (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
          rw [hMPost, hMktMid, ← hW, acctOrEmpty_eq_of_lookup hd]
        have hNoLeg (pk : Pubkey) (pA : ChainAcct)
            (hp : PortfolioAt w.progId w.dexKey (commitTx c metas signers t) pk pA)
            (j : Nat) (hj : j < 8) (hact : (legOf pA j).active ≠ 0) :
            (legOf pA j).market ≠ b.mktKey ∧ (legOf pA j).marketId ≠ (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
          obtain ⟨o, ho, hlegs⟩ := (hPflBij pk).1 pA hp
          rw [hlegs j hj] at hact ⊢
          obtain ⟨_, hlt, mo, hmo⟩ := (hPfl pk o ho).2.2 j hj hact
          exact ⟨fun eq => hOldNoMkt mo (eq ▸ hmo), fun eq => by
            have := congrArg UInt64.toNat eq
            omega⟩
        have hSum0 (f : Leg → Nat) (hf : ∀ L, L.active = 0 ∨ L.market ≠ b.mktKey → f L = 0) :
            sumListMap (accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey)
              (pflSlotSum f) (commitTx c metas signers t)) pkeys = 0 := by
          have hz : sumListMap (fun _ => 0) pkeys = 0 := by
            have go : ∀ xs : List Pubkey, sumListMap (fun _ => 0) xs = 0 := fun xs => by
              induction xs with
              | nil => rfl
              | cons _ _ ih =>
                unfold sumListMap
                omega
            exact go pkeys
          rw [← hz]
          refine sumListMap_congr _ _ pkeys fun pk _ => ?_
          by_cases hlive : ∃ pA, PortfolioAt w.progId w.dexKey (commitTx c metas signers t) pk pA
          · obtain ⟨pA, hpA⟩ := hlive
            rw [pflAt_of_live hpA]
            unfold pflSlotSum
            have heq : (List.range 8).map (fun j => f (legOf pA j)) = (List.range 8).map (fun _ => 0) :=
              List.map_congr_left fun j hj => by
                by_cases ha : (legOf pA j).active = 0
                · exact hf _ (.inl ha)
                · exact hf _ (.inr (hNoLeg pk pA hpA j (List.mem_range.mp hj) ha).1)
            rw [heq]
            decide
          · exact pflAt_zero_of_not_live fun pA hpA => hlive ⟨pA, hpA⟩
        have hLtNext : (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId.toNat <
            (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId.toNat := by
          rw [← hW, hDPost, incNext, acctOrEmpty_eq_of_lookup hd]
          omega
        refine ⟨hMidW.symm ▸ hNextPos, hMidW.symm ▸ hLtNext, fun pk pA hp j hj hact => by
            have ⟨h1, h2⟩ := hNoLeg pk pA hp j hj hact
            rw [hMidW]
            exact ⟨fun e => absurd e h1, fun e => absurd e h2⟩,
          (hSum0 (slotLong b.mktKey) fun L h => h.elim (fun h0 => by simp [slotLong, h0])
            (fun hne => by simp [slotLong, hne])).trans (by
              rw [hMPost, hRL0]
              rfl),
          (hSum0 (slotShort b.mktKey) fun L h => h.elim (fun h0 => by simp [slotShort, h0])
            (fun hne => by simp [slotShort, hne])).trans (by
              rw [hMPost, hRS0]
              rfl),
          (hSum0 (slotActive b.mktKey) fun L h => h.elim (fun h0 => by simp [slotActive, h0])
            (fun hne => by simp [slotActive, hne])).trans (by
              rw [hMPost, hAL0]
              rfl),
          (hSum0 (slotPosPnl b.mktKey) fun L h => h.elim (fun h0 => by simp [slotPosPnl, h0])
            (fun hne => by simp [slotPosPnl, hne])).trans (by
              rw [hMPost, hPP0]
              rfl)⟩
      by_cases eqD : mk' = b.dexKey
      · subst mk'
        exact absurd hm' (hDexNoMkt m')
      · obtain ⟨o, ho, heq⟩ := (mktBij_of_framed fr (not_or.mpr ⟨eqD, eqM⟩)).1 m' hm'
        obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk' o ho
        have pfEq (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b) :=
          sumListMap_congr (accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g
              (commitTx c metas signers t))
            (accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g c)
            pkeys fun k _ => pflAt_eq_of_bij hg (hPflBij k)
        refine ⟨heq.1.symm ▸ h1, Nat.lt_of_lt_of_le (heq.1.symm ▸ h2) hResDex.2, fun pk pA hp j hj hact => ?_,
          (pfEq (pflMktLong mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs1.trans (congrArg UInt64.toNat heq.2.1.symm)),
          (pfEq (pflMktShort mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs2.trans (congrArg UInt64.toNat heq.2.2.1.symm)),
          (pfEq (pflMktActive mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs3.trans (congrArg UInt64.toNat heq.2.2.2.1.symm)),
          (pfEq (pflMktPosPnl mk') fun _ _ hl => pflSlotSum_congr hl).trans
            (hs4.trans (congrArg UInt64.toNat heq.2.2.2.2.1.symm))⟩
        obtain ⟨po, hpo, hlegs⟩ := (hPflBij pk).1 pA hp
        rw [hlegs j hj] at hact ⊢
        rw [heq.1]
        exact hbi pk po hpo j hj hact⟩, Nat.lt_of_lt_of_le hNextPos hResDex.2⟩

#print axioms initPortfolio_preserves_marketBookInv
#print axioms createMarket_preserves_marketBookInv

end Percolator.Verify.TypedMarketBookSimple

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookSimple."
