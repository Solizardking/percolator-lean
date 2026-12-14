import Percolator.Verify.TypedMarketBookSimple1
import Percolator.Verify.TypedMarketBookCreate
import Percolator.Verify.TypedMarketBookCloseAux

/-!
# All Simple Lifecycle Ops Preserve `MarketBookInv` (Issue #146)

Handles `initPortfolio`, `createMarket`, and `closeAccount`, then combines with
`TypedMarketBookVault` and `TypedMarketBookSimple1` into `simple_preserves_marketBookInv`.
-/

namespace Percolator.Verify.TypedMarketBookInitPfl

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame
open TypedSimpleWire TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2
open TypedMarketBookTransport3 TypedMarketBookVault TypedMarketBookSimple1
open TypedMarketBookCreate TypedMarketBookCloseAux TypedChainSums.Transport

variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {t : SvmState}

private theorem zeroLeg_wf : LegWf TypedSimpleSpecs.zeroLeg :=
  fun h => absurd rfl h

theorem initPortfolio_preserves_marketBookInv (inv : w.Inv c) (h : MarketBookInv w.progId w.dexKey c)
    (bounds : AgaveTxBounds c metas signers ix)
    (run : Core.SimpleOps.handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () t) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers t) ∧
    (dexOf ((commitTx c metas signers t).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  obtain ⟨b, _, ⟨a', ha', hOwn', hSz', hdr, hZero⟩, _⟩ := (initPortfolio_effect bounds run).1
  obtain ⟨old, ho, hSz, hMag0, mem⟩ := (initPortfolio_effect bounds run).2 b
  have fr := TypedMarketSumsTransport.avoid_frame bounds
    (mem.weaken (TypedMarketSumsTransport.span_dirty b.tx 1 (b.allNonDup 1) ho hSz))
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [1]) (dirty := (· = b.pflKey)) fun i hi =>
      congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have hDex := dex_unchanged_of_framed inv fr (key_ne_dex b.tx 1 inv ho (hSz ▸ by decide))
  have hMktBij : ∀ k, MktBijAt w.progId w.dexKey c (commitTx c metas signers t) k := fun k => by
    by_cases eq : k = b.pflKey
    · subst k
      exact mktBij_of_sized ho ha' hSz hSz' (by decide)
    · exact mktBij_of_framed fr eq
  have hOldNoPfl : ∀ x, ¬ PortfolioAt w.progId w.dexKey c b.pflKey x := fun x hx => by
    cases Option.some.inj (ho.symm.trans hx.1)
    exact (by decide : MAGIC_PORTFOLIO ≠ 0) (hx.2.1.2.2.symm.trans hMag0)
  have hZeroAll : ∀ j < 8, (legOf a' j).active = 0 := fun j hj => by
    rw [show legOf a' j = TypedSimpleSpecs.zeroLeg from hZero j hj]
    rfl
  obtain ⟨⟨mkeys, mnd, mcov, msum⟩, hRes, ⟨pkeys, pnd, pcov, hMdm, hPfl, hMkt⟩⟩ := h
  let pkeys' : List Pubkey := if b.pflKey ∈ pkeys then pkeys else b.pflKey :: pkeys
  have pnd' : pkeys'.Nodup := by
    by_cases hm : b.pflKey ∈ pkeys
    · simpa only [pkeys', hm, ↓reduceIte] using pnd
    · simpa only [pkeys', hm, ↓reduceIte] using List.nodup_cons.mpr ⟨hm, pnd⟩
  have hMemOld {k} (hk : k ∈ pkeys) : k ∈ pkeys' := by
    by_cases hm : b.pflKey ∈ pkeys
    · simpa only [pkeys', hm, ↓reduceIte] using hk
    · simpa only [pkeys', hm, ↓reduceIte] using List.mem_cons_of_mem _ hk
  have hSumEq (g : ChainAcct → Nat) (hg : ∀ a b, (∀ j < 8, legOf a j = legOf b j) → g a = g b)
      (hz : g a' = 0) :
      sumListMap (accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g
        (commitTx c metas signers t)) pkeys' =
      sumListMap (accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g c) pkeys := by
    have hK (k : Pubkey) :
        accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g
          (commitTx c metas signers t) k =
        accountCreditAt (fun x => IsPflAcct w.progId x ∧ (pflOf x).dex = w.dexKey) g c k := by
      by_cases eq : k = b.pflKey
      · subst k
        rw [pflAt_lookup ha', pflAt_zero_of_not_live hOldNoPfl, hz, ite_self]
      · exact pflAt_eq_of_bij hg (pflBij_of_framed fr eq)
    by_cases hm : b.pflKey ∈ pkeys
    · simp only [pkeys', hm, ↓reduceIte]
      exact sumListMap_congr _ _ pkeys fun k _ => hK k
    · simp only [pkeys', hm, ↓reduceIte, sumListMap]
      rw [hK b.pflKey, pflAt_zero_of_not_live hOldNoPfl, Nat.zero_add]
      exact sumListMap_congr _ _ pkeys fun k _ => hK k
  refine ⟨⟨⟨mkeys, mnd, fun k a ha => ((hMktBij k).1 a ha).elim fun o ho => mcov k o ho.1,
      by rw [sumListMap_congr _ _ mkeys fun k _ => resAt_eq_of_bij (hMktBij k), msum, hDex]⟩,
    fun k a ha => ((hMktBij k).1 a ha).elim fun o ho => ho.2.2.2.2.2.2.2 (hRes k o ho.1),
    pkeys', pnd',
    fun k a ha => by
      by_cases eq : k = b.pflKey
      · subst k
        by_cases hm : b.pflKey ∈ pkeys
        · simp only [pkeys', hm, ↓reduceIte]
        · simp only [pkeys', hm, ↓reduceIte]
          exact List.mem_cons_self ..
      · exact ((pflBij_of_framed fr eq).1 a ha).elim fun o ho => hMemOld (pcov k o ho.1),
    fun mk1 mk2 m1 m2 h1 h2 heq => by
      obtain ⟨o1, ho1, e1⟩ := (hMktBij mk1).1 m1 h1
      obtain ⟨o2, ho2, e2⟩ := (hMktBij mk2).1 m2 h2
      exact hMdm mk1 mk2 o1 o2 ho1 ho2 (e1.1.symm.trans (heq.trans e2.1)),
    fun pk pA hp => by
      by_cases eq : pk = b.pflKey
      · subst pk
        have hpEq : pA = a' := Option.some.inj (hp.1.symm.trans ha')
        subst hpEq
        exact ⟨fun j hj => by
            change LegWf (portfolioLayout.readSlotBytes pA.data j)
            rw [hZero j hj]
            exact zeroLeg_wf,
          fun i j hi hj ha1 _ => absurd (hZeroAll i hi) ha1,
          fun j hj hact => absurd (hZeroAll j hj) hact⟩
      · obtain ⟨o, ho, hlegs⟩ := (pflBij_of_framed fr eq).1 pA hp
        obtain ⟨hwf, hdm, hbd⟩ := hPfl pk o ho
        refine ⟨fun j hj => (hlegs j hj).symm ▸ hwf j hj, fun i j hi hj => by
            rw [hlegs i hi, hlegs j hj]
            exact hdm i j hi hj,
          fun j hj hact => ?_⟩
        rw [hlegs j hj] at hact ⊢
        obtain ⟨h1, h2, m, hm⟩ := hbd j hj hact
        obtain ⟨m', hm', _⟩ := (hMktBij _).2 m hm
        exact ⟨h1, hDex ▸ h2, m', hm'⟩,
    fun mk m hm => by
      obtain ⟨o, ho, heq⟩ := (hMktBij mk).1 m hm
      obtain ⟨h1, h2, hbi, hs1, hs2, hs3, hs4⟩ := hMkt mk o ho
      have hz := pflMkt_zero_of_all_inactive (mk := mk) hZeroAll
      refine ⟨heq.1.symm ▸ h1, hDex ▸ heq.1.symm ▸ h2, fun pk pA hp j hj hact => ?_,
        (hSumEq (pflMktLong mk) (fun _ _ hl => pflSlotSum_congr hl) hz.1).trans
          (hs1.trans (congrArg UInt64.toNat heq.2.1.symm)),
        (hSumEq (pflMktShort mk) (fun _ _ hl => pflSlotSum_congr hl) hz.2.1).trans
          (hs2.trans (congrArg UInt64.toNat heq.2.2.1.symm)),
        (hSumEq (pflMktActive mk) (fun _ _ hl => pflSlotSum_congr hl) hz.2.2.1).trans
          (hs3.trans (congrArg UInt64.toNat heq.2.2.2.1.symm)),
        (hSumEq (pflMktPosPnl mk) (fun _ _ hl => pflSlotSum_congr hl) hz.2.2.2).trans
          (hs4.trans (congrArg UInt64.toNat heq.2.2.2.2.1.symm))⟩
      by_cases eq : pk = b.pflKey
      · subst pk
        cases Option.some.inj (ha'.symm.trans hp.1)
        exact absurd (hZeroAll j hj) hact
      · obtain ⟨po, hpo, hlegs⟩ := (pflBij_of_framed fr eq).1 pA hp
        rw [hlegs j hj] at hact ⊢
        rw [heq.1]
        exact hbi pk po hpo j hj hact⟩, congrArg Dex.nextMarketId hDex⟩


end Percolator.Verify.TypedMarketBookInitPfl

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookInitPfl."
