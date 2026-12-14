import Percolator.Verify.TypedMarketBookT4Loop
import Percolator.Verify.TypedPoolBucketT4Commit

/-! Auxiliary lemmas for Op 23 multi-market `MarketBookInv` commit (`slot5_bookKey`, `mb_commit_multi_ne`). -/

namespace Percolator.Verify.TypedMarketBookT4CommitAux

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open LeanSVM.Verify.AgaveAuto LeanSVM.Verify.TxCommitAuto TxCommitFrame Classical
open TypedMarketSumsTransport TypedMarketSumsT3 TypedMarketSumsT4 TypedTradeWire3
open Percolator.Core.Kernels hiding getClockSlot
open TypedPoolBucketT4Commit
open TypedMarketBookBase TypedMarketBookTransport TypedMarketBookTransport2 TypedMarketBookTransport3
open TypedMarketBookTwoPfl TypedMarketBookT2Fee TypedMarketBookT2Commit0 TypedMarketBookT3Commit
open TypedMarketBookT3 TypedMarketBookT4Loop

theorem u64_ofNat_lt8 {j : Nat} (hj : j < 8) : (UInt64.ofNat j).toNat < 8 := by
  simp only [UInt64.toNat_ofNat']
  omega

theorem map_attach_eq {α β : Type} (l : List α) (f : {a // a ∈ l} → β) (g : α → β)
    (h : ∀ x, f x = g x.1) : l.attach.map f = l.map g :=
  (List.map_congr_left fun x _ => h x).trans List.attach_map_val

theorem slot5_bookKey {w : TypedWorld} {c post : AccountDb} {k5 : Pubkey}
    (own5 : ∃ oa, c.accts k5 = some oa ∧ oa.owner ≠ w.progId)
    (magic5 : ∀ a', post.accts k5 = some a' → a'.data.size < 4 ∨ byteArrayReadU32 a'.data 0 = MAGIC_MRET) :
    BookKeyPres w.progId w.dexKey c post k5 := by
  obtain ⟨oa, ho, hne⟩ := own5
  refine ⟨⟨fun a ha => ?_, fun old ho' => ?_⟩, ⟨fun a ha => ?_, fun old ho' => ?_⟩⟩
  · rcases magic5 a ha.1 with small | mag
    · have sz := ha.2.1.2.1
      change a.data.size = Market.size.toNat at sz
      have h4 : 4 ≤ Market.size.toNat := by decide
      omega
    · have m := ha.2.1.2.2
      change byteArrayReadU32 a.data 0 = MAGIC_MARKET at m
      exact absurd (mag.symm.trans m) (by decide)
  · cases Option.some.inj (ho.symm.trans ho'.1)
    exact absurd ho'.2.1.1 hne
  · rcases magic5 a ha.1 with small | mag
    · have sz := ha.2.1.2.1
      change a.data.size = portfolioLayout.totalSize.toNat at sz
      have h4 : 4 ≤ portfolioLayout.totalSize.toNat := by decide
      omega
    · have m := ha.2.1.2.2
      change byteArrayReadU32 a.data 0 = MAGIC_PORTFOLIO at m
      exact absurd (mag.symm.trans m) (by decide)
  · cases Option.some.inj (ho.symm.trans ho'.1)
    exact absurd ho'.2.1.1 hne

theorem mb_commit_multi_ne {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    {b : TxSlotBundle c metas signers ix w.progId metas.length} {k : Nat} {hk : 6 + k ≤ metas.length}
    {kf : Nat → Pubkey}
    (hkf : ∀ j (hj : j < k), kf j = b.key ⟨6 + j, by omega⟩)
    (left : Owned b ⟨1, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (right : Owned b ⟨3, by omega⟩ PflOff.size MAGIC_PORTFOLIO)
    (mkt : ∀ j (hj : j < k), Owned b ⟨6 + j, by omega⟩ Market.size MAGIC_MARKET)
    (inv : w.Inv c) (hBook : MarketBookInv w.progId w.dexKey c)
    (own5 : ∃ oa, c.accts (b.key ⟨5, by omega⟩) = some oa ∧ oa.owner ≠ w.progId)
    (fr : CreditFrame c (commitTx c metas signers sPost)
      (fun x => x = b.key ⟨5, by omega⟩ ∨ x = b.key ⟨0, by omega⟩ ∨
        x = b.key ⟨1, by omega⟩ ∨ x = b.key ⟨3, by omega⟩ ∨ x ∈ (List.range k).map kf))
    (rl : SlotReadback b sPost ⟨1, by omega⟩) (rr : SlotReadback b sPost ⟨3, by omega⟩)
    (rm : ∀ j (hj : j < k), SlotReadback b sPost ⟨6 + j, by omega⟩)
    (hPreM : ∀ j (hj : j < k), mktOf (b.acct ⟨6 + j, by omega⟩) = Market.read b.sPre (b.dataPtr (6 + j)))
    (linkM : ∀ j, j < k → (Market.read b.sPre (b.dataPtr (6 + j))).dex = b.key ⟨0, by omega⟩)
    (hLinkM' : ∀ j (hj : j < k),
      (mktOf ((commitTx c metas signers sPost).acctOrEmpty (b.key ⟨6 + j, by omega⟩))).dex = b.key ⟨0, by omega⟩)
    (hLinkL : (pflOf (b.acct ⟨1, by omega⟩)).dex = b.key ⟨0, by omega⟩)
    (hLinkR : (pflOf (b.acct ⟨3, by omega⟩)).dex = b.key ⟨0, by omega⟩)
    (hLinkL' : (pflOf ((commitTx c metas signers sPost).acctOrEmpty (b.key ⟨1, by omega⟩))).dex =
      b.key ⟨0, by omega⟩)
    (hLinkR' : (pflOf ((commitTx c metas signers sPost).acctOrEmpty (b.key ⟨3, by omega⟩))).dex =
      b.key ⟨0, by omega⟩)
    (hOther : ∀ x, x ∉ (List.range k).map kf → x ≠ b.key ⟨1, by omega⟩ → x ≠ b.key ⟨3, by omega⟩ →
      BookKeyPres w.progId w.dexKey c (commitTx c metas signers sPost) x)
    (hNotMktL : MktBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key ⟨1, by omega⟩))
    (hNotMktR : MktBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key ⟨3, by omega⟩))
    (hNotPflM : ∀ j (hj : j < k),
      PflBijAt w.progId w.dexKey c (commitTx c metas signers sPost) (b.key ⟨6 + j, by omega⟩))
    (hEq : w.dexKey ≠ b.key ⟨0, by omega⟩) :
    MarketBookInv w.progId w.dexKey (commitTx c metas signers sPost) ∧
    (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)).nextMarketId =
      (dexOf (c.acctOrEmpty w.dexKey)).nextMarketId := by
  let post := commitTx c metas signers sPost
  have neL := TypedChainSums.Transport.key_ne_dex b ⟨1, by omega⟩ inv left.old (left.is.2.1 ▸ by decide)
  have neR := TypedChainSums.Transport.key_ne_dex b ⟨3, by omega⟩ inv right.old (right.is.2.1 ▸ by decide)
  have ne5 : w.dexKey ≠ b.key ⟨5, by omega⟩ := by
    obtain ⟨oa, ho, hne⟩ := own5
    obtain ⟨da, _, hda, live, _⟩ := inv
    intro heq
    rw [heq] at hda
    cases Option.some.inj (ho.symm.trans hda)
    exact hne live.1
  have notM : w.dexKey ∉ (List.range k).map kf := by
    intro hm
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hm
    have hj' := List.mem_range.mp hj
    rw [hkf j hj'] at heq
    exact TypedChainSums.Transport.key_ne_dex b ⟨6 + j, by omega⟩ inv (mkt j hj').old
      ((mkt j hj').is.2.1 ▸ by decide) heq.symm
  obtain ⟨da, _, hda, _, _⟩ := inv
  obtain ⟨da', hp, _, bytes⟩ := fr.present _ _
    (not_or.mpr ⟨ne5, not_or.mpr ⟨hEq, not_or.mpr ⟨neL, not_or.mpr ⟨neR, notM⟩⟩⟩⟩) hda
  have hDeq : dexOf (post.acctOrEmpty w.dexKey) = dexOf (c.acctOrEmpty w.dexKey) := by
    simp only [post, Chain.acctOrEmpty, hp, hda, dexOf, bytes]
  refine ⟨MarketBookInv.of_preserved_fields hBook (congrArg Dex.totalResidual hDeq)
    (Nat.le_of_eq (congrArg (fun x => x.nextMarketId.toNat) hDeq.symm))
    (fun x => by
      by_cases hm : x ∈ (List.range k).map kf
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        have hj' := List.mem_range.mp hj
        rw [hkf j hj']
        exact ⟨fun a ha => absurd (ha.2.2.symm.trans (Option.some.inj ((rm j hj').lookup.symm.trans ha.1) ▸
            hLinkM' j hj')) hEq,
          fun old ho => absurd (ho.2.2.symm.trans (Option.some.inj ((mkt j hj').old.symm.trans ho.1) ▸
            (congrArg Market.dex (hPreM j hj')).trans (linkM j hj'))) hEq⟩
      · exact if eL : x = b.key ⟨1, by omega⟩ then eL ▸ hNotMktL
          else if eR : x = b.key ⟨3, by omega⟩ then eR ▸ hNotMktR else (hOther x hm eL eR).1)
    (fun x => by
      by_cases eL : x = b.key ⟨1, by omega⟩
      · subst x
        exact ⟨fun a ha => absurd (ha.2.2.symm.trans (Option.some.inj (rl.lookup.symm.trans ha.1) ▸ hLinkL')) hEq,
          fun old ho => absurd (ho.2.2.symm.trans (Option.some.inj (left.old.symm.trans ho.1) ▸ hLinkL)) hEq⟩
      by_cases eR : x = b.key ⟨3, by omega⟩
      · subst x
        exact ⟨fun a ha => absurd (ha.2.2.symm.trans (Option.some.inj (rr.lookup.symm.trans ha.1) ▸ hLinkR')) hEq,
          fun old ho => absurd (ho.2.2.symm.trans (Option.some.inj (right.old.symm.trans ho.1) ▸ hLinkR)) hEq⟩
      by_cases hm : x ∈ (List.range k).map kf
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
        have hj' := List.mem_range.mp hj
        rw [hkf j hj']
        exact hNotPflM j hj'
      · exact (hOther x hm eL eR).2),
    congrArg Dex.nextMarketId hDeq⟩

end Percolator.Verify.TypedMarketBookT4CommitAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketBookT4CommitAux."
