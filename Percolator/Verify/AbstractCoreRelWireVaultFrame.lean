import Percolator.Verify.AbstractCoreRelWireBase
import Percolator.Verify.TypedSimpleWire
import LeanSVM.Verify.Hygiene

/-!
# Relational sum transport through the vault commit (`AbstractCoreRelWire*`)

For any measure `L`, the seven-account vault transaction shape (`PreGen` / `PostGen`) keeps every
key outside the state account (`vault_frame`), keeps the DEX total when the DEX update is neutral
(`vault_capital`), and re-establishes `Sums L` from a record-level balance between the DEX update
`du` and the market update `su` (`vault_market`). `one_pres` is the single dirty key case.
-/

namespace Percolator.Verify.AbstractCoreRelWireVaultFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport hiding KeyPres CreditFrame preserve nonlive_key sized framed pair credit_lookup
  avoid_frame
open Classical AbstractSimpleSpecs AbstractVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
open AbstractCoreRelWireBase

variable {L : Meas} {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

theorem vault_frame {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (pre : PreGen codec b sz magic) (out : PostGen codec b src dst mint amount du su hCpi sPost) :
    ∀ k, k ≠ b.key 1 → KeyPres L w.progId w.dexKey c (commitTx c metas signers sPost) k := by
  intro k ne
  by_cases h0 : k = b.key 0
  · subst k
    obtain ⟨a, ha, _, hs, _⟩ := out.dexCommit
    exact sized pre.dexPresent ha pre.dexSize (hs.trans pre.dexSize) (by decide)
  have tokSlotPres (i : Fin 7) (hi : i = src ∨ i = dst) :
      KeyPres L w.progId w.dexKey c (commitTx c metas signers sPost) (b.key i) := by
    rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      rcases hi with rfl | rfl
      · obtain ⟨a, ha, _, sz, _⟩ := spl.srcCommit
        exact sized (token_slot_present spl.srcSize) ha spl.srcSize sz (by decide)
      · obtain ⟨a, ha, _, sz, _⟩ := spl.dstCommit
        exact sized (token_slot_present spl.dstSize) ha spl.dstSize sz (by decide)
    · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
      · refine nonlive_key (fun a ha hm => ?_) (fun a' ha' hm => ?_)
        · have e : a.owner = splToken2022ProgId := (congrArg (·.owner) (acctOrEmpty_eq_of_lookup ha)).symm.trans hOwn
          exact w.hProgNe2022 (hm.1.symm.trans e)
        · exact out.tok22NoEsc hTok22 h22 i hi hOwn a' ha' hm.1
      · obtain ⟨hKeep, hKeepN⟩ := out.tok22Keep hTok22 i hi hOwn
        exact framed (D := fun x => x ≠ b.key i) ⟨fun _ a hn ha => by
          simp only [ne_eq, Decidable.not_not] at hn
          subst hn
          exact hKeep a ha,
          fun _ hn hNone a' ha' => by
            simp only [ne_eq, Decidable.not_not] at hn
            subst hn
            exact hKeepN hNone a' ha'⟩ (by simp)
  by_cases hs : k = b.key src
  · subst k
    exact tokSlotPres src (.inl rfl)
  by_cases hd : k = b.key dst
  · subst k
    exact tokSlotPres dst (.inr rfl)
  apply framed (D := fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
  · exact ⟨fun k a hn hp => by
      obtain ⟨a', ha, ho, hd⟩ := out.others k a (fun h => hn (.inl h))
        (fun h => hn (.inr (.inl h))) (fun h => hn (.inr (.inr (.inl h))))
        (fun h => hn (.inr (.inr (.inr h)))) hp
      exact ⟨a', ha, ho, hd⟩,
      fun k hn => out.othersNone k (fun h => hn (.inl h)) (fun h => hn (.inr (.inl h)))
        (fun h => hn (.inr (.inr (.inl h)))) (fun h => hn (.inr (.inr (.inr h))))⟩
  · simp only [h0, ne, hs, hd, or_self, not_false_eq_true]

theorem vault_capital {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (inv : w.Inv c) (pre : PreGen codec b sz magic)
    (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (different : sz.toNat ≠ Dex.size.toNat)
    (same : ∀ d, L.dv (du d) = L.dv d) :
    L.dv (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
      L.dv (dexOf (c.acctOrEmpty w.dexKey)) := by
  obtain ⟨d, _, hd, live, _⟩ := inv
  have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz)
      (hne : sz ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := by
    intro eq
    have read : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← eq, hd]
    exact hne (hs.symm.trans (read ▸ live.2.1))
  by_cases eq : w.dexKey = b.key 0
  · obtain ⟨a, ha, _, _, hr⟩ := out.dexCommit
    simp only [Chain.acctOrEmpty, eq, ha, pre.dexPresent, dexOf, hr, same]
  · rcases out.tokProg with hTok1 | hTok22
    · let spl := out.spl hTok1
      obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different)
        (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
      simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
    · by_cases hs : w.dexKey = b.key src
      · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
          have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
          rw [rd, live.1]
          exact w.hProgNe2022
        obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
        have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
        have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
          AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
        simp only [hPost, hPre, dexOf, bytes]
      · by_cases hdst : w.dexKey = b.key dst
        · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
            have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
            rw [rd, live.1]
            exact w.hProgNe2022
          obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
          have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
          have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
            AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
          simp only [hPost, hPre, dexOf, bytes]
        · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize different) hs hdst hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]

theorem vault_market {b : TxSlotBundle c metas signers ix w.progId 7}
    {src dst mint amount du su}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (inv : w.Inv c) (h : Sums L w.progId c w.dexKey)
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (out : PostGen (svm_codec Market) b src dst mint amount du su hCpi sPost)
    (link : (mktOf (b.acct 1)).dex = b.key 0)
    (fields : ∀ f, (su f).magic = f.magic ∧ (su f).dex = f.dex)
    (balance : w.dexKey = b.key 0 →
      L.dv (du (dexOf (b.acct 0))) + L.credit (b.acct 1) =
        L.dv (dexOf (b.acct 0)) + L.mv (su (mktOf (b.acct 1)))) :
    Sums L w.progId (commitTx c metas signers sPost) w.dexKey := by
  obtain ⟨a, ha, ho, hs, hr⟩ := out.stateCommit
  change mktOf a = su (mktOf (b.acct 1)) at hr
  have oldLive : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
  have newLive : IsMktAcct w.progId a :=
    ⟨ho.trans pre.stOwner, hs.trans pre.stSize, (congrArg Market.magic hr).trans
      ((fields _).1.trans pre.stMagic)⟩
  have dexEq : (mktOf a).dex = (mktOf (b.acct 1)).dex :=
    (congrArg Market.dex hr).trans (fields _).2
  apply h.of_single_update (key := b.key 1)
  · intro k a hl
    by_cases eq : k = b.key 1
    · exact Or.inl eq
    · exact Or.inr ((vault_frame (L := L) h22 pre out k eq).2 a hl)
  · exact fun k ne => (vault_frame (L := L) h22 pre out k ne).1
  · rw [credit_lookup pre.stPresent, credit_lookup ha]
    simp only [oldLive, newLive, true_and, dexEq, link]
    by_cases eq : w.dexKey = b.key 0
    · obtain ⟨d, hd, _, _, read⟩ := out.dexCommit
      have cap := balance eq
      simp only [Chain.acctOrEmpty, eq, hd, pre.dexPresent, dexOf, read]
      simp only [ite_true, Meas.credit, hr] at cap ⊢
      exact cap
    · have unchanged : L.dv (dexOf ((commitTx c metas signers sPost).acctOrEmpty w.dexKey)) =
          L.dv (dexOf (c.acctOrEmpty w.dexKey)) := by
        obtain ⟨d, _, hd, live, _⟩ := inv
        have ne {i : Fin 7} {sz : Nat} (hs : (b.acct i).data.size = sz)
            (hne : sz ≠ Dex.size.toNat) : w.dexKey ≠ b.key i := by
          intro he
          have rd : b.acct i = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← he, hd]
          exact hne (hs.symm.trans (rd ▸ live.2.1))
        rcases out.tokProg with hTok1 | hTok22
        · let spl := out.spl hTok1
          obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide))
            (ne spl.srcSize (by decide)) (ne spl.dstSize (by decide)) hd
          simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
        · by_cases hs : w.dexKey = b.key src
          · have not22 : (b.acct src).owner ≠ splToken2022ProgId := by
              have rd : b.acct src = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hs, hd]
              rw [rd, live.1]
              exact w.hProgNe2022
            obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 src (.inl rfl) not22).1 d (hs ▸ hd)
            have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
            have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
              AgaveAuto.acctOrEmpty_eq_of_lookup (hs ▸ ha)
            simp only [hPost, hPre, dexOf, bytes]
          · by_cases hdst : w.dexKey = b.key dst
            · have not22 : (b.acct dst).owner ≠ splToken2022ProgId := by
                have rd : b.acct dst = d := by simp only [TxSlotBundle.acct, Chain.acctOrEmpty, ← hdst, hd]
                rw [rd, live.1]
                exact w.hProgNe2022
              obtain ⟨a, ha, _, bytes⟩ := (out.tok22Keep hTok22 dst (.inr rfl) not22).1 d (hdst ▸ hd)
              have hPre : c.acctOrEmpty w.dexKey = d := AgaveAuto.acctOrEmpty_eq_of_lookup hd
              have hPost : (commitTx c metas signers sPost).acctOrEmpty w.dexKey = a :=
                AgaveAuto.acctOrEmpty_eq_of_lookup (hdst ▸ ha)
              simp only [hPost, hPre, dexOf, bytes]
            · obtain ⟨a, ha, _, bytes⟩ := out.others _ _ eq (ne pre.stSize (by decide)) hs hdst hd
              simp only [Chain.acctOrEmpty, ha, hd, dexOf, bytes]
      simp only [Ne.symm eq, ite_false, Nat.add_zero, unchanged]

theorem one_pres {key : Pubkey} (inv : w.Inv c) (h : Sums L w.progId c w.dexKey)
    (fr : CreditFrame c post (· = key)) (ne : w.dexKey ≠ key)
    (credit : L.creditAt w.progId w.dexKey post key = L.creditAt w.progId w.dexKey c key) :
    Sums L w.progId post w.dexKey := by
  apply h.of_single_update (key := key)
  · intro k a hl
    by_cases eq : k = key
    · exact Or.inl eq
    · exact Or.inr ((framed (L := L) fr eq).2 a hl)
  · exact fun k hn => (framed (L := L) fr hn).1
  · obtain ⟨d, _, hd, _⟩ := inv
    obtain ⟨d', hd', _, bytes⟩ := fr.present _ _ ne hd
    simp only [Chain.acctOrEmpty, hd', hd, dexOf, bytes, credit]

end Percolator.Verify.AbstractCoreRelWireVaultFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireVaultFrame."
