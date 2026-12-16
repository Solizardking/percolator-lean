import Percolator.Verify.TypedChainSums
/-! Finite market-credit sums, commit frames, and local lifecycle field effects. -/
namespace Percolator.Verify.TypedChainSums
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
theorem MarketSums.market_le_dexMarketCredit {p d key : Pubkey} {db : AccountDb} {a : ChainAcct}
    (h : MarketSums p db d) (live : MarketAt p d db key a) :
    marketCredit a ≤ dexMarketCredit (dexOf (db.acctOrEmpty d)) := by
  obtain ⟨keys, _, cover, hs⟩ := h
  have le := sumListMap_mem_le (marketCreditAt p d db) keys (cover key a live)
  rw [hs, marketCreditAt, accountCreditAt, live.1] at le
  simpa only [ite_eq_left live.2] using le
theorem MarketSums.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : MarketSums p db d) (eq : post.accts = db.accts) : MarketSums p post d := by
  cases db
  cases eq
  exact h
private theorem MarketSums.with_key {p d key : Pubkey} {db : AccountDb}
    (h : MarketSums p db d) :
    ∃ keys : List Pubkey, keys.Nodup ∧ key ∈ keys ∧
      (∀ k a, MarketAt p d db k a → k ∈ keys) ∧
      sumListMap (marketCreditAt p d db) keys = dexMarketCredit (dexOf (db.acctOrEmpty d)) := by
  obtain ⟨keys, nd, cover, hs⟩ := h
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, cover, hs⟩
  · have zero : marketCreditAt p d db key = 0 := by
      unfold marketCreditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsMktAcct p a ∧ (mktOf a).dex = d) := fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun k a live => List.mem_cons_of_mem _ (cover k a live), by simp [sumListMap, zero, hs]⟩
/-- One changed market credit, with an exact natural-number DEX bucket delta. -/
theorem MarketSums.of_single_update {p d key : Pubkey} {db post : AccountDb}
    (h : MarketSums p db d)
    (cover : ∀ k a, MarketAt p d post k a → k = key ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ≠ key → marketCreditAt p d post k = marketCreditAt p d db k)
    (delta : dexMarketCredit (dexOf (post.acctOrEmpty d)) + marketCreditAt p d db key =
      dexMarketCredit (dexOf (db.acctOrEmpty d)) + marketCreditAt p d post key) :
    MarketSums p post d := by
  obtain ⟨keys, nd, mem, hc, hs⟩ := h.with_key (key := key)
  have update := sumListMap_update_nodup (marketCreditAt p d db) keys key
    (marketCreditAt p d post key) nd mem
  have eq := sumListMap_congr (marketCreditAt p d post)
    (fun k => if k = key then marketCreditAt p d post key else marketCreditAt p d db k)
    keys fun k _ => by
      by_cases he : k = key
      · simp [he]
      · simp [he, other k he]
  refine ⟨keys, nd, fun k a live => ?_, ?_⟩
  · rcases cover k a live with he | ⟨old, hl⟩
    · exact he ▸ mem
    · exact hc k old hl
  · omega
private theorem MarketSums.accountCreditAt_external {w : TypedWorld} {ext key : Pubkey} {db post : AccountDb}
    (hNe : ext ≠ w.progId)
    (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post)
    {live : ChainAcct → Prop} {credit : ChainAcct → Nat}
    (hOwned : ∀ a, live a → a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0)
    (hLive : ∀ a lam, live {a with lamports := lam} ↔ live a)
    (hCredit : ∀ a lam, credit {a with lamports := lam} = credit a) :
    accountCreditAt live credit post key = accountCreditAt live credit db key := by
  by_cases hPre : ∃ a, db.accts key = some a ∧ live a
  · obtain ⟨a, ha, hl⟩ := hPre
    obtain ⟨lam, _, ha'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned hNe hExt ha (hOwned a hl).1
    simp only [accountCreditAt, ha, ha', ite_eq_left hl, ite_eq_left ((hLive a lam).mpr hl), hCredit]
  · have eq0 (s : AccountDb) (h0 : ∀ a, s.accts key = some a → ¬ live a) : accountCreditAt live credit s key = 0 := by
      cases ha : s.accts key
      · simp [accountCreditAt, ha]
      · simp [accountCreditAt, ha, ite_eq_right (h0 _ ha)]
    rw [eq0 post fun a ha hl =>
        let ⟨a0, lam, ha0, _, eq⟩ := ext_backtrack hNe hExt ha (hOwned a hl).1 (hOwned a hl).2
        hPre ⟨a0, ha0, (hLive a0 lam).mp (eq ▸ hl)⟩,
      eq0 db fun a ha hl => hPre ⟨a, ha, hl⟩]
theorem MarketSums.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : MarketSums w.progId db w.dexKey) (inv : w.Inv db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    MarketSums w.progId post w.dexKey := by
  obtain ⟨keys, nd, cover, hs⟩ := h
  obtain ⟨dex, _, hd, owned, _⟩ := inv
  obtain ⟨_, _, hd'⟩ := ProgramAgaveStep.externalTx_preserves_progOwned ne step hd owned.1
  have own (a : ChainAcct) (ha : IsMktAcct w.progId a ∧ (mktOf a).dex = w.dexKey) :
      a.owner = w.progId ∧ byteArrayReadU32 a.data 0 ≠ 0 :=
    ⟨ha.1.1, fun e => absurd (ha.1.2.2.symm.trans e) (by decide)⟩
  have dexEq : dexOf (post.acctOrEmpty w.dexKey) = dexOf (db.acctOrEmpty w.dexKey) := by
    simp only [Chain.acctOrEmpty, hd', hd]
    rfl
  refine ⟨keys, nd, ?_, dexEq ▸ hs ▸ sumListMap_congr _ _ keys fun _ _ =>
    MarketSums.accountCreditAt_external ne step own (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
  intro k a ha
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 (own a ha.2).1 (own a ha.2).2
  exact cover k old ⟨ho, ha.2⟩
end Percolator.Verify.TypedChainSums
namespace Percolator.Verify.AbstractMarketSumsTransport
open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open Core.SimpleOps Percolator.TypedAccounts PeelFrameAuto WireAuto.CpiBufAuto SymExec SvmPeel FrameAuto
variable {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}
def KeyPres (p d : Pubkey) (c post : AccountDb) (k : Pubkey) : Prop :=
  marketCreditAt p d post k = marketCreditAt p d c k ∧
    ∀ a, MarketAt p d post k a → ∃ old, MarketAt p d c k old
theorem credit_lookup {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (ha : db.accts k = some a) : marketCreditAt p d db k =
      if IsMktAcct p a ∧ (mktOf a).dex = d then marketCredit a else 0 := by
  unfold marketCreditAt
  unfold TypedChainSums.accountCreditAt
  rw [ha]
  by_cases hl : IsMktAcct p a ∧ (mktOf a).dex = d
  · simp [hl]
  · simp [hl]
theorem pair {p d k : Pubkey} {a b : ChainAcct}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (live : (IsMktAcct p b ∧ (mktOf b).dex = d) ↔ (IsMktAcct p a ∧ (mktOf a).dex = d))
    (credit : marketCredit b = marketCredit a) : KeyPres p d c post k := by
  constructor
  · rw [credit_lookup ha, credit_lookup hb, credit]
    simp only [live]
  · intro b' hl
    cases Option.some.inj (hb.symm.trans hl.1)
    exact ⟨a, ha, live.mp hl.2⟩
theorem sized {p d k : Pubkey} {a b : ChainAcct} {sz : Nat}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz)
    (ne : sz ≠ Market.size.toNat) : KeyPres p d c post k := by
  have na : ¬ IsMktAcct p a := fun h => ne (sa.symm.trans h.2.1)
  have nb : ¬ IsMktAcct p b := fun h => ne (sb.symm.trans h.2.1)
  refine ⟨?_, fun _ hl => ?_⟩
  · simp only [credit_lookup ha, credit_lookup hb, na, nb, false_and, ite_false]
  · cases Option.some.inj (hb.symm.trans hl.1)
    exact (nb hl.2.1).elim
structure CreditFrame (c post : AccountDb) (dirty : Pubkey → Prop) : Prop where
  present : ∀ k a, ¬ dirty k → c.accts k = some a →
    ∃ b, post.accts k = some b ∧ b.owner = a.owner ∧ b.data = a.data
  absent : ∀ k, ¬ dirty k → c.accts k = none → ∀ b, post.accts k = some b →
    b.owner = Pubkey.zero ∧ b.data.size = 0
theorem framed {p d k : Pubkey} {D : Pubkey → Prop}
    (fr : CreditFrame c post D) (clean : ¬ D k) : KeyPres p d c post k := by
  cases ha : c.accts k with
  | none =>
    have no : ∀ a, post.accts k = some a → ¬ IsMktAcct p a := fun a hp live => by
      have sz := (fr.absent k clean ha a hp).2
      exact (by decide : (0 : Nat) ≠ Market.size.toNat) (sz.symm.trans live.2.1)
    refine ⟨?_, fun a hl => (no a hl.1 hl.2.1).elim⟩
    unfold marketCreditAt TypedChainSums.accountCreditAt
    rw [ha]
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [no b hb]
  | some a =>
    obtain ⟨b, hb, ho, hd⟩ := fr.present k a clean ha
    apply pair ha hb
    · simp only [IsMktAcct, mktOf, ho, hd]
    · simp only [marketCredit, mktOf, hd]
theorem preserve (h : MarketSums w.progId c w.dexKey)
    (keys : ∀ k, KeyPres w.progId w.dexKey c post k)
    (credit : dexMarketCredit (dexOf (post.acctOrEmpty w.dexKey)) =
      dexMarketCredit (dexOf (c.acctOrEmpty w.dexKey))) : MarketSums w.progId post w.dexKey := by
  obtain ⟨ks, nd, cover, hs⟩ := h
  refine ⟨ks, nd, ?_, ?_⟩
  · intro k a hl
    obtain ⟨old, ho⟩ := (keys k).2 a hl
    exact cover k old ho
  · rw [sumListMap_congr _ _ ks (fun k _ => (keys k).1), hs, credit]
theorem nonlive_key {p d k : Pubkey}
    (noPre : ∀ a, c.accts k = some a → ¬ IsMktAcct p a)
    (noPost : ∀ a, post.accts k = some a → ¬ IsMktAcct p a) : KeyPres p d c post k := by
  refine ⟨?_, fun a hl => (noPost a hl.1 hl.2.1).elim⟩
  unfold marketCreditAt accountCreditAt
  cases ha : c.accts k with
  | none =>
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [noPost b hb]
  | some a =>
    cases hb : post.accts k with
    | none => simp [noPre a ha]
    | some b => simp [noPre a ha, noPost b hb]
end Percolator.Verify.AbstractMarketSumsTransport
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractMarketSumsTransport."
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedChainSums.MarketSums."
