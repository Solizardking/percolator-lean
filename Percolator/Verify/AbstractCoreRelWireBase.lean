import Percolator.Verify.TypedChainSums
import LeanSVM.Verify.Hygiene

/-!
# Relational sum transport: the account-level base of `AbstractCoreRelWire*`

A `Meas` picks a per-market measure `mv : Market → Nat` and a DEX-side total `dv : Dex → Nat`.
`Sums L p db d` is the cross-account conservation invariant "the live markets of `(p, d)` add up,
under `mv`, to `dv` of the DEX record". This leaf holds the account-level bookkeeping that never
looks inside the measure: single-key updates, external steps, per-key preservation (`KeyPres`) and
the commit frame (`CreditFrame`). `TypedChainSums.MarketSums` is definitionally `Sums` at the
market-credit measure, so every downstream conservation tower instantiates this base.
-/

namespace Percolator.Verify.AbstractCoreRelWireBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLegSum Percolator TypedChainComposition TypedChainSums
open TypedChainSums.Transport Classical AgaveAuto TxCommitFrame

/-- A sum measure: a per-market value and the DEX-side total it must add up to. -/
structure Meas where
  /-- Value of one market record. -/
  mv : Market → Nat
  /-- DEX-side total. -/
  dv : Dex → Nat

/-- Value of a market account. -/
def Meas.credit (L : Meas) (a : ChainAcct) : Nat := L.mv (mktOf a)

/-- Value of the account at a key, zero off the live markets of `(p, d)`. -/
noncomputable def Meas.creditAt (L : Meas) (p d : Pubkey) : AccountDb → Pubkey → Nat :=
  accountCreditAt (fun a => IsMktAcct p a ∧ (mktOf a).dex = d) L.credit

/-- Cross-account conservation: the live markets of `(p, d)` add up to the DEX-side total. -/
def Sums (L : Meas) (p : Pubkey) (db : AccountDb) (d : Pubkey) : Prop :=
  ∃ keys : List Pubkey, keys.Nodup ∧ (∀ k a, MarketAt p d db k a → k ∈ keys) ∧
    sumListMap (L.creditAt p d db) keys = L.dv (dexOf (db.acctOrEmpty d))

/-- Kernel-level delta: the DEX total and the market value move by the same amount. -/
def Delta (L : Meas) (s t : SvmState) (d m : Ptr) : Prop :=
  L.dv (Dex.read t d) + L.mv (Market.read s m) = L.dv (Dex.read s d) + L.mv (Market.read t m)

variable {L : Meas} {w : TypedWorld} {c post : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler}

theorem Delta.trans {s u t : SvmState} {d m : Ptr}
    (a : Delta L s u d m) (b : Delta L u t d m) : Delta L s t d m := by
  unfold Delta at *
  omega

theorem Delta.of_reads {s t : SvmState} {d m : Ptr}
    (hd : Dex.read t d = Dex.read s d) (hm : Market.read t m = Market.read s m) : Delta L s t d m := by
  unfold Delta
  rw [hd, hm]


theorem Sums.market_le {p d key : Pubkey} {db : AccountDb} {a : ChainAcct}
    (h : Sums L p db d) (live : MarketAt p d db key a) :
    L.credit a ≤ L.dv (dexOf (db.acctOrEmpty d)) := by
  obtain ⟨keys, _, cover, hs⟩ := h
  have le := sumListMap_mem_le (L.creditAt p d db) keys (cover key a live)
  rw [hs, Meas.creditAt, accountCreditAt, live.1] at le
  simpa only [ite_eq_left live.2] using le

theorem Sums.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : Sums L p db d) (eq : post.accts = db.accts) : Sums L p post d := by
  cases db
  cases eq
  exact h

private theorem Sums.with_key {p d key : Pubkey} {db : AccountDb}
    (h : Sums L p db d) :
    ∃ keys : List Pubkey, keys.Nodup ∧ key ∈ keys ∧
      (∀ k a, MarketAt p d db k a → k ∈ keys) ∧
      sumListMap (L.creditAt p d db) keys = L.dv (dexOf (db.acctOrEmpty d)) := by
  obtain ⟨keys, nd, cover, hs⟩ := h
  by_cases mem : key ∈ keys
  · exact ⟨keys, nd, mem, cover, hs⟩
  · have zero : L.creditAt p d db key = 0 := by
      unfold Meas.creditAt accountCreditAt
      cases ha : db.accts key with
      | none => rfl
      | some a =>
        have no : ¬ (IsMktAcct p a ∧ (mktOf a).dex = d) := fun live => mem (cover key a ⟨ha, live⟩)
        simp [no]
    exact ⟨key :: keys, List.nodup_cons.mpr ⟨mem, nd⟩, by simp,
      fun k a live => List.mem_cons_of_mem _ (cover k a live), by simp [sumListMap, zero, hs]⟩

/-- One changed market credit, with an exact natural-number DEX bucket delta. -/
theorem Sums.of_single_update {p d key : Pubkey} {db post : AccountDb}
    (h : Sums L p db d)
    (cover : ∀ k a, MarketAt p d post k a → k = key ∨ ∃ old, MarketAt p d db k old)
    (other : ∀ k, k ≠ key → L.creditAt p d post k = L.creditAt p d db k)
    (delta : L.dv (dexOf (post.acctOrEmpty d)) + L.creditAt p d db key =
      L.dv (dexOf (db.acctOrEmpty d)) + L.creditAt p d post key) :
    Sums L p post d := by
  obtain ⟨keys, nd, mem, hc, hs⟩ := h.with_key (key := key)
  have update := sumListMap_update_nodup (L.creditAt p d db) keys key
    (L.creditAt p d post key) nd mem
  have eq := sumListMap_congr (L.creditAt p d post)
    (fun k => if k = key then L.creditAt p d post key else L.creditAt p d db k)
    keys fun k _ => by
      by_cases he : k = key
      · simp [he]
      · simp [he, other k he]
  refine ⟨keys, nd, fun k a live => ?_, ?_⟩
  · rcases cover k a live with he | ⟨old, hl⟩
    · exact he ▸ mem
    · exact hc k old hl
  · omega

private theorem Sums.accountCreditAt_external {w : TypedWorld} {ext key : Pubkey} {db post : AccountDb}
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

theorem Sums.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : Sums L w.progId db w.dexKey) (inv : w.Inv db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    Sums L w.progId post w.dexKey := by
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
    Sums.accountCreditAt_external ne step own (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩
  intro k a ha
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 (own a ha.2).1 (own a ha.2).2
  exact cover k old ⟨ho, ha.2⟩

def KeyPres (L : Meas) (p d : Pubkey) (c post : AccountDb) (k : Pubkey) : Prop :=
  L.creditAt p d post k = L.creditAt p d c k ∧
    ∀ a, MarketAt p d post k a → ∃ old, MarketAt p d c k old

theorem credit_lookup {p d k : Pubkey} {db : AccountDb} {a : ChainAcct}
    (ha : db.accts k = some a) : L.creditAt p d db k =
      if IsMktAcct p a ∧ (mktOf a).dex = d then L.credit a else 0 := by
  unfold Meas.creditAt
  unfold TypedChainSums.accountCreditAt
  rw [ha]
  by_cases hl : IsMktAcct p a ∧ (mktOf a).dex = d
  · simp [hl]
  · simp [hl]

theorem pair {p d k : Pubkey} {a b : ChainAcct}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (live : (IsMktAcct p b ∧ (mktOf b).dex = d) ↔ (IsMktAcct p a ∧ (mktOf a).dex = d))
    (credit : L.credit b = L.credit a) : KeyPres L p d c post k := by
  constructor
  · rw [credit_lookup ha, credit_lookup hb, credit]
    simp only [live]
  · intro b' hl
    cases Option.some.inj (hb.symm.trans hl.1)
    exact ⟨a, ha, live.mp hl.2⟩

theorem sized {p d k : Pubkey} {a b : ChainAcct} {sz : Nat}
    (ha : c.accts k = some a) (hb : post.accts k = some b)
    (sa : a.data.size = sz) (sb : b.data.size = sz)
    (ne : sz ≠ Market.size.toNat) : KeyPres L p d c post k := by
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
    (fr : CreditFrame c post D) (clean : ¬ D k) : KeyPres L p d c post k := by
  cases ha : c.accts k with
  | none =>
    have no : ∀ a, post.accts k = some a → ¬ IsMktAcct p a := fun a hp live => by
      have sz := (fr.absent k clean ha a hp).2
      exact (by decide : (0 : Nat) ≠ Market.size.toNat) (sz.symm.trans live.2.1)
    refine ⟨?_, fun a hl => (no a hl.1 hl.2.1).elim⟩
    unfold Meas.creditAt TypedChainSums.accountCreditAt
    rw [ha]
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [no b hb]
  | some a =>
    obtain ⟨b, hb, ho, hd⟩ := fr.present k a clean ha
    apply pair ha hb
    · simp only [IsMktAcct, mktOf, ho, hd]
    · simp only [Meas.credit, mktOf, hd]

theorem preserve (h : Sums L w.progId c w.dexKey)
    (keys : ∀ k, KeyPres L w.progId w.dexKey c post k)
    (credit : L.dv (dexOf (post.acctOrEmpty w.dexKey)) =
      L.dv (dexOf (c.acctOrEmpty w.dexKey))) : Sums L w.progId post w.dexKey := by
  obtain ⟨ks, nd, cover, hs⟩ := h
  refine ⟨ks, nd, ?_, ?_⟩
  · intro k a hl
    obtain ⟨old, ho⟩ := (keys k).2 a hl
    exact cover k old ho
  · rw [sumListMap_congr _ _ ks (fun k _ => (keys k).1), hs, credit]

theorem nonlive_key {p d k : Pubkey}
    (noPre : ∀ a, c.accts k = some a → ¬ IsMktAcct p a)
    (noPost : ∀ a, post.accts k = some a → ¬ IsMktAcct p a) : KeyPres L p d c post k := by
  refine ⟨?_, fun a hl => (noPost a hl.1 hl.2.1).elim⟩
  unfold Meas.creditAt accountCreditAt
  cases ha : c.accts k with
  | none =>
    cases hb : post.accts k with
    | none => rfl
    | some b => simp [noPost b hb]
  | some a =>
    cases hb : post.accts k with
    | none => simp [noPre a ha]
    | some b => simp [noPre a ha, noPost b hb]

theorem avoid_frame {W : Ptr → Prop} {D : Pubkey → Prop}
    (bounds : AgaveTxBounds c metas signers ix)
    (mem : MemStackOr (serializeTx c metas signers ix w.progId) sPost W)
    (avoid : SlotsAvoid c metas signers D W) : CreditFrame c (commitTx c metas signers sPost) D := by
  have fr := accountFrame_of_avoid bounds rfl mem avoid
  exact ⟨fun k a hn ha => by
    obtain ⟨a', ha', ho, hd, _⟩ := fr.present k a hn ha
    exact ⟨a', ha', ho, hd⟩, fr.absent⟩

end Percolator.Verify.AbstractCoreRelWireBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreRelWireBase."
