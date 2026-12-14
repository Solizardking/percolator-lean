import Percolator.Verify.TypedOiLeRawBase
import Percolator.Verify.TypedGenesisReachable
import LeanSVM.Verify.Hygiene

/-!
# Valid Market Status Invariant (`STATUS_ACTIVE | STATUS_WINDDOWN | STATUS_RESOLVED`)

Defines `ValidMktStatus` and `AllMarketsValidStatus`, along with frame/transport helpers
and the clean `InitDex` genesis base case.
-/

namespace Percolator.Verify.TypedMarketStatusBase

open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedChainSums
open TypedMarketSumsTransport TypedGenesisNonFlatBacking TypedPoolBucketBase Classical

def ValidMktStatus (M : Market) : Prop :=
  M.status = STATUS_ACTIVE ∨ M.status = STATUS_WINDDOWN ∨ M.status = STATUS_RESOLVED

def AllMarketsValidStatus (prog dex : Pubkey) (db : AccountDb) : Prop :=
  ∀ k a, MarketAt prog dex db k a → ValidMktStatus (mktOf a)

def StatusKeyOk (prog dex : Pubkey) (db : AccountDb) (k : Pubkey) : Prop :=
  ∀ a, MarketAt prog dex db k a → ValidMktStatus (mktOf a)

theorem statusKey_of_sized {p d k : Pubkey} {db : AccountDb} {a : ChainAcct} {sz : Nat}
    (ha : db.accts k = some a) (hs : a.data.size = sz) (ne : sz ≠ Market.size.toNat) :
    StatusKeyOk p d db k := by
  intro a' ha'
  cases Option.some.inj (ha.symm.trans ha'.1)
  exact absurd (hs.symm.trans ha'.2.1.2.1) ne

theorem statusKey_of_nonlive {p d k : Pubkey} {db : AccountDb}
    (h : ∀ a, db.accts k = some a → ¬ IsMktAcct p a) : StatusKeyOk p d db k :=
  fun a ha => absurd ha.2.1 (h a ha.1)

theorem statusKey_of_framed {p d k : Pubkey} {c post : AccountDb} {D : Pubkey → Prop}
    (h : AllMarketsValidStatus p d c) (fr : CreditFrame c post D) (nd : ¬ D k) :
    StatusKeyOk p d post k := by
  intro b hb
  cases ha : c.accts k with
  | none =>
    have sz := (fr.absent k nd ha b hb.1).2
    exact ((by decide : (0 : Nat) ≠ 464) (sz.symm.trans hb.2.1.2.1)).elim
  | some a =>
    obtain ⟨b2, hb2, hown, hdata⟩ := fr.present k a nd ha
    cases Option.some.inj (hb2.symm.trans hb.1)
    have hPre : MarketAt p d c k a :=
      ⟨ha, ⟨hown.symm.trans hb.2.1.1, hdata ▸ hb.2.1.2.1,
        by
          rw [mktOf, ← hdata]
          exact hb.2.1.2.2⟩,
        by
          rw [mktOf, ← hdata]
          exact hb.2.2⟩
    have hOld := h k a hPre
    rw [mktOf, hdata]
    exact hOld

theorem AllMarketsValidStatus.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : AllMarketsValidStatus p d db) (eq : post.accts = db.accts) :
    AllMarketsValidStatus p d post := by
  cases db
  cases eq
  exact h

theorem AllMarketsValidStatus.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : AllMarketsValidStatus w.progId w.dexKey db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    AllMarketsValidStatus w.progId w.dexKey post := by
  intro k a ha
  have magicNe : byteArrayReadU32 a.data 0 ≠ 0 :=
    fun e => absurd (ha.2.1.2.2.symm.trans e) (by decide)
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 ha.2.1.1 magicNe
  exact h k old ⟨ho, ha.2⟩

theorem AllMarketsValidStatus.of_initDex_genesis (w : TypedWorld)
    {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : TypedGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : TypedGenesisReachable.InitDexStep w c0 signers mintKey payer c1) :
    AllMarketsValidStatus w.progId w.dexKey c1 := by
  have f := (TypedGenesisReachable.genesis_initDex_establishes_globalInv w genesis step).2
  exact fun k a h => (f.noMarket k a h.1 h.2.1).elim

#print axioms AllMarketsValidStatus.of_external
#print axioms AllMarketsValidStatus.of_initDex_genesis

end Percolator.Verify.TypedMarketStatusBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedMarketStatusBase."
