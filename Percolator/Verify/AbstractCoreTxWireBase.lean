import Percolator.Verify.AbstractWindDownLosingComplete
import Percolator.Verify.AbstractPoolBucketTrace
import Percolator.Verify.AbstractTradeWire1
import LeanSVM.Verify.Hygiene

/-!
# Per-market predicate transport: the chain-level base of `AbstractCoreTxWire*`

For an arbitrary per-market state predicate `P : Market → Prop`, `AllMkts P` says every live market
of `(prog, dex)` satisfies `P`. This leaf holds everything that never looks inside `P`: the
key-level transport combinators (`KeyOk`), the tick / external / genesis cases of the chain step,
the kernel step record `PStep`, and stack-only / disjoint-span transport of `P (Market.read s m)`.
-/

namespace Percolator.Verify.AbstractCoreTxWireBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs TypedChainComposition TypedChainSums AbstractMarketSumsTransport
open AbstractTradeWire1 TypedGenesisNonFlatBacking AbstractPoolBucketBase
open AgaveAuto TxCommitFrame FrameAuto SymExec SvmPeel Classical

variable {P : Market → Prop}

/-- Chain-level invariant: every live market of `(prog, dex)` satisfies `P`. -/
def AllMkts (P : Market → Prop) (prog dex : Pubkey) (db : AccountDb) : Prop :=
  ∀ k a, MarketAt prog dex db k a → P (mktOf a)

theorem AllMkts.of_accts_eq {p d : Pubkey} {db post : AccountDb}
    (h : AllMkts P p d db) (eq : post.accts = db.accts) : AllMkts P p d post := by
  cases db
  cases eq
  exact h

theorem AllMkts.of_external {w : TypedWorld} {ext : Pubkey} {db post : AccountDb}
    (h : AllMkts P w.progId w.dexKey db) (ne : ext ≠ w.progId)
    (step : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners db post) :
    AllMkts P w.progId w.dexKey post := by
  intro k a ha
  have magicNe : byteArrayReadU32 a.data 0 ≠ 0 :=
    fun e => absurd (ha.2.1.2.2.symm.trans e) (by decide)
  obtain ⟨old, _, ho, _, rfl⟩ := ext_backtrack ne step ha.1 ha.2.1.1 magicNe
  exact h k old ⟨ho, ha.2⟩

theorem AllMkts.of_initDex_genesis (P : Market → Prop) (w : TypedWorld)
    {c0 c1 : AccountDb} {signers : List Pubkey} {mintKey payer : Pubkey}
    (genesis : AbstractGenesisReachable.CleanGenesis w c0 mintKey payer)
    (step : AbstractGenesisReachable.InitDexStep w c0 signers mintKey payer c1) :
    AllMkts P w.progId w.dexKey c1 := by
  have f := (AbstractGenesisReachable.genesis_initDex_establishes_globalInv w genesis step).2
  exact fun k a h => (f.noMarket k a h.1 h.2.1).elim

/-- Key-level transport predicate for `AllMkts P`. -/
def KeyOk (P : Market → Prop) (p d : Pubkey) (post : AccountDb) (k : Pubkey) : Prop :=
  ∀ a, MarketAt p d post k a → P (mktOf a)

theorem keyOk_of_sized {p d k : Pubkey} {post : AccountDb} {a : ChainAcct} {sz : Nat}
    (ha : post.accts k = some a) (hsz : a.data.size = sz) (ne : sz ≠ Market.size.toNat) :
    KeyOk P p d post k := by
  intro b hb
  cases Option.some.inj (ha.symm.trans hb.1)
  exact (ne (hsz.symm.trans hb.2.1.2.1)).elim

theorem keyOk_of_nonlive {p d k : Pubkey} {post : AccountDb}
    (no : ∀ a, post.accts k = some a → ¬ IsMktAcct p a) : KeyOk P p d post k :=
  fun a ha => (no a ha.1 ha.2.1).elim

theorem keyOk_of_framed {p d k : Pubkey} {c post : AccountDb} {D : Pubkey → Prop}
    (h : AllMkts P p d c) (fr : CreditFrame c post D) (clean : ¬ D k) :
    KeyOk P p d post k := by
  intro b hb
  cases ha : c.accts k with
  | none =>
    have sz := (fr.absent k clean ha b hb.1).2
    exact ((by decide : (0 : Nat) ≠ 464) (sz.symm.trans hb.2.1.2.1)).elim
  | some a =>
    obtain ⟨b', hb', ho, hd⟩ := fr.present k a clean ha
    cases Option.some.inj (hb'.symm.trans hb.1)
    have liveA : MarketAt p d c k a := by
      have hm := hb.2
      simp only [IsMktAcct, mktOf, ho, hd] at hm
      exact ⟨ha, hm⟩
    have old := h k a liveA
    simpa only [mktOf, hd] using old

/-- A token-style account kept bytewise by the transaction stays `KeyOk`. -/
theorem keyOk_of_kept {p d k : Pubkey} {c post : AccountDb} (h : AllMkts P p d c)
    (keep : ∀ a, c.accts k = some a → ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data)
    (keepNone : c.accts k = none → ∀ a', post.accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0) :
    KeyOk P p d post k :=
  keyOk_of_framed h (D := fun x => x ≠ k)
    ⟨fun _ a hn ha => by
      simp only [ne_eq, Decidable.not_not] at hn
      subst hn
      exact keep a ha,
    fun _ hn hNone a' ha' => by
      simp only [ne_eq, Decidable.not_not] at hn
      subst hn
      exact keepNone hNone a' ha'⟩ (by simp)

/-- Stack-only memory motion leaves `P (Market.read · m)` in place. -/
theorem P_of_stackOnly {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (f : MemStackOr s t (fun _ => False)) (h : P (Market.read s m)) : P (Market.read t m) :=
  (Market.read_eq_of_memStackOr vm f fun _ _ bad => bad) ▸ h

/-- Preservation of `P` on the market at `m` together with stack monotonicity across a kernel step. -/
def PStep (P : Market → Prop) (s t : SvmState) (m : Ptr) : Prop :=
  (P (Market.read s m) → P (Market.read t m)) ∧ t.stackSp.toNat ≤ s.stackSp.toNat

theorem PStep.refl (s : SvmState) (m : Ptr) : PStep P s s m := ⟨id, Nat.le_refl _⟩

theorem PStep.trans {s t u : SvmState} {m : Ptr} (a : PStep P s t m) (b : PStep P t u m) :
    PStep P s u m :=
  ⟨fun h => b.1 (a.1 h), Nat.le_trans b.2 a.2⟩

theorem PStep.of_stackOnly {m : Ptr} (vm : SpanValid m Market.size) {s t : SvmState}
    (f : MemStackOr s t (fun _ => False)) (hSp : t.stackSp.toNat ≤ s.stackSp.toNat) : PStep P s t m :=
  ⟨P_of_stackOnly vm f, hSp⟩

/-- Run a bound action through its spec. -/
theorem specVia {α β : Type} {act : SolanaM α} {f : α → SolanaM β} {s t : SvmState} {r : β}
    {P : α → SvmState → Prop} (run : (act >>= f) s = .ok r t) (spec : ∀ {v u}, act s = .ok v u → P v u) :
    ∃ v u, P v u ∧ f v u = .ok r t :=
  let ⟨v, u, ok, next⟩ := (bind_ok_iff ..).mp run
  ⟨v, u, spec ok, next⟩

/-- A pure conditional load leaves the state in place. -/
theorem specDoIfSame {α β : Type} {c : Prop} [Decidable c] {act : SolanaM α} {v0 : α}
    {k : α → SolanaM β} {s t : SvmState} {r : β} (hm : PureM act)
    (h : (if c then (act >>= k) else (pure v0 >>= k)) s = .ok r t) : ∃ v, k v s = .ok r t := by
  obtain ⟨v, _, hs, hk⟩ := KernelSpecs.do_if_val_jp_ok h
  by_cases hc : c
  · exact ⟨v, (hm _ _ _ (by simpa only [hc, ↓reduceIte] using hs)) ▸ hk⟩
  · exact ⟨v, ((pure_ok_iff ..).mp (by simpa only [hc, ↓reduceIte] using hs)).2 ▸ hk⟩

/-- Peel the optional fee-recipient guard. -/
theorem specPeelFeeGuard {α : Type} {c : Prop} [Decidable c] {g1 : Bool} {e1 p e2 : UInt64}
    {k : SolanaM α} {s t : SvmState} {r : α} (h : (if c then (SolanaM.require g1 e1 >>= fun _ =>
      Core.Kernels.pubkeyIsZero p >>= fun b => SolanaM.require (!b) e2 >>= fun _ => k) else k) s = .ok r t) :
    k s = .ok r t := by
  by_cases hc : c
  · obtain ⟨_, _, hs, h⟩ := (bind_ok_iff ..).mp (SvmPeel.bind_require_ok (by simpa only [hc, ↓reduceIte] using h)).2
    exact (SvmPeel.bind_require_ok (PeelFrameAuto.pureM_pubkeyIsZero p _ _ _ hs ▸ h)).2
  · simpa only [hc, ↓reduceIte] using h

end Percolator.Verify.AbstractCoreTxWireBase

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTxWireBase."
