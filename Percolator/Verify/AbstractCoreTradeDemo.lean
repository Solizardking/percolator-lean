/-
  Percolator.Verify.AbstractCoreTradeDemo
  Milestone M6b Two-Tier Refinement Demo (Op 10 `refreshLeg`, Op 11 `trade`,
  Op 12 `liquidate`, Op 23 `tradeWithMatcher`):
  1. Pure Layer-2 invariant `AbstractTradeInv`: DEX 5-bucket conservation +
     SPL vault backing (`splVault ≥ dex.vaultBalance`) + `MktGlobalInv` +
     frozen market rules (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers).
  2. Pure Layer-2 preservation proof across all 4 trading & liquidation opcodes.
  3. Three-line lift to arbitrary compiled `AccountDb` traces via `sim_lifts_inv`.
  4. Non-vacuity witness on `AbstractCoreWitness.witnessWorld`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreTradeBridge
import Percolator.Verify.AbstractCoreTradeOps
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreTradeDemo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreTradeBridge
open Percolator.Verify.AbstractCoreTradeOps Percolator.Verify.AbstractCoreWitness

/-! ## 1. Pure Layer-2 Trading & Liquidation Protocol Invariant -/

/-- Frozen market rule table indexed by market pubkey. -/
abbrev FrozenRuleMap := Pubkey → Option ((Pubkey × Pubkey × Pubkey × Pubkey) × MarketRules)

/-- Pure Layer-2 protocol invariant for trading & liquidation:
    1. Single tracked DEX at `dexKey`.
    2. DEX 5-bucket conservation (`DexBucketsConserved d`).
    3. SPL vault backing (`w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal`).
    4. Every market satisfies `MktGlobalInv` and preserves its frozen rules `frozenRules`. -/
structure AbstractTradeInv (dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (w : AbstractWorld) : Prop where
  singleDex : ∀ k d, w.dex k = some d → k = dexKey
  dexBacked : ∃ d vBal,
    w.dex dexKey = some d ∧ DexBucketsConserved d ∧
    w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal
  mktInv : ∀ k m, w.markets k = some m →
    MktGlobalInv m ∧ (∀ r, frozenRules k = some r → mktFrozenFields m = r)

/-! ## 2. Pure Layer-2 Preservation Proof for All 4 Opcodes -/

private theorem singleDex_upd {dexKey : Pubkey} {w : AbstractWorld} {d' : Dex}
    (hS : ∀ k d, w.dex k = some d → k = dexKey) :
    ∀ k d, mapUpdate w.dex dexKey d' k = some d → k = dexKey := fun k d hk => by
  by_cases hEq : k = dexKey
  · exact hEq
  · rw [mapUpdate_ne _ _ hEq] at hk
    exact hS k d hk

private theorem mktInv_upd {frozenRules : FrozenRuleMap} {w : AbstractWorld}
    {kM : Pubkey} {m m' : Market}
    (hMInv : ∀ k x, w.markets k = some x → MktGlobalInv x ∧ (∀ r, frozenRules k = some r → mktFrozenFields x = r))
    (hOld : w.markets kM = some m)
    (hInv' : MktGlobalInv m') (hFrz' : mktFrozenFields m' = mktFrozenFields m) :
    ∀ k x, mapUpdate w.markets kM m' k = some x →
      MktGlobalInv x ∧ (∀ r, frozenRules k = some r → mktFrozenFields x = r) := fun k x hx => by
  by_cases hk : k = kM
  · subst hk
    rw [mapUpdate_self] at hx
    cases hx
    exact ⟨hInv', fun r hr => hFrz'.trans ((hMInv k m hOld).2 r hr)⟩
  · rw [mapUpdate_ne _ _ hk] at hx
    exact hMInv k x hx

private theorem mktInv_updList {frozenRules : FrozenRuleMap} {w : AbstractWorld}
    {upds : List (Pubkey × Market)}
    (hMInv : ∀ k x, w.markets k = some x → MktGlobalInv x ∧ (∀ r, frozenRules k = some r → mktFrozenFields x = r))
    (hNd : (upds.map Prod.fst).Nodup)
    (hUpds : ∀ kv ∈ upds, ∃ m, w.markets kv.1 = some m ∧ MktGlobalInv kv.2 ∧ mktFrozenFields kv.2 = mktFrozenFields m) :
    ∀ k x, mapUpdateList w.markets upds k = some x →
      MktGlobalInv x ∧ (∀ r, frozenRules k = some r → mktFrozenFields x = r) := fun k x hx => by
  by_cases hMem : ∃ kv ∈ upds, kv.1 = k
  · obtain ⟨⟨km, mv⟩, hIn, rfl⟩ := hMem
    rw [mapUpdateList_mem w.markets hNd hIn] at hx
    cases hx
    obtain ⟨m, hOld, hInv', hFrz'⟩ := hUpds (km, x) hIn
    exact ⟨hInv', fun r hr => hFrz'.trans ((hMInv km m hOld).2 r hr)⟩
  · rw [mapUpdateList_of_not_mem w.markets upds fun kv hm eq => hMem ⟨kv, hm, eq⟩] at hx
    exact hMInv k x hx

/-- All 4 trading & liquidation Core opcodes (Op 10, 11, 12, 23) preserve `AbstractTradeInv`
    in pure Layer-2 math (ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers). -/
theorem abstractTradeStep_preserves_inv (dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (w w' : AbstractWorld) (hI : AbstractTradeInv dexKey frozenRules w)
    (hStep : AbstractTradeStep w w') : AbstractTradeInv dexKey frozenRules w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0⟩ := hI.dexBacked
  cases hStep with
  | mk op hOp =>
    cases op with
    | refreshLeg kD kM _ =>
      obtain ⟨d, d', m, m', _, _, hD, hM, _, _, _, hK, _, _, _, _, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMInv', hFrz', _, hVP, hVB, hCon'⟩ := hK (hI.mktInv kM m hM).1 hCon0
      exact ⟨singleDex_upd hI.singleDex,
        ⟨d', vBal0, mapUpdate_self .., hCon', hVP ▸ hV0, hVB ▸ hVLe0⟩,
        mktInv_upd hI.mktInv hM hMInv' hFrz'⟩
    | trade kD kM _ _ =>
      obtain ⟨d, d', m, m', _, _, _, _, hD, hM, _, _, _, _, _, hDP, hMP, _, _, _, _, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      exact ⟨singleDex_upd hI.singleDex,
        ⟨d', vBal0, mapUpdate_self .., hDP.2.2.2.2 hCon0,
          hDP.2.2.1 ▸ hV0, hDP.2.2.2.1 ▸ hVLe0⟩,
        mktInv_upd hI.mktInv hM (hMP.2.2.2.2.2.2.2 (hI.mktInv kM m hM).1) hMP.2.2.2.2.2.2.1⟩
    | liquidate kD kM _ kVa _ fee =>
      obtain ⟨d, d', m, m', _, _, _, spl', hD, hM, _, _, _, hDV, hK, _, _, _, hSpl, _, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMInv', hCon', hFrz', _, hVP, hVB⟩ := hK (hI.mktInv kM m hM).1 hCon0
      refine ⟨singleDex_upd hI.singleDex, ?_, mktInv_upd hI.mktInv hM hMInv' hFrz'⟩
      rcases hSpl with ⟨hZ, hSEq⟩ | ⟨_, kT, vB, lB, hNe, hV, _, hFeeLe, _, hSEq⟩
      · refine ⟨d', vBal0, mapUpdate_self .., hCon', ?_, ?_⟩
        · dsimp only
          rw [hSEq, hVP]
          exact hV0
        · rw [hZ] at hVB
          have hZero : (0 : UInt64).toNat = 0 := rfl
          omega
      · obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
        refine ⟨d', vB - fee.toNat, mapUpdate_self .., hCon', ?_, ?_⟩
        · dsimp only
          rw [hSEq, hVP, hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self]
        · omega
    | tradeWithMatcher kD _ _ kC _ =>
      obtain ⟨d, d', _, _, _, _, mktUpds, spl', hD, _, _, _, _, _, hCNone, hSplNe, hDP, _, _, _,
        rfl, hNd, hMkts, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      have hNeCtx : d.vaultPda ≠ kC := fun eq => nomatch ((eq ▸ hV0).symm.trans hCNone)
      refine ⟨singleDex_upd hI.singleDex,
        ⟨d', vBal0, mapUpdate_self .., hDP.2.2.2.2 hCon0, ?_, hDP.2.2.2.1 ▸ hVLe0⟩,
        mktInv_updList hI.mktInv hNd fun kv hkv => ?_⟩
      · dsimp only
        rw [hDP.2.2.1, hSplNe d.vaultPda hNeCtx]
        exact hV0
      · obtain ⟨m, hOld, hMP, _, _⟩ := hMkts kv hkv
        exact ⟨m, hOld, hMP.2.2.2.2.2.2.2 (hI.mktInv kv.1 m hOld).1, hMP.2.2.2.2.2.2.1⟩

/-! ## 3. Three-Line Lift to Arbitrary Compiled `AccountDb` Traces -/

/-- **Compiled 4-Op Trading & Liquidation Trace Theorem**: DEX 5-bucket conservation,
    SPL vault backing (`splVault ≥ dex.vaultBalance`), `MktGlobalInv`, and frozen market rules
    hold across arbitrary compiled `AccountDb` traces of Op 10, 11, 12, and 23 — lifted in 3 lines! -/
theorem compiled_trade_slice_trace_inv (progId dexKey : Pubkey)
    (frozenRules : FrozenRuleMap) (hCpi : VerifyCpiHandler)
    {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : AbstractTradeInv dexKey frozenRules w₀)
    (hTr : AbstractTrace (CompiledTradeSliceStep progId hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ AbstractTradeInv dexKey frozenRules wₙ :=
  sim_lifts_inv (compiled_trade_slice_refines progId hCpi)
    (abstractTradeStep_preserves_inv dexKey frozenRules) hR₀ hI₀ hTr

/-! ## 4. Concrete Non-Vacuity Witness on `AbstractCoreWitness.witnessWorld` -/

/-- Non-vacuity: `AbstractTradeInv` holds on `witnessWorld` (empty market rule map). -/
theorem trade_demo_witness_inv :
    AbstractTradeInv witnessDexKey (fun _ => none) witnessWorld where
  singleDex := fun k d hd => by
    dsimp only [witnessWorld] at hd
    by_cases h : k = witnessDexKey
    · exact h
    · simp [h] at hd
  dexBacked := ⟨dexOf witnessDexAcct, 0, by simp [witnessWorld], witness_dex_ok.2.1,
    by simp [witnessWorld, witness_dex_ok.2.2.1],
    by rw [witness_dex_ok.2.2.2.1]
       exact Nat.zero_le _⟩
  mktInv := fun _ _ hm => nomatch hm

end Percolator.Verify.AbstractCoreTradeDemo

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTradeDemo."
