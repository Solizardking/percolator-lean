/-
  Percolator.Verify.AbstractCore21Helpers
  Pure Layer-2 Tier-A invariant definitions (`TierAInv`, `IsOutflowStep`, `StepRulesFrozen`,
  `TierAStepPost`, `ForeignVaultIsolated`) and reusable preservation helpers.
-/
import Percolator.Verify.AbstractCore14Demo
import Percolator.Verify.AbstractCoreMaintOps
import Percolator.Verify.AbstractCoreTradeOps
import Percolator.Verify.AbstractCore21CapHelpers
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21Helpers

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCore21CapHelpers

/-! ## 1. Pure Layer-2 Tier-A Invariant, Frozen Rules & Outflow Predicate -/

/-- Pure Layer-2 Tier-A invariant scoped to `dexKey`: 5-bucket conservation, SPL vault backing,
    exact `portfolioCapitalSum = d.totalCapital` across all `dexKey` portfolios,
    `MktGlobalInv` on every live market of `dexKey`, and frozen DEX authorities. -/
structure TierAInv (dexKey : Pubkey) (qMint vPda : Pubkey) (w : AbstractWorld) : Prop where
  dexBacked : ∃ d vBal,
    w.dex dexKey = some d ∧ DexBucketsConserved d ∧
    w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal ∧
    d.quoteMint = qMint ∧ d.vaultPda = vPda ∧
    PortfolioCapConserved dexKey d w
  mktGlobal : ∀ k m, w.markets k = some m → m.dex = dexKey → MktGlobalInv m

/-- The exact 5 Core opcodes permitted to debit `dexKey`'s SPL vault (`Op 7, 9, 12, 21, 25`). -/
def IsOutflowStep (dexKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  (∃ kP kT kV amt, WithdrawStep dexKey kP kT kV amt w w') ∨
  (∃ kM kT kV amt, AbstractPoolOpStep (.withdrawInsurance dexKey kM kT kV amt) w w') ∨
  (∃ kM kT kV amt, AbstractPoolOpStep (.withdrawBuffer dexKey kM kT kV amt) w w') ∨
  (∃ kM kT kV amt, AbstractAdminOpStep (.claimReward dexKey kM kT kV amt) w w') ∨
  (∃ kM kV kVa isTk fee, LiquidateStep dexKey kM kV kVa isTk fee w w')

/-- Single-step frozen-rules predicate across `dexKey` and surviving markets of `dexKey`. -/
def StepRulesFrozen (dexKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  (∀ d d', w.dex dexKey = some d → w'.dex dexKey = some d' →
    d'.quoteMint = d.quoteMint ∧ d'.vaultPda = d.vaultPda) ∧
  (∀ k m m', w.markets k = some m → m.dex = dexKey → w'.markets k = some m' →
    mktFrozenFields m' = mktFrozenFields m)

/-- Combined postcondition of one 21-opcode Tier-A step (Promises 1, 2, and 3). -/
def TierAStepPost (dexKey qMint vPda : Pubkey) (w w' : AbstractWorld) : Prop :=
  TierAInv dexKey qMint vPda w' ∧ StepRulesFrozen dexKey w w' ∧
  (¬ IsOutflowStep dexKey w w' → ∀ d d' vBal vBal', w.dex dexKey = some d → w'.dex dexKey = some d' →
    w.splBalances d.vaultPda = some vBal → w'.splBalances d'.vaultPda = some vBal' → vBal ≤ vBal')

/-- Isolates `dexKey`'s vault PDA (`d0.vaultPda`) from foreign-DEX SPL transfers. -/
def ForeignVaultIsolated (dexKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  ∀ d0 vBal0, w.dex dexKey = some d0 → w.splBalances d0.vaultPda = some vBal0 →
    (∀ kD kP kS kV amt, kD ≠ dexKey → DepositStep kD kP kS kV amt w w' → kS ≠ d0.vaultPda) ∧
    (∀ kD kP kT kV amt, kD ≠ dexKey → WithdrawStep kD kP kT kV amt w w' → kV ≠ d0.vaultPda) ∧
    (∀ kD kM kS kV amt, kD ≠ dexKey →
      AbstractPoolOpStep (.depositInsurance kD kM kS kV amt) w w' → kS ≠ d0.vaultPda) ∧
    (∀ kD kM kS kV amt, kD ≠ dexKey →
      AbstractPoolOpStep (.depositBuffer kD kM kS kV amt) w w' → kS ≠ d0.vaultPda) ∧
    (∀ kD kM kT kV amt, kD ≠ dexKey →
      AbstractPoolOpStep (.withdrawInsurance kD kM kT kV amt) w w' → kV ≠ d0.vaultPda) ∧
    (∀ kD kM kT kV amt, kD ≠ dexKey →
      AbstractPoolOpStep (.withdrawBuffer kD kM kT kV amt) w w' → kV ≠ d0.vaultPda) ∧
    (∀ kD kM kT kV amt, kD ≠ dexKey →
      AbstractAdminOpStep (.claimReward kD kM kT kV amt) w w' → kV ≠ d0.vaultPda) ∧
    (∀ kD kM kV kVa isTk fee, kD ≠ dexKey → 0 < fee.toNat →
      LiquidateStep kD kM kV kVa isTk fee w w' → kVa ≠ d0.vaultPda)

/-! ## 2. Pure Layer-2 Map-Update & Step Helpers -/

theorem mktGlobal_upd {dexKey : Pubkey} {w : AbstractWorld} {kM : Pubkey} {m' : Market}
    (hG : ∀ k m, w.markets k = some m → m.dex = dexKey → MktGlobalInv m)
    (hInv' : m'.dex = dexKey → MktGlobalInv m') :
    ∀ k m, mapUpdate w.markets kM m' k = some m → m.dex = dexKey → MktGlobalInv m := fun k m hm hDex => by
  by_cases hEq : k = kM
  · subst hEq
    rw [mapUpdate_self] at hm
    cases hm
    exact hInv' hDex
  · rw [mapUpdate_ne _ _ hEq] at hm
    exact hG k m hm hDex

theorem mktFrz_upd {dexKey : Pubkey} {w : AbstractWorld} {kM : Pubkey} {m m' : Market}
    (hOld : w.markets kM = some m)
    (hFrz : m.dex = dexKey → mktFrozenFields m' = mktFrozenFields m) :
    ∀ k x x', w.markets k = some x → x.dex = dexKey → mapUpdate w.markets kM m' k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx hDex hx' => by
  by_cases hEq : k = kM
  · subst hEq
    rw [mapUpdate_self] at hx'
    cases hx'
    cases Option.some.inj (hOld.symm.trans hx)
    exact hFrz hDex
  · rw [mapUpdate_ne _ _ hEq] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    rfl

theorem dexFrz_upd {dexKey : Pubkey} {w : AbstractWorld} {d d' : Dex}
    (hOld : w.dex dexKey = some d) (hQ : d'.quoteMint = d.quoteMint) (hV : d'.vaultPda = d.vaultPda) :
    ∀ x x', w.dex dexKey = some x → mapUpdate w.dex dexKey d' dexKey = some x' →
      x'.quoteMint = x.quoteMint ∧ x'.vaultPda = x.vaultPda := fun x x' hx hx' => by
  rw [mapUpdate_self] at hx'
  cases hx'
  cases Option.some.inj (hOld.symm.trans hx)
  exact ⟨hQ, hV⟩

theorem mktFrz_refl (dexKey : Pubkey) (w : AbstractWorld) :
    ∀ k x x', w.markets k = some x → x.dex = dexKey → w.markets k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun _ _ _ h1 _ h2 => by
  cases Option.some.inj (h1.symm.trans h2)
  rfl

theorem dexFrz_refl (dexKey : Pubkey) (w : AbstractWorld) :
    ∀ x x', w.dex dexKey = some x → w.dex dexKey = some x' →
      x'.quoteMint = x.quoteMint ∧ x'.vaultPda = x.vaultPda := fun _ _ h1 h2 => by
  cases Option.some.inj (h1.symm.trans h2)
  exact ⟨rfl, rfl⟩

theorem stepPost_nonOut {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    {d0 d' : Dex} {vBal0 vBal' : Nat}
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hD' : w'.dex dexKey = some d') (hV' : w'.splBalances d'.vaultPda = some vBal')
    (hGe : vBal0 ≤ vBal') (hI' : TierAInv dexKey qMint vPda w') (hF : StepRulesFrozen dexKey w w') :
    TierAStepPost dexKey qMint vPda w w' :=
  ⟨hI', hF, fun _ d1 d2 v1 v2 hd1 hd2 hv1 hv2 => by
    obtain rfl := Option.some.inj (hd1.symm.trans hD0)
    obtain rfl := Option.some.inj (hv1.symm.trans hV0)
    obtain rfl := Option.some.inj (hd2.symm.trans hD')
    obtain rfl := Option.some.inj (hv2.symm.trans hV')
    exact hGe⟩

theorem stepPost_dexMkt {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    {kM : Pubkey} {d d' : Dex} {m m' : Market}
    (hI : TierAInv dexKey qMint vPda w) (hD : w.dex dexKey = some d) (hM : w.markets kM = some m)
    (hCon' : DexBucketsConserved d') (hQ : d'.quoteMint = d.quoteMint)
    (hVP : d'.vaultPda = d.vaultPda) (hVB : d'.vaultBalance = d.vaultBalance)
    (hPCap' : PortfolioCapConserved dexKey d' w')
    (hMI' : m'.dex = dexKey → MktGlobalInv m')
    (hFrz : m.dex = dexKey → mktFrozenFields m' = mktFrozenFields m)
    (hDex' : w'.dex = mapUpdate w.dex dexKey d')
    (hMkt' : w'.markets = mapUpdate w.markets kM m')
    (hSpl' : w'.splBalances = w.splBalances) :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, _, hV0, hVLe0, hQ0, hVP0, _⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  have hD1 : w'.dex dexKey = some d' := by rw [hDex', mapUpdate_self]
  have hV1 : w'.splBalances d'.vaultPda = some vBal0 := by rw [hSpl', hVP, hV0]
  exact stepPost_nonOut hD0 hV0 hD1 hV1 (Nat.le_refl _)
    ⟨⟨d', vBal0, hD1, hCon', hV1, hVB ▸ hVLe0, hQ.trans hQ0, hVP.trans hVP0, hPCap'⟩,
      by rw [hMkt']
         exact mktGlobal_upd hI.mktGlobal hMI'⟩
    ⟨by rw [hDex']
        exact dexFrz_upd hD hQ hVP,
      by rw [hMkt']
         exact mktFrz_upd hM hFrz⟩

theorem stepPost_dep {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    {d d' : Dex} {kS kV : Pubkey} {vB sB' : Nat} {amt : UInt64}
    (hI : TierAInv dexKey qMint vPda w) (hD : w.dex dexKey = some d) (hV : w.splBalances kV = some vB)
    (hDV : d.vaultPda = kV) (hVNW : vB + amt.toNat < 2 ^ 64)
    (hDex' : w'.dex = mapUpdate w.dex dexKey d')
    (hSpl' : w'.splBalances = mapUpdate (mapUpdate w.splBalances kS sB') kV (vB + amt.toNat))
    (hVB : d'.vaultBalance = d.vaultBalance + amt) (hQ : d'.quoteMint = d.quoteMint)
    (hVP : d'.vaultPda = d.vaultPda) (hCon' : DexBucketsConserved d → DexBucketsConserved d')
    (hPCap' : PortfolioCapConserved dexKey d' w')
    (hMG' : ∀ k m, w'.markets k = some m → m.dex = dexKey → MktGlobalInv m)
    (hMF' : ∀ k m m', w.markets k = some m → m.dex = dexKey → w'.markets k = some m' →
      mktFrozenFields m' = mktFrozenFields m) :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0, _⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
  have h1 := u64_add_nat (by omega : d.vaultBalance.toNat + amt.toNat < 2 ^ 64)
  have hV' : w'.splBalances d'.vaultPda = some (vB + amt.toNat) := by
    rw [hSpl', hVP, hDV, mapUpdate_self]
  exact stepPost_nonOut hD0 hV0 (by rw [hDex', mapUpdate_self]) hV' (Nat.le_add_right _ _)
    ⟨⟨d', vB + amt.toNat, by rw [hDex', mapUpdate_self], hCon' hCon0, hV',
        by rw [hVB]
           omega, hQ.trans hQ0, hVP.trans hVP0, hPCap'⟩, hMG'⟩
    ⟨by rw [hDex']
        exact dexFrz_upd hD hQ hVP, hMF'⟩

theorem stepPost_wd {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    {d d' : Dex} {kT kV : Pubkey} {vB dB' : Nat} {amt : UInt64}
    (hI : TierAInv dexKey qMint vPda w) (hD : w.dex dexKey = some d) (hV : w.splBalances kV = some vB)
    (hDV : d.vaultPda = kV) (hNe : kT ≠ kV) (hVLe : amt.toNat ≤ d.vaultBalance.toNat)
    (hDex' : w'.dex = mapUpdate w.dex dexKey d')
    (hSpl' : w'.splBalances = mapUpdate (mapUpdate w.splBalances kV (vB - amt.toNat)) kT dB')
    (hVB : d'.vaultBalance = d.vaultBalance - amt) (hQ : d'.quoteMint = d.quoteMint)
    (hVP : d'.vaultPda = d.vaultPda) (hCon' : DexBucketsConserved d → DexBucketsConserved d')
    (hPCap' : PortfolioCapConserved dexKey d' w')
    (hMG' : ∀ k m, w'.markets k = some m → m.dex = dexKey → MktGlobalInv m)
    (hMF' : ∀ k m m', w.markets k = some m → m.dex = dexKey → w'.markets k = some m' →
      mktFrozenFields m' = mktFrozenFields m)
    (hOut : IsOutflowStep dexKey w w') :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0, _⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
  have h1 := u64_sub_nat hVLe
  have hV' : w'.splBalances d'.vaultPda = some (vB - amt.toNat) := by
    rw [hSpl', hVP, hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self]
  exact ⟨⟨⟨d', vB - amt.toNat, by rw [hDex', mapUpdate_self], hCon' hCon0, hV',
        by rw [hVB]
           omega, hQ.trans hQ0, hVP.trans hVP0, hPCap'⟩, hMG'⟩,
    ⟨by rw [hDex']
        exact dexFrz_upd hD hQ hVP, hMF'⟩, fun hNot => absurd hOut hNot⟩

theorem stepPost_pflOnly {dexKey qMint vPda : Pubkey} {w : AbstractWorld}
    {pfls' : Pubkey → Option PortfolioState} (hI : TierAInv dexKey qMint vPda w)
    (hPCap' : ∀ d, w.dex dexKey = some d → PortfolioCapConserved dexKey d w →
      PortfolioCapConserved dexKey d { w with portfolios := pfls' }) :
    TierAStepPost dexKey qMint vPda w { w with portfolios := pfls' } := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0, hCap0⟩ := hI.dexBacked
  exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
    ⟨⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0, hPCap' d0 hD0 hCap0⟩, hI.mktGlobal⟩
    ⟨dexFrz_refl dexKey w, mktFrz_refl dexKey w⟩

theorem mktFrz_insert {dexKey : Pubkey} {w : AbstractWorld} {kM : Pubkey} {mNew : Market}
    (hNoM : w.markets kM = none) :
    ∀ k x x', w.markets k = some x → x.dex = dexKey → mapUpdate w.markets kM mNew k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx _ hx' => by
  by_cases hEq : k = kM
  · exact nomatch (hEq ▸ hNoM).symm.trans hx
  · rw [mapUpdate_ne _ _ hEq] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    rfl

theorem mktGlobal_remove {dexKey : Pubkey} {w : AbstractWorld} {kM : Pubkey}
    (hG : ∀ k m, w.markets k = some m → m.dex = dexKey → MktGlobalInv m) :
    ∀ k m, AbstractCoreMaintBridge.mapRemove w.markets kM k = some m →
      m.dex = dexKey → MktGlobalInv m := fun k m hm hDex => by
  by_cases hEq : k = kM
  · subst hEq
    rw [AbstractCoreMaintBridge.mapRemove_self] at hm
    cases hm
  · rw [AbstractCoreMaintBridge.mapRemove_ne _ hEq] at hm
    exact hG k m hm hDex

theorem mktFrz_remove {dexKey : Pubkey} {w : AbstractWorld} {kM : Pubkey} :
    ∀ k x x', w.markets k = some x → x.dex = dexKey →
      AbstractCoreMaintBridge.mapRemove w.markets kM k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx _ hx' => by
  by_cases hEq : k = kM
  · subst hEq
    rw [AbstractCoreMaintBridge.mapRemove_self] at hx'
    cases hx'
  · rw [AbstractCoreMaintBridge.mapRemove_ne _ hEq] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    rfl

theorem mktGlobal_updList {dexKey : Pubkey} {w : AbstractWorld} {upds : List (Pubkey × Market)}
    (hG : ∀ k m, w.markets k = some m → m.dex = dexKey → MktGlobalInv m) (hNd : (upds.map Prod.fst).Nodup)
    (hMkts : ∀ kv ∈ upds, ∃ m, w.markets kv.1 = some m ∧ AbstractTradeWire3.MktPres m kv.2) :
    ∀ k mk, AbstractCoreTradeBridge.mapUpdateList w.markets upds k = some mk →
      mk.dex = dexKey → MktGlobalInv mk := fun k mk hmk hDex => by
  by_cases hMem : ∃ kv ∈ upds, kv.1 = k
  · obtain ⟨⟨km, mv⟩, hIn, rfl⟩ := hMem
    rw [AbstractCoreTradeBridge.mapUpdateList_mem w.markets hNd hIn] at hmk
    cases hmk
    obtain ⟨m, hOld, hMP⟩ := hMkts (km, mk) hIn
    exact hMP.2.2.2.2.2.2.2 (hG km m hOld (hMP.2.1 ▸ hDex))
  · rw [AbstractCoreTradeBridge.mapUpdateList_of_not_mem w.markets upds fun kv hm eq => hMem ⟨kv, hm, eq⟩] at hmk
    exact hG k mk hmk hDex

theorem mktFrz_updList {dexKey : Pubkey} {w : AbstractWorld} {upds : List (Pubkey × Market)}
    (hNd : (upds.map Prod.fst).Nodup)
    (hMkts : ∀ kv ∈ upds, ∃ m, w.markets kv.1 = some m ∧ AbstractTradeWire3.MktPres m kv.2) :
    ∀ k x x', w.markets k = some x → x.dex = dexKey →
      AbstractCoreTradeBridge.mapUpdateList w.markets upds k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx _ hx' => by
  by_cases hMem : ∃ kv ∈ upds, kv.1 = k
  · obtain ⟨⟨km, mv⟩, hIn, rfl⟩ := hMem
    rw [AbstractCoreTradeBridge.mapUpdateList_mem w.markets hNd hIn] at hx'
    cases hx'
    obtain ⟨m, hOld, hMP⟩ := hMkts (km, x') hIn
    cases Option.some.inj (hOld.symm.trans hx)
    exact hMP.2.2.2.2.2.2.1
  · rw [AbstractCoreTradeBridge.mapUpdateList_of_not_mem w.markets upds fun kv hm eq => hMem ⟨kv, hm, eq⟩] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21Helpers."

end Percolator.Verify.AbstractCore21Helpers
