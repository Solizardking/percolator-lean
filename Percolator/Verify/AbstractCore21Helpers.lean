/-
  Percolator.Verify.AbstractCore21Helpers
  Pure Layer-2 Tier-A invariant definitions (`TierAInv`, `IsOutflowStep`, `StepRulesFrozen`,
  `TierAStepPost`) and reusable preservation helpers for `AbstractCore21TierA`.
-/
import Percolator.Verify.AbstractCore14Demo
import Percolator.Verify.AbstractCoreMaintOps
import Percolator.Verify.AbstractCoreTradeOps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCore21Helpers

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCoreTradeOps

/-! ## 1. Pure Layer-2 Tier-A Invariant, Frozen Rules & Outflow Predicate -/

/-- Pure Layer-2 Tier-A invariant: unique DEX, 5-bucket conservation, SPL vault backing,
    `MktGlobalInv` on every live market, and frozen DEX authorities (`quoteMint`, `vaultPda`). -/
structure TierAInv (dexKey : Pubkey) (qMint vPda : Pubkey) (w : AbstractWorld) : Prop where
  singleDex : ∀ k d, w.dex k = some d → k = dexKey
  dexBacked : ∃ d vBal,
    w.dex dexKey = some d ∧ DexBucketsConserved d ∧
    w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal ∧
    d.quoteMint = qMint ∧ d.vaultPda = vPda
  mktGlobal : ∀ k m, w.markets k = some m → MktGlobalInv m

/-- The exact 5 Core opcodes permitted to debit the SPL vault (`Op 7, 9, 12, 21, 25`). -/
def IsOutflowStep (w w' : AbstractWorld) : Prop :=
  (∃ kD kP kT kV amt, WithdrawStep kD kP kT kV amt w w') ∨
  (∃ kD kM kT kV amt, AbstractPoolOpStep (.withdrawInsurance kD kM kT kV amt) w w') ∨
  (∃ kD kM kT kV amt, AbstractPoolOpStep (.withdrawBuffer kD kM kT kV amt) w w') ∨
  (∃ kD kM kT kV amt, AbstractAdminOpStep (.claimReward kD kM kT kV amt) w w') ∨
  (∃ kD kM kV kVa isTk fee, LiquidateStep kD kM kV kVa isTk fee w w')

/-- Single-step frozen-rules predicate across surviving markets & DEX authorities. -/
def StepRulesFrozen (w w' : AbstractWorld) : Prop :=
  (∀ k d d', w.dex k = some d → w'.dex k = some d' →
    d'.quoteMint = d.quoteMint ∧ d'.vaultPda = d.vaultPda) ∧
  (∀ k m m', w.markets k = some m → w'.markets k = some m' →
    mktFrozenFields m' = mktFrozenFields m)

/-- Combined postcondition of one 21-opcode Tier-A step (Promises 1, 2, and 3). -/
def TierAStepPost (dexKey qMint vPda : Pubkey) (w w' : AbstractWorld) : Prop :=
  TierAInv dexKey qMint vPda w' ∧ StepRulesFrozen w w' ∧
  (¬ IsOutflowStep w w' → ∀ d d' vBal vBal', w.dex dexKey = some d → w'.dex dexKey = some d' →
    w.splBalances d.vaultPda = some vBal → w'.splBalances d'.vaultPda = some vBal' → vBal ≤ vBal')

/-! ## 2. Pure Layer-2 Map-Update & Step Helpers -/

theorem mktGlobal_upd {w : AbstractWorld} {kM : Pubkey} {m' : Market}
    (hG : ∀ k m, w.markets k = some m → MktGlobalInv m) (hInv' : MktGlobalInv m') :
    ∀ k m, mapUpdate w.markets kM m' k = some m → MktGlobalInv m := fun k m hm => by
  by_cases hEq : k = kM
  · subst hEq
    rw [mapUpdate_self] at hm
    cases hm
    exact hInv'
  · rw [mapUpdate_ne _ _ hEq] at hm
    exact hG k m hm

theorem mktFrz_upd {w : AbstractWorld} {kM : Pubkey} {m m' : Market}
    (hOld : w.markets kM = some m) (hFrz : mktFrozenFields m' = mktFrozenFields m) :
    ∀ k x x', w.markets k = some x → mapUpdate w.markets kM m' k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx hx' => by
  by_cases hEq : k = kM
  · subst hEq
    rw [mapUpdate_self] at hx'
    cases hx'
    cases Option.some.inj (hOld.symm.trans hx)
    exact hFrz
  · rw [mapUpdate_ne _ _ hEq] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    rfl

theorem dexFrz_upd {w : AbstractWorld} {kD : Pubkey} {d d' : Dex}
    (hOld : w.dex kD = some d) (hQ : d'.quoteMint = d.quoteMint) (hV : d'.vaultPda = d.vaultPda) :
    ∀ k x x', w.dex k = some x → mapUpdate w.dex kD d' k = some x' →
      x'.quoteMint = x.quoteMint ∧ x'.vaultPda = x.vaultPda := fun k x x' hx hx' => by
  by_cases hEq : k = kD
  · subst hEq
    rw [mapUpdate_self] at hx'
    cases hx'
    cases Option.some.inj (hOld.symm.trans hx)
    exact ⟨hQ, hV⟩
  · rw [mapUpdate_ne _ _ hEq] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    exact ⟨rfl, rfl⟩

theorem mktFrz_refl (w : AbstractWorld) :
    ∀ k x x', w.markets k = some x → w.markets k = some x' → mktFrozenFields x' = mktFrozenFields x :=
  fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2)
    rfl

theorem dexFrz_refl (w : AbstractWorld) :
    ∀ k x x', w.dex k = some x → w.dex k = some x' →
      x'.quoteMint = x.quoteMint ∧ x'.vaultPda = x.vaultPda :=
  fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2)
    exact ⟨rfl, rfl⟩

theorem stepPost_nonOut {dexKey qMint vPda : Pubkey} {w w' : AbstractWorld}
    {d0 d' : Dex} {vBal0 vBal' : Nat}
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hD' : w'.dex dexKey = some d') (hV' : w'.splBalances d'.vaultPda = some vBal')
    (hGe : vBal0 ≤ vBal') (hI' : TierAInv dexKey qMint vPda w') (hF : StepRulesFrozen w w') :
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
    (hMI' : MktGlobalInv m') (hFrz : mktFrozenFields m' = mktFrozenFields m)
    (hDex' : w'.dex = mapUpdate w.dex dexKey d')
    (hMkt' : w'.markets = mapUpdate w.markets kM m')
    (hSpl' : w'.splBalances = w.splBalances) :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, _, hV0, hVLe0, hQ0, hVP0⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  have hD1 : w'.dex dexKey = some d' := by rw [hDex', mapUpdate_self]
  have hV1 : w'.splBalances d'.vaultPda = some vBal0 := by rw [hSpl', hVP, hV0]
  exact stepPost_nonOut hD0 hV0 hD1 hV1 (Nat.le_refl _)
    ⟨by rw [hDex']
        exact singleDex_upd hI.singleDex,
      ⟨d', vBal0, hD1, hCon', hV1, hVB ▸ hVLe0, hQ.trans hQ0, hVP.trans hVP0⟩,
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
    (hMG' : ∀ k m, w'.markets k = some m → MktGlobalInv m)
    (hMF' : ∀ k m m', w.markets k = some m → w'.markets k = some m' →
      mktFrozenFields m' = mktFrozenFields m) :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
  have h1 := u64_add_nat (by omega : d.vaultBalance.toNat + amt.toNat < 2 ^ 64)
  have hV' : w'.splBalances d'.vaultPda = some (vB + amt.toNat) := by
    rw [hSpl', hVP, hDV, mapUpdate_self]
  exact stepPost_nonOut hD0 hV0 (by rw [hDex', mapUpdate_self]) hV' (Nat.le_add_right _ _)
    ⟨by rw [hDex']
        exact singleDex_upd hI.singleDex,
      ⟨d', vB + amt.toNat, by rw [hDex', mapUpdate_self], hCon' hCon0, hV',
        by rw [hVB]
           omega, hQ.trans hQ0, hVP.trans hVP0⟩, hMG'⟩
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
    (hMG' : ∀ k m, w'.markets k = some m → MktGlobalInv m)
    (hMF' : ∀ k m m', w.markets k = some m → w'.markets k = some m' →
      mktFrozenFields m' = mktFrozenFields m)
    (hOut : IsOutflowStep w w') :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hQ0, hVP0⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
  have h1 := u64_sub_nat hVLe
  have hV' : w'.splBalances d'.vaultPda = some (vB - amt.toNat) := by
    rw [hSpl', hVP, hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self]
  exact ⟨⟨by rw [hDex']
             exact singleDex_upd hI.singleDex,
      ⟨d', vB - amt.toNat, by rw [hDex', mapUpdate_self], hCon' hCon0, hV',
        by rw [hVB]
           omega, hQ.trans hQ0, hVP.trans hVP0⟩, hMG'⟩,
    ⟨by rw [hDex']
        exact dexFrz_upd hD hQ hVP, hMF'⟩, fun hNot => absurd hOut hNot⟩

theorem stepPost_pflOnly {dexKey qMint vPda : Pubkey} {w : AbstractWorld}
    {pfls' : Pubkey → Option PortfolioState} (hI : TierAInv dexKey qMint vPda w) :
    TierAStepPost dexKey qMint vPda w { w with portfolios := pfls' } := by
  obtain ⟨d0, vBal0, hD0, _, hV0, _, _, _⟩ := hI.dexBacked
  exact stepPost_nonOut hD0 hV0 hD0 hV0 (Nat.le_refl _)
    ⟨hI.singleDex, hI.dexBacked, hI.mktGlobal⟩ ⟨dexFrz_refl w, mktFrz_refl w⟩

theorem mktFrz_insert {w : AbstractWorld} {kM : Pubkey} {mNew : Market} (hNoM : w.markets kM = none) :
    ∀ k x x', w.markets k = some x → mapUpdate w.markets kM mNew k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx hx' => by
  by_cases hEq : k = kM
  · exact nomatch (hEq ▸ hNoM).symm.trans hx
  · rw [mapUpdate_ne _ _ hEq] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    rfl

theorem mktGlobal_remove {w : AbstractWorld} {kM : Pubkey}
    (hG : ∀ k m, w.markets k = some m → MktGlobalInv m) :
    ∀ k m, AbstractCoreMaintBridge.mapRemove w.markets kM k = some m → MktGlobalInv m := fun k m hm => by
  by_cases hEq : k = kM
  · subst hEq
    rw [AbstractCoreMaintBridge.mapRemove_self] at hm
    cases hm
  · rw [AbstractCoreMaintBridge.mapRemove_ne _ hEq] at hm
    exact hG k m hm

theorem mktFrz_remove {w : AbstractWorld} {kM : Pubkey} :
    ∀ k x x', w.markets k = some x → AbstractCoreMaintBridge.mapRemove w.markets kM k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx hx' => by
  by_cases hEq : k = kM
  · subst hEq
    rw [AbstractCoreMaintBridge.mapRemove_self] at hx'
    cases hx'
  · rw [AbstractCoreMaintBridge.mapRemove_ne _ hEq] at hx'
    cases Option.some.inj (hx.symm.trans hx')
    rfl

theorem mktGlobal_updList {w : AbstractWorld} {upds : List (Pubkey × Market)}
    (hG : ∀ k m, w.markets k = some m → MktGlobalInv m) (hNd : (upds.map Prod.fst).Nodup)
    (hMkts : ∀ kv ∈ upds, ∃ m, w.markets kv.1 = some m ∧ TypedTradeWire3.MktPres m kv.2) :
    ∀ k mk, AbstractCoreTradeBridge.mapUpdateList w.markets upds k = some mk → MktGlobalInv mk := fun k mk hmk => by
  by_cases hMem : ∃ kv ∈ upds, kv.1 = k
  · obtain ⟨⟨km, mv⟩, hIn, rfl⟩ := hMem
    rw [AbstractCoreTradeBridge.mapUpdateList_mem w.markets hNd hIn] at hmk
    cases hmk
    obtain ⟨m, hOld, hMP⟩ := hMkts (km, mk) hIn
    exact hMP.2.2.2.2.2.2.2 (hG km m hOld)
  · rw [AbstractCoreTradeBridge.mapUpdateList_of_not_mem w.markets upds fun kv hm eq => hMem ⟨kv, hm, eq⟩] at hmk
    exact hG k mk hmk

theorem mktFrz_updList {w : AbstractWorld} {upds : List (Pubkey × Market)}
    (hNd : (upds.map Prod.fst).Nodup)
    (hMkts : ∀ kv ∈ upds, ∃ m, w.markets kv.1 = some m ∧ TypedTradeWire3.MktPres m kv.2) :
    ∀ k x x', w.markets k = some x → AbstractCoreTradeBridge.mapUpdateList w.markets upds k = some x' →
      mktFrozenFields x' = mktFrozenFields x := fun k x x' hx hx' => by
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
