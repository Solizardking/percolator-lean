/-
  Percolator.Verify.AbstractCore21MultiDex
  Concrete/abstract foreign-DEX vault isolation (`ConcreteForeignVaultFrame`,
  `foreignVaultIsolated_of_concrete`) and Layer-2 foreign-DEX `TierAStepPost` helpers.
-/
import Percolator.Verify.AbstractCore21Helpers
import Percolator.Verify.AbstractCompLpOps

namespace Percolator.Verify.AbstractCore21MultiDex

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreStep Percolator.Verify.AbstractCorePoolOps
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCompLpOps
open Percolator.Verify.AbstractCore21CapHelpers Percolator.Verify.AbstractCore21Helpers

/-! ## 1. Concrete Foreign-Vault Frame & Layer-2 Isolation Lift -/

/-- Concrete multi-DEX vault isolation: whenever a step leaves `dexKey`'s DEX record unchanged,
    `dexKey`'s SPL vault PDA account is untouched (`AcctUntouched`). -/
def ConcreteForeignVaultFrame (progId dexKey : Pubkey) (c c' : AccountDb) : Prop :=
  ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    (∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧ dexOf dA' = dexOf dA) →
    AcctUntouched c c' (dexOf dA).vaultPda

private theorem spl_eq_of_foreignFrame {progId dexKey : Pubkey} {c c' : AccountDb}
    {w w' : AbstractWorld} {d0 : Dex} {vBal0 : Nat}
    (hR : AbsRel progId c w) (hR' : AbsRel progId c' w')
    (hCF : ConcreteForeignVaultFrame progId dexKey c c')
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hD' : w'.dex dexKey = some d0) : w'.splBalances d0.vaultPda = some vBal0 := by
  obtain ⟨dA, hCA, hIsA, rfl⟩ := (hR.dexRel dexKey d0).mp hD0
  obtain ⟨dA', hCA', hIsA', hEq⟩ := (hR'.dexRel dexKey (dexOf dA)).mp hD'
  obtain ⟨hP, hN⟩ := hCF dA hCA hIsA ⟨dA', hCA', hIsA', hEq⟩
  exact (hR'.splRel (dexOf dA).vaultPda vBal0).mpr ((spl_unchanged_at hR hP hN vBal0).mp hV0)

/-- Lifts `ConcreteForeignVaultFrame` across `AbsRel` to pure Layer-2 `ForeignVaultIsolated`. -/
theorem foreignVaultIsolated_of_concrete {progId dexKey : Pubkey} {c c' : AccountDb}
    {w w' : AbstractWorld} (hR : AbsRel progId c w) (hR' : AbsRel progId c' w')
    (hCF : ConcreteForeignVaultFrame progId dexKey c c') :
    ForeignVaultIsolated dexKey w w' := fun d0 vBal0 hD0 hV0 => by
  have splStay {kD : Pubkey} {d' : Dex} (hNe : kD ≠ dexKey)
      (hDex' : w'.dex = mapUpdate w.dex kD d') : w'.splBalances d0.vaultPda = some vBal0 :=
    spl_eq_of_foreignFrame hR hR' hCF hD0 hV0 (by rw [hDex', mapUpdate_ne _ _ (Ne.symm hNe), hD0])
  have depNe {kD kS kV : Pubkey} {srcBal vB' : Nat} {amt : UInt64} {d' : Dex}
      (hNeD : kD ≠ dexKey) (hNe : kS ≠ kV) (hPos : 0 < amt.toNat)
      (hLe : amt.toNat ≤ srcBal) (hSrc : ∀ s, w.splBalances kS = some s → s = srcBal)
      (hDex' : w'.dex = mapUpdate w.dex kD d')
      (hSpl' : w'.splBalances = mapUpdate (mapUpdate w.splBalances kS (srcBal - amt.toNat)) kV vB') :
      kS ≠ d0.vaultPda := fun hEq => by
    subst hEq
    have hV' := splStay hNeD hDex'
    rw [hSpl', mapUpdate_ne _ _ hNe, mapUpdate_self] at hV'
    have := hSrc vBal0 hV0
    cases hV'
    omega
  have wdNe {kD kT kV : Pubkey} {vB dB' : Nat} {amt : UInt64} {d' : Dex}
      (hNeD : kD ≠ dexKey) (hNe : kT ≠ kV) (hPos : 0 < amt.toNat) (hV : w.splBalances kV = some vB)
      (hLe : amt.toNat ≤ vB) (hDex' : w'.dex = mapUpdate w.dex kD d')
      (hSpl' : w'.splBalances = mapUpdate (mapUpdate w.splBalances kV (vB - amt.toNat)) kT dB') :
      kV ≠ d0.vaultPda := fun hEq => by
    subst hEq
    have hV' := splStay hNeD hDex'
    rw [hSpl', mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self] at hV'
    have := Option.some.inj (hV.symm.trans hV0)
    cases hV'
    omega
  refine ⟨fun kD kP kS kV amt hNeD hOp => ?_, fun kD kP kT kV amt hNeD hOp => ?_,
    fun kD kM kS kV amt hNeD hOp => ?_, fun kD kM kS kV amt hNeD hOp => ?_,
    fun kD kM kT kV amt hNeD hOp => ?_, fun kD kM kT kV amt hNeD hOp => ?_,
    fun kD kM kT kV amt hNeD hOp => ?_, fun kD kM kV kVa isTk fee hNeD hPos hOp => ?_⟩
  · obtain ⟨_, _, _, srcBal, _, _, _, hSrc, _, _, hNe, hPos, hLe, _, _, _, rfl⟩ := hOp
    exact depNe hNeD hNe hPos hLe hSrc rfl rfl
  · obtain ⟨_, _, vB, dB, _, _, hV, _, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact wdNe hNeD hNe hPos hV hLe rfl rfl
  · obtain ⟨_, _, _, srcBal', _, _, _, _, _, hNe, _, hPos, _, _, hSrc, _, rfl⟩ := hOp
    exact fun hEq => by
      subst hEq
      have hSub := hSrc vBal0 hV0
      have hV' := splStay hNeD rfl
      dsimp only at hV'
      rw [mapUpdate_ne _ _ hNe, mapUpdate_self] at hV'
      cases hV'
      omega
  · obtain ⟨_, _, _, srcBal', _, _, _, _, _, hNe, _, hPos, _, _, hSrc, _, rfl⟩ := hOp
    exact fun hEq => by
      subst hEq
      have hSub := hSrc vBal0 hV0
      have hV' := splStay hNeD rfl
      dsimp only at hV'
      rw [mapUpdate_ne _ _ hNe, mapUpdate_self] at hV'
      cases hV'
      omega
  · obtain ⟨_, _, vB, dB', _, _, hV, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact wdNe hNeD hNe hPos hV hLe rfl rfl
  · obtain ⟨_, _, vB, dB', _, _, hV, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact wdNe hNeD hNe hPos hV hLe rfl rfl
  · obtain ⟨_, _, vB, dB', _, _, hV, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact wdNe hNeD hNe hPos hV hLe rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSpl, _, rfl⟩ := hOp
    rcases hSpl with ⟨rfl, _⟩ | ⟨_, kT, vB, _, hNe, hV, _, hLe, _, hSEq⟩
    · exact absurd hPos (by decide)
    · exact fun hEq => by
        subst hEq
        have hV' := splStay hNeD rfl
        dsimp only at hV'
        rw [hSEq, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self] at hV'
        have := Option.some.inj (hV.symm.trans hV0)
        cases hV'
        omega

/-! ## 2. Layer-2 Foreign-DEX `TierAStepPost` Helpers -/

theorem stepPost_foreign {dexKey qMint vPda kD : Pubkey} {w w' : AbstractWorld}
    {d0 : Dex} {vBal0 vBal' : Nat} {d' : Dex}
    (hI : TierAInv dexKey qMint vPda w) (hNeD : kD ≠ dexKey)
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hDex' : w'.dex = mapUpdate w.dex kD d')
    (hV' : w'.splBalances d0.vaultPda = some vBal') (hGe : vBal0 ≤ vBal')
    (hPCap' : PortfolioCapConserved dexKey d0 w')
    (hMG' : ∀ k m, w'.markets k = some m → m.dex = dexKey → MktGlobalInv m)
    (hMF' : ∀ k m m', w.markets k = some m → m.dex = dexKey → w'.markets k = some m' →
      mktFrozenFields m' = mktFrozenFields m) :
    TierAStepPost dexKey qMint vPda w w' := by
  obtain ⟨d0', vBal0', hD0', hCon0, hV0', hVLe0, hQ0, hVP0, _⟩ := hI.dexBacked
  obtain rfl := Option.some.inj (hD0.symm.trans hD0')
  obtain rfl := Option.some.inj (hV0.symm.trans hV0')
  have hD' : w'.dex dexKey = some d0 := by rw [hDex', mapUpdate_ne _ _ (Ne.symm hNeD), hD0]
  exact stepPost_nonOut hD0 hV0 hD' (by rw [hV']) hGe
    ⟨⟨d0, vBal', hD', hCon0, hV', Nat.le_trans hVLe0 hGe, hQ0, hVP0, hPCap'⟩, hMG'⟩
    ⟨fun x x' h1 h2 => by
      obtain rfl := Option.some.inj (h1.symm.trans hD0)
      obtain rfl := Option.some.inj (h2.symm.trans hD')
      exact ⟨rfl, rfl⟩, hMF'⟩

theorem stepPost_foreignDep {dexKey qMint vPda kD kS kV : Pubkey} {w w' : AbstractWorld}
    {d0 d' : Dex} {vBal0 vB sB' : Nat} {amt : UInt64}
    (hI : TierAInv dexKey qMint vPda w) (hNeD : kD ≠ dexKey)
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hV : w.splBalances kV = some vB) (hSNe : kS ≠ d0.vaultPda)
    (hDex' : w'.dex = mapUpdate w.dex kD d')
    (hSpl' : w'.splBalances = mapUpdate (mapUpdate w.splBalances kS sB') kV (vB + amt.toNat))
    (hPCap' : PortfolioCapConserved dexKey d0 w')
    (hMG' : ∀ k m, w'.markets k = some m → m.dex = dexKey → MktGlobalInv m)
    (hMF' : ∀ k m m', w.markets k = some m → m.dex = dexKey → w'.markets k = some m' →
      mktFrozenFields m' = mktFrozenFields m) :
    TierAStepPost dexKey qMint vPda w w' := by
  by_cases hVK : d0.vaultPda = kV
  · subst hVK
    obtain rfl := Option.some.inj (hV.symm.trans hV0)
    exact stepPost_foreign hI hNeD hD0 hV0 hDex' (by rw [hSpl', mapUpdate_self])
      (Nat.le_add_right _ _) hPCap' hMG' hMF'
  · exact stepPost_foreign hI hNeD hD0 hV0 hDex'
      (by rw [hSpl', mapUpdate_ne _ _ hVK, mapUpdate_ne _ _ (Ne.symm hSNe), hV0])
      (Nat.le_refl _) hPCap' hMG' hMF'

theorem stepPost_foreignWd {dexKey qMint vPda kD kT kV : Pubkey} {w w' : AbstractWorld}
    {d0 d' : Dex} {vBal0 dB' : Nat}
    (hI : TierAInv dexKey qMint vPda w) (hNeD : kD ≠ dexKey)
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hVNe : kV ≠ d0.vaultPda) (hDst : w.splBalances kT = some vBal0 → vBal0 ≤ dB')
    (hDex' : w'.dex = mapUpdate w.dex kD d')
    (hSpl' : w'.splBalances = mapUpdate (mapUpdate w.splBalances kV (vBal0' : Nat)) kT dB')
    (hPCap' : PortfolioCapConserved dexKey d0 w')
    (hMG' : ∀ k m, w'.markets k = some m → m.dex = dexKey → MktGlobalInv m)
    (hMF' : ∀ k m m', w.markets k = some m → m.dex = dexKey → w'.markets k = some m' →
      mktFrozenFields m' = mktFrozenFields m) :
    TierAStepPost dexKey qMint vPda w w' := by
  by_cases hTK : d0.vaultPda = kT
  · subst hTK
    exact stepPost_foreign hI hNeD hD0 hV0 hDex' (by rw [hSpl', mapUpdate_self])
      (hDst hV0) hPCap' hMG' hMF'
  · exact stepPost_foreign hI hNeD hD0 hV0 hDex'
      (by rw [hSpl', mapUpdate_ne _ _ hTK, mapUpdate_ne _ _ (Ne.symm hVNe), hV0])
      (Nat.le_refl _) hPCap' hMG' hMF'

theorem stepPost_foreignMkt {dexKey qMint vPda kD kM : Pubkey} {w w' : AbstractWorld}
    {d0 d' : Dex} {m m' : Market} {vBal0 : Nat}
    (hI : TierAInv dexKey qMint vPda w) (hNeD : kD ≠ dexKey)
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hM : w.markets kM = some m) (hMD : m.dex = kD) (hMD' : m'.dex = kD)
    (hDex' : w'.dex = mapUpdate w.dex kD d') (hMkt' : w'.markets = mapUpdate w.markets kM m')
    (hSpl' : w'.splBalances = w.splBalances) (hPCap' : PortfolioCapConserved dexKey d0 w') :
    TierAStepPost dexKey qMint vPda w w' :=
  stepPost_foreign hI hNeD hD0 hV0 hDex' (hSpl' ▸ hV0) (Nat.le_refl _) hPCap'
    (by rw [hMkt']
        exact mktGlobal_upd hI.mktGlobal fun h => absurd (hMD'.symm.trans h) hNeD)
    (by rw [hMkt']
        exact mktFrz_upd hM fun h => absurd (hMD.symm.trans h) hNeD)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCore21MultiDex."

end Percolator.Verify.AbstractCore21MultiDex
