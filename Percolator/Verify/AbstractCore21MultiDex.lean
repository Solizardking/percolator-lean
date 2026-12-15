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

/-- Either exact account preservation (`AcctUntouched`) or SPL Token v1 balance inflow preserving
    `isInitSplTokenV1`, `splMint`, `splOwner`, and `splDelegateOpt` with `vBal ≤ vBal'`. -/
def AcctUntouchedOrSplCredited (c c' : AccountDb) (k : Pubkey) : Prop :=
  AcctUntouched c c' k ∨
  (∀ vA, c.accts k = some vA → vA.isInitSplTokenV1 →
    ∃ vA', c'.accts k = some vA' ∧ vA'.isInitSplTokenV1 ∧
      vA'.splMint = vA.splMint ∧ vA'.splOwner = vA.splOwner ∧
      vA'.splDelegateOpt = vA.splDelegateOpt ∧ vA.splAmount.toNat ≤ vA'.splAmount.toNat)

/-- Every live DEX record at `dexKey` has an initialized SPL Token v1 vault PDA whose SPL owner is
    that DEX's own vault PDA and whose delegate option is `0` (so user signers cannot debit it). -/
def DexVaultPdaOwned (progId : Pubkey) (c : AccountDb) (dexKey : Pubkey) : Prop :=
  ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    ∃ vA, c.accts (dexOf dA).vaultPda = some vA ∧ vA.isInitSplTokenV1 ∧
      vA.splOwner = (dexOf dA).vaultPda ∧ vA.splDelegateOpt = 0

theorem DexVaultPdaOwned.toSingleDexHasVaultSpl {progId dexKey : Pubkey} {c : AccountDb}
    (h : DexVaultPdaOwned progId c dexKey) : SingleDexHasVaultSpl progId c dexKey :=
  fun dA hCA hIsA => let ⟨vA, hV, hSpl, _⟩ := h dA hCA hIsA
    ⟨vA, hV, hSpl⟩

/-- Concrete multi-DEX vault isolation: whenever a step leaves `dexKey`'s DEX record unchanged,
    `dexKey`'s SPL vault PDA account is untouched or only receives an SPL balance inflow. -/
def ConcreteForeignVaultFrame (progId dexKey : Pubkey) (c c' : AccountDb) : Prop :=
  ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
    (∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧ dexOf dA' = dexOf dA) →
    AcctUntouchedOrSplCredited c c' (dexOf dA).vaultPda

/-- Exact account equality in `AccountDb` immediately gives `AcctUntouched`. -/
theorem acctUntouched_of_eq {c c' : AccountDb} {k : Pubkey} (hEq : c'.accts k = c.accts k) :
    AcctUntouched c c' k :=
  ⟨fun a ha => ⟨a, hEq.trans ha, rfl, rfl⟩,
   fun hN a' ha' => absurd (hEq.trans hN) (by simp [ha'])⟩

/-- Discharges `ConcreteForeignVaultFrame` from any frame predicate `dirty` avoiding `dexKey`'s vault PDA. -/
theorem concreteForeignVaultFrame_of_frame {progId dexKey : Pubkey} {c c' : AccountDb}
    {dirty : Pubkey → Prop} (hFrame : ∀ k, ¬ dirty k → AcctUntouched c c' k)
    (hClean : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
      (∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧ dexOf dA' = dexOf dA) →
      ¬ dirty (dexOf dA).vaultPda) :
    ConcreteForeignVaultFrame progId dexKey c c' := fun dA hCA hIsA hPres =>
  Or.inl (hFrame (dexOf dA).vaultPda (hClean dA hCA hIsA hPres))

/-- Discharges `ConcreteForeignVaultFrame` via `commitTx_not_writable_eq` when `dexKey`'s vault PDA
    is read-only in `metas`. -/
theorem concreteForeignVaultFrame_of_not_writable {progId dexKey : Pubkey}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {post : SvmState}
    (hRO : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
      (∃ dA', (commitTx c metas signers post).accts dexKey = some dA' ∧
        IsDexAcct progId dA' ∧ dexOf dA' = dexOf dA) →
      metaIsWritable metas (dexOf dA).vaultPda = false) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) := fun dA hCA hIsA hPres =>
  Or.inl (acctUntouched_of_eq (commitTx_not_writable_eq c metas signers post (hRO dA hCA hIsA hPres)))

/-- Discharges `ConcreteForeignVaultFrame` from `AgaveAuto.AccountFrame`. -/
theorem concreteForeignVaultFrame_of_accountFrame {progId dexKey : Pubkey} {c c' : AccountDb}
    {dirty : Pubkey → Prop} (hAg : AgaveAuto.AccountFrame c c' dirty)
    (hClean : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
      (∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧ dexOf dA' = dexOf dA) →
      ¬ dirty (dexOf dA).vaultPda) :
    ConcreteForeignVaultFrame progId dexKey c c' :=
  concreteForeignVaultFrame_of_frame (fun k hk =>
    ⟨fun a ha =>
      let ⟨a', ha', hO, hD, _⟩ := hAg.present k a hk ha
      ⟨a', ha', hO, hD⟩,
     fun hN a' ha' => (hAg.absent k hk hN a' ha').2⟩) hClean

/-- Discharges `ConcreteForeignVaultFrame` from `MultiAccountFrameAuto.WritesOnlyRanges` and `SlotsAvoid`. -/
theorem concreteForeignVaultFrame_of_writesOnlyRanges {progId dexKey : Pubkey}
    {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {post : SvmState} {ranges : List (Ptr × Nat)} {dirty : Pubkey → Prop}
    (hB : AgaveTxBounds c metas signers ix)
    (hW : MultiAccountFrameAuto.WritesOnlyRanges (serializeTx c metas signers ix progId) post ranges)
    (hAvoid : AgaveAuto.SlotsAvoid c metas signers dirty (MultiAccountFrameAuto.InAnyRange ranges))
    (hClean : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
      (∃ dA', (commitTx c metas signers post).accts dexKey = some dA' ∧
        IsDexAcct progId dA' ∧ dexOf dA' = dexOf dA) →
      ¬ dirty (dexOf dA).vaultPda) :
    ConcreteForeignVaultFrame progId dexKey c (commitTx c metas signers post) :=
  concreteForeignVaultFrame_of_accountFrame
    (AgaveAuto.accountFrame_of_avoid hB rfl hW.toMemStackOr hAvoid) hClean

/-- Discharges `ConcreteForeignVaultFrame` when `dexKey`'s vault is initialized SPL Token v1 and every
    `dirty` key is either in `splKeys` (all distinct from `(dexOf dA).vaultPda`) or non-SPL. -/
theorem concreteForeignVaultFrame_of_distinct_vaults {progId dexKey : Pubkey} {c c' : AccountDb}
    {dirty : Pubkey → Prop} {splKeys : List Pubkey}
    (hVSpl : SingleDexHasVaultSpl progId c dexKey)
    (hFrame : ∀ k, ¬ dirty k → AcctUntouched c c' k)
    (hSplit : ∀ k, dirty k → k ∈ splKeys ∨ ∀ v, c.accts k = some v → ¬ v.isInitSplTokenV1)
    (hDisj : ∀ dA, c.accts dexKey = some dA → IsDexAcct progId dA →
      (∃ dA', c'.accts dexKey = some dA' ∧ IsDexAcct progId dA' ∧ dexOf dA' = dexOf dA) →
      ∀ k ∈ splKeys, k ≠ (dexOf dA).vaultPda) :
    ConcreteForeignVaultFrame progId dexKey c c' :=
  concreteForeignVaultFrame_of_frame hFrame fun dA hCA hIsA hPres hDirty =>
    let ⟨vA, hvLk, hvSpl⟩ := hVSpl dA hCA hIsA
    (hSplit (dexOf dA).vaultPda hDirty).elim
      (fun hMem => hDisj dA hCA hIsA hPres _ hMem rfl)
      (fun hNoSpl => hNoSpl vA hvLk hvSpl)

/-- Specialization of `concreteForeignVaultFrame_of_distinct_vaults` for non-SPL steps (`splKeys = []`). -/
theorem concreteForeignVaultFrame_of_splSize_frame {progId dexKey : Pubkey} {c c' : AccountDb}
    {dirty : Pubkey → Prop} (hVSpl : SingleDexHasVaultSpl progId c dexKey)
    (hFrame : ∀ k, ¬ dirty k → AcctUntouched c c' k)
    (hNoSpl : ∀ k, dirty k → ∀ v, c.accts k = some v → ¬ v.isInitSplTokenV1) :
    ConcreteForeignVaultFrame progId dexKey c c' :=
  concreteForeignVaultFrame_of_distinct_vaults (splKeys := []) hVSpl hFrame
    (fun k hk => Or.inr (hNoSpl k hk)) (fun _ _ _ _ _ h => nomatch h)

/-- Extracts `SingleDexHasVaultSpl progId c dexKey` from `AbsRel` and `TierAInv`. -/
theorem singleDexHasVaultSpl_of_tierA {progId dexKey qMint vPda : Pubkey} {c : AccountDb}
    {w : AbstractWorld} (hR : AbsRel progId c w) (hI : TierAInv dexKey qMint vPda w) :
    SingleDexHasVaultSpl progId c dexKey := fun dA hCA hIsA => by
  obtain ⟨d0, vBal0, hD0, _, hV0, _⟩ := hI.dexBacked
  obtain ⟨a0, hCA0, _, rfl⟩ := (hR.dexRel dexKey d0).mp hD0
  obtain rfl := Option.some.inj (hCA.symm.trans hCA0)
  obtain ⟨vA, hvLk, hvSpl, _⟩ := (hR.splRel (dexOf dA).vaultPda vBal0).mp hV0
  exact ⟨vA, hvLk, hvSpl⟩

/-- Across `AbsRel` and generalized `ConcreteForeignVaultFrame`, `dexKey`'s SPL vault balance
    never decreases (`vBal0 ≤ vBal'`). -/
theorem spl_le_of_foreignFrame {progId dexKey : Pubkey} {c c' : AccountDb}
    {w w' : AbstractWorld} {d0 : Dex} {vBal0 : Nat}
    (hR : AbsRel progId c w) (hR' : AbsRel progId c' w')
    (hCF : ConcreteForeignVaultFrame progId dexKey c c')
    (hD0 : w.dex dexKey = some d0) (hV0 : w.splBalances d0.vaultPda = some vBal0)
    (hD' : w'.dex dexKey = some d0) :
    ∃ vBal', w'.splBalances d0.vaultPda = some vBal' ∧ vBal0 ≤ vBal' := by
  obtain ⟨dA, hCA, hIsA, rfl⟩ := (hR.dexRel dexKey d0).mp hD0
  obtain ⟨dA', hCA', hIsA', hEq⟩ := (hR'.dexRel dexKey (dexOf dA)).mp hD'
  rcases hCF dA hCA hIsA ⟨dA', hCA', hIsA', hEq⟩ with ⟨hP, hN⟩ | hCred
  · exact ⟨vBal0, (hR'.splRel (dexOf dA).vaultPda vBal0).mpr ((spl_unchanged_at hR hP hN vBal0).mp hV0),
      Nat.le_refl _⟩
  · obtain ⟨vA, hvLk, hvSpl, hvAmt⟩ := (hR.splRel (dexOf dA).vaultPda vBal0).mp hV0
    obtain ⟨vA', hvLk', hvSpl', _, _, _, hLe⟩ := hCred vA hvLk hvSpl
    exact ⟨vA'.splAmount.toNat, (hR'.splRel (dexOf dA).vaultPda vA'.splAmount.toNat).mpr
      ⟨vA', hvLk', hvSpl', rfl⟩, hvAmt ▸ hLe⟩

/-- Lifts `ConcreteForeignVaultFrame` across `AbsRel` to pure Layer-2 `ForeignVaultIsolated`. -/
theorem foreignVaultIsolated_of_concrete {progId dexKey : Pubkey} {c c' : AccountDb}
    {w w' : AbstractWorld} (hR : AbsRel progId c w) (hR' : AbsRel progId c' w')
    (hCF : ConcreteForeignVaultFrame progId dexKey c c') :
    ForeignVaultIsolated dexKey w w' := fun d0 vBal0 hD0 hV0 => by
  have splStay {kD : Pubkey} {d' : Dex} (hNe : kD ≠ dexKey)
      (hDex' : w'.dex = mapUpdate w.dex kD d') :
      ∃ vBal', w'.splBalances d0.vaultPda = some vBal' ∧ vBal0 ≤ vBal' :=
    spl_le_of_foreignFrame hR hR' hCF hD0 hV0 (by rw [hDex', mapUpdate_ne _ _ (Ne.symm hNe), hD0])
  have neVault {kD kSrc kOther : Pubkey} {newSrc : Nat} {d' : Dex} {oBal : Nat}
      (hNeD : kD ≠ dexKey) (hNe : kSrc ≠ kOther) (hLt : kSrc = d0.vaultPda → newSrc < vBal0)
      (hDex' : w'.dex = mapUpdate w.dex kD d')
      (hSpl' : w'.splBalances = mapUpdate (mapUpdate w.splBalances kSrc newSrc) kOther oBal) :
      kSrc ≠ d0.vaultPda := fun hEq => by
    have hSub := hLt hEq
    subst hEq
    obtain ⟨vBal', hV', hGe⟩ := splStay hNeD hDex'
    rw [hSpl', mapUpdate_ne _ _ hNe, mapUpdate_self] at hV'
    cases hV'
    omega
  refine ⟨fun kD kP kS kV amt hNeD hOp => ?_, fun kD kP kT kV amt hNeD hOp => ?_,
    fun kD kM kS kV amt hNeD hOp => ?_, fun kD kM kS kV amt hNeD hOp => ?_,
    fun kD kM kT kV amt hNeD hOp => ?_, fun kD kM kT kV amt hNeD hOp => ?_,
    fun kD kM kT kV amt hNeD hOp => ?_, fun kD kM kV kVa isTk fee hNeD hPos hOp => ?_⟩
  · obtain ⟨_, _, _, srcBal, _, _, _, hSrc, _, _, hNe, hPos, hLe, _, _, _, rfl⟩ := hOp
    exact neVault hNeD hNe (fun hEq => by
      have := hSrc vBal0 (hEq ▸ hV0)
      omega) rfl rfl
  · obtain ⟨_, _, vB, dB, _, _, hV, _, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact neVault hNeD (Ne.symm hNe) (fun hEq => by
      have := Option.some.inj (hV.symm.trans (hEq ▸ hV0))
      omega) rfl rfl
  · obtain ⟨_, _, _, srcBal', _, _, _, _, _, hNe, _, hPos, _, _, hSrc, _, rfl⟩ := hOp
    exact neVault hNeD hNe (fun hEq => by
      have := hSrc vBal0 (hEq ▸ hV0)
      omega) rfl rfl
  · obtain ⟨_, _, _, srcBal', _, _, _, _, _, hNe, _, hPos, _, _, hSrc, _, rfl⟩ := hOp
    exact neVault hNeD hNe (fun hEq => by
      have := hSrc vBal0 (hEq ▸ hV0)
      omega) rfl rfl
  · obtain ⟨_, _, vB, dB', _, _, hV, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact neVault hNeD (Ne.symm hNe) (fun hEq => by
      have := Option.some.inj (hV.symm.trans (hEq ▸ hV0))
      omega) rfl rfl
  · obtain ⟨_, _, vB, dB', _, _, hV, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact neVault hNeD (Ne.symm hNe) (fun hEq => by
      have := Option.some.inj (hV.symm.trans (hEq ▸ hV0))
      omega) rfl rfl
  · obtain ⟨_, _, vB, dB', _, _, hV, _, _, hNe, hPos, _, _, hLe, _, _, rfl⟩ := hOp
    exact neVault hNeD (Ne.symm hNe) (fun hEq => by
      have := Option.some.inj (hV.symm.trans (hEq ▸ hV0))
      omega) rfl rfl
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSpl, _, rfl⟩ := hOp
    rcases hSpl with ⟨rfl, _⟩ | ⟨_, kT, vB, _, hNe, hV, _, hLe, _, hSEq⟩
    · exact absurd hPos (by decide)
    · exact neVault hNeD (Ne.symm hNe) (fun hEq => by
        have := Option.some.inj (hV.symm.trans (hEq ▸ hV0))
        omega) rfl hSEq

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
