import Percolator.Verify.TypedResolveDebtLegOps
import Percolator.Verify.AbstractOiLeRawKernels
import LeanSVM.Verify.Hygiene
/-! Vault Ops + `InitDex` Preserve `DebtChainInv` with Zero Debt (Issue #158). -/
namespace Percolator.Verify.TypedResolveDebtVault
open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open TypedChainComposition TypedPnlSolvent TypedResolveFrontedDebt TypedResolveDebtBase
open TypedResolveDebtLegOps AbstractMarketSumsTransport TypedSimpleSpecs TypedVaultSpecs
open AgaveAuto TxCommitFrame TypedSimpleWire TypedPoolBucketTransport Classical
variable {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {sPost : SvmState} {hCpi : VerifyCpiHandler} {pKeys : List Pubkey} {U : Pubkey → Nat}
/-- Lift `LegWellFormed` when every live or retired market in `c` remains live or retired in `c'`. -/
theorem legWellFormed_of_mkt_mono {pid : Pubkey} {c c' : AccountDb} {l : Leg}
    (hMono : ∀ k m, c.accts k = some m → (IsMktAcct pid m ∨ IsRetiredAcct pid m) →
      ∃ m', c'.accts k = some m' ∧ (IsMktAcct pid m' ∨ IsRetiredAcct pid m'))
    (wf : LegWellFormed pid c l) : LegWellFormed pid c' l := by
  refine ⟨wf.1, wf.2.1, fun hact => ?_⟩
  obtain ⟨m, hm, hL⟩ := wf.2.2 hact
  exact hMono l.market m hm hL
/-- Helper for `DebtChainInv` preservation when only a clean `CreditFrame` changes accounts. -/
theorem debtChainInv_of_vault_common {α : Type} {codec : TypedStructCodec α}
    {b : TxSlotBundle c metas signers ix w.progId 7} {src dst mint amount du su sz magic}
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (inv : DebtChainInv w.progId c pKeys U)
    (pre : PreGen codec b sz magic) (out : PostGen codec b src dst mint amount du su hCpi sPost)
    (hSlot1Pfl : ∀ a', (commitTx c metas signers sPost).accts (b.key 1) = some a' →
      (IsPflAcct w.progId a' → b.key 1 ∈ pKeys ∧
        (∀ j < 8, legOf a' j = legOf (b.acct 1) j) ∧ IsPflAcct w.progId (b.acct 1)) ∧
      (IsPflAcct w.progId (b.acct 1) → IsPflAcct w.progId a'))
    (hSlot1Mkt : ∀ a', (commitTx c metas signers sPost).accts (b.key 1) = some a' →
      (IsMktAcct w.progId a' → IsMktAcct w.progId (b.acct 1) ∧
        ∀ ls u, MktDebtOk (mktOf (b.acct 1)) ls u → MktDebtOk (mktOf a') ls u) ∧
      ((IsMktAcct w.progId (b.acct 1) ∨ IsRetiredAcct w.progId (b.acct 1)) →
        IsMktAcct w.progId a' ∨ IsRetiredAcct w.progId a')) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys U := by
  let post := commitTx c metas signers sPost
  have hSlot1Pres : ∃ a', post.accts (b.key 1) = some a' := by
    obtain ⟨a', ha', _⟩ := out.stateCommit
    exact ⟨a', ha'⟩
  have hNonSlot1 : ∀ k, k ≠ b.key 1 →
      (∀ a', post.accts k = some a' → ¬ IsPflAcct w.progId a' ∧ ¬ IsMktAcct w.progId a') ∧
      (∀ a, c.accts k = some a → ¬ IsPflAcct w.progId a ∧ ¬ IsMktAcct w.progId a ∧
        (IsRetiredAcct w.progId a → ∃ m', post.accts k = some m' ∧
          (IsMktAcct w.progId m' ∨ IsRetiredAcct w.progId m'))) ∨
      ((∀ a, c.accts k = some a → ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
       (c.accts k = none → ∀ a', post.accts k = some a' → a'.data.size = 0)) := by
    intro k hk1
    by_cases hk0 : k = b.key 0
    · subst k
      refine Or.inl ⟨fun a' ha' => ?_, fun a ha => ?_⟩
      · obtain ⟨a0, ha0, _, hs0, _⟩ := out.dexCommit
        cases Option.some.inj (ha0.symm.trans ha')
        have hSz : a'.data.size = Dex.size.toNat := hs0.trans pre.dexSize
        exact ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1),
          fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (hSz.symm.trans h.2.1)⟩
      · have hEq : a = b.acct 0 := Option.some.inj (ha.symm.trans pre.dexPresent)
        subst hEq
        have hSz : (b.acct 0).data.size = Dex.size.toNat := pre.dexSize
        have hMag : byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX := pre.dexMagic
        exact ⟨fun h => (by decide : Dex.size.toNat ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1),
          fun h => (by decide : Dex.size.toNat ≠ Market.size.toNat) (hSz.symm.trans h.2.1),
          fun h => ((by decide : MAGIC_DEX ≠ MAGIC_CLOSED) (hMag.symm.trans h.2.2)).elim⟩
    have tokCase (i : Fin 7) (hi : i = src ∨ i = dst) (hki : k = b.key i) :
        (∀ a', post.accts k = some a' → ¬ IsPflAcct w.progId a' ∧ ¬ IsMktAcct w.progId a') ∧
        (∀ a, c.accts k = some a → ¬ IsPflAcct w.progId a ∧ ¬ IsMktAcct w.progId a ∧
          (IsRetiredAcct w.progId a → ∃ m', post.accts k = some m' ∧
            (IsMktAcct w.progId m' ∨ IsRetiredAcct w.progId m'))) ∨
        ((∀ a, c.accts k = some a → ∃ a', post.accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data) ∧
         (c.accts k = none → ∀ a', post.accts k = some a' → a'.data.size = 0)) := by
      subst hki
      rcases out.tokProg with hTok1 | hTok22
      · let spl := out.spl hTok1
        refine Or.inl ⟨fun a' ha' => ?_, fun a ha => ?_⟩
        · have hSz : a'.data.size = 165 := by
            rcases hi with rfl | rfl
            · obtain ⟨a1, ha1, _, hs1, _⟩ := spl.srcCommit
              cases Option.some.inj (ha1.symm.trans ha')
              exact hs1
            · obtain ⟨a1, ha1, _, hs1, _⟩ := spl.dstCommit
              cases Option.some.inj (ha1.symm.trans ha')
              exact hs1
          exact ⟨fun h => (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1),
            fun h => (by decide : (165 : Nat) ≠ Market.size.toNat) (hSz.symm.trans h.2.1)⟩
        have hA : a = b.acct i := (acctOrEmpty_eq_of_lookup ha).symm
        have hPreSz : a.data.size = 165 := by
          rw [hA]
          rcases hi with rfl | rfl
          · exact spl.srcSize
          · exact spl.dstSize
        refine ⟨fun h => (by decide : (165 : Nat) ≠ portfolioLayout.totalSize.toNat) (hPreSz.symm.trans h.2.1),
          fun h => (by decide : (165 : Nat) ≠ Market.size.toNat) (hPreSz.symm.trans h.2.1), fun hR => ?_⟩
        rcases hi with rfl | rfl
        · obtain ⟨a1, ha1, ho1, hs1, _, _, _, _, _, _, hm1⟩ := spl.srcCommit
          exact ⟨a1, ha1, Or.inr ⟨ho1.trans (hA ▸ hR.1), by omega, hm1.trans (hA ▸ hR.2.2)⟩⟩
        · obtain ⟨a1, ha1, ho1, hs1, _, _, _, _, _, _, hm1⟩ := spl.dstCommit
          exact ⟨a1, ha1, Or.inr ⟨ho1.trans (hA ▸ hR.1), by omega, hm1.trans (hA ▸ hR.2.2)⟩⟩
      · by_cases hOwn : (b.acct i).owner = splToken2022ProgId
        · refine Or.inl ⟨fun a' ha' => ?_, fun a ha => ?_⟩
          · exact ⟨fun h => out.tok22NoEsc hTok22 h22 i hi hOwn a' ha' h.1,
              fun h => out.tok22NoEsc hTok22 h22 i hi hOwn a' ha' h.1⟩
          · have hA : a = b.acct i := (acctOrEmpty_eq_of_lookup ha).symm
            have hO : a.owner = splToken2022ProgId := hA ▸ hOwn
            exact ⟨fun h => w.hProgNe2022 (h.1.symm.trans hO),
              fun h => w.hProgNe2022 (h.1.symm.trans hO),
              fun h => (w.hProgNe2022 (h.1.symm.trans hO)).elim⟩
        · obtain ⟨hK, hKN⟩ := out.tok22Keep hTok22 i hi hOwn
          exact Or.inr ⟨hK, fun hn a' ha' => (hKN hn a' ha').2⟩
    by_cases hks : k = b.key src
    · exact tokCase src (Or.inl rfl) hks
    by_cases hkd : k = b.key dst
    · exact tokCase dst (Or.inr rfl) hkd
    exact Or.inr ⟨fun a ha => out.others k a hk0 hk1 hks hkd ha,
      fun hn a' ha' => (out.othersNone k hk0 hk1 hks hkd hn a' ha').2⟩
  have hMktMono : ∀ k m, c.accts k = some m → (IsMktAcct w.progId m ∨ IsRetiredAcct w.progId m) →
      ∃ m', post.accts k = some m' ∧ (IsMktAcct w.progId m' ∨ IsRetiredAcct w.progId m') := by
    intro k m hm hL
    by_cases hk1 : k = b.key 1
    · subst k
      obtain ⟨a', ha'⟩ := hSlot1Pres
      have hEq : m = b.acct 1 := Option.some.inj (hm.symm.trans pre.stPresent)
      subst hEq
      exact ⟨a', ha', (hSlot1Mkt a' ha').2 hL⟩
    · rcases hNonSlot1 k hk1 with ⟨_, hNone⟩ | ⟨hKeep, _⟩
      · rcases hL with hM | hR
        · exact ((hNone m hm).2.1 hM).elim
        · exact (hNone m hm).2.2 hR
      · obtain ⟨m', hm', ho, hd⟩ := hKeep m hm
        exact ⟨m', hm', hL.imp (fun h => isMktAcct_of_eq ho.symm hd.symm h)
          (fun h => ⟨ho.trans h.1, hd ▸ h.2.1, by simp [hd, h.2.2]⟩)⟩
  have hLegsEq : ∀ mk, progMarketLegs w.progId mk post pKeys = progMarketLegs w.progId mk c pKeys := by
    intro mk
    apply progMarketLegs_eq_of_pointwise
    intro q _
    by_cases hq1 : q = b.key 1
    · subst q
      obtain ⟨a', ha'⟩ := hSlot1Pres
      rw [ha', pre.stPresent]
      by_cases hP' : IsPflAcct w.progId a'
      · obtain ⟨_, hLeg, hPOld⟩ := (hSlot1Pfl a' ha').1 hP'
        simp only [hP', hPOld, ↓reduceIte, pflLegsFor]
        exact congrArg (List.filter _) (List.map_congr_left fun j hj => hLeg j (List.mem_range.mp hj))
      · have hPOld : ¬ IsPflAcct w.progId (b.acct 1) := fun h => hP' ((hSlot1Pfl a' ha').2 h)
        simp only [hP', hPOld, ↓reduceIte]
    · rcases hNonSlot1 q hq1 with ⟨hPostN, hPreN⟩ | ⟨hKeep, hNone⟩
      · cases h2 : post.accts q with
        | none =>
          cases h1 : c.accts q with
          | none => rfl
          | some a => simp [(hPreN a h1).1]
        | some a' =>
          simp only [(hPostN a' h2).1, ↓reduceIte]
          cases h1 : c.accts q with
          | none => rfl
          | some a => simp [(hPreN a h1).1]
      · cases h1 : c.accts q with
        | none =>
          cases h2 : post.accts q with
          | none => rfl
          | some a' =>
            have hSz := hNone h1 a' h2
            have hNP : ¬ IsPflAcct w.progId a' := fun h =>
              (by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans h.2.1)
            simp [hNP]
        | some a =>
          obtain ⟨a', ha', ho, hd⟩ := hKeep a h1
          rw [ha']
          have hIff : IsPflAcct w.progId a' ↔ IsPflAcct w.progId a :=
            ⟨fun h => isPflAcct_of_eq ho hd h, fun h => isPflAcct_of_eq ho.symm hd.symm h⟩
          by_cases hP : IsPflAcct w.progId a
          · simp only [hIff.mpr hP, hP, ↓reduceIte]
            exact pflLegsFor_of_data_eq hd
          · simp only [mt hIff.mp hP, hP, ↓reduceIte]
  refine ⟨inv.1, ?_, ?_, ?_⟩
  · intro pk p hp hP
    by_cases h1 : pk = b.key 1
    · subst pk
      exact ((hSlot1Pfl p hp).1 hP).1
    · rcases hNonSlot1 pk h1 with ⟨hPostN, _⟩ | ⟨hKeep, hNone⟩
      · exact ((hPostN p hp).1 hP).elim
      · cases hOld : c.accts pk with
        | none =>
          have hSz := hNone hOld p hp
          exact ((by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans hP.2.1)).elim
        | some p0 =>
          obtain ⟨p', hp', ho, hd⟩ := hKeep p0 hOld
          cases Option.some.inj (hp'.symm.trans hp)
          exact inv.2.1 pk p0 hOld (isPflAcct_of_eq ho hd hP)
  · intro pk p hp hP j hj
    by_cases h1 : pk = b.key 1
    · subst pk
      obtain ⟨_, hLeg, hPOld⟩ := (hSlot1Pfl p hp).1 hP
      rw [hLeg j hj]
      exact legWellFormed_of_mkt_mono hMktMono (inv.2.2.1 (b.key 1) (b.acct 1) pre.stPresent hPOld j hj)
    · rcases hNonSlot1 pk h1 with ⟨hPostN, _⟩ | ⟨hKeep, hNone⟩
      · exact ((hPostN p hp).1 hP).elim
      · cases hOld : c.accts pk with
        | none =>
          have hSz := hNone hOld p hp
          exact ((by decide : (0 : Nat) ≠ portfolioLayout.totalSize.toNat) (hSz.symm.trans hP.2.1)).elim
        | some p0 =>
          obtain ⟨p', hp', ho, hd⟩ := hKeep p0 hOld
          cases Option.some.inj (hp'.symm.trans hp)
          have hWf := inv.2.2.1 pk p0 hOld (isPflAcct_of_eq ho hd hP) j hj
          exact legWellFormed_of_mkt_mono hMktMono (by simpa only [legOf, hd] using hWf)
  · intro mk a ha hM
    rw [hLegsEq mk]
    by_cases h1 : mk = b.key 1
    · subst mk
      obtain ⟨hMOld, hPres⟩ := (hSlot1Mkt a ha).1 hM
      exact hPres _ _ (inv.2.2.2 (b.key 1) (b.acct 1) pre.stPresent hMOld)
    · rcases hNonSlot1 mk h1 with ⟨hPostN, _⟩ | ⟨hKeep, hNone⟩
      · exact ((hPostN a ha).2 hM).elim
      · cases hOld : c.accts mk with
        | none =>
          have hSz := hNone hOld a ha
          exact ((by decide : (0 : Nat) ≠ Market.size.toNat) (hSz.symm.trans hM.2.1)).elim
        | some a0 =>
          obtain ⟨a', ha', ho, hd⟩ := hKeep a0 hOld
          cases Option.some.inj (ha'.symm.trans ha)
          have hOldOk := inv.2.2.2 mk a0 hOld (isMktAcct_of_eq ho hd hM)
          simpa only [mktOf, hd] using hOldOk
/-- All seven vault handlers preserve `DebtChainInv` with zero debt increment. -/
theorem vault_preserves_debtChainInv {o : LiveOp}
    (scope : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .claimReward, .depositBuffer, .withdrawBuffer])
    (inv : DebtChainInv w.progId c pKeys U)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (run : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys U := by
  cases o
  all_goals simp at scope
  case' depositCollateral =>
    obtain ⟨b, _, _, _, _, pre, out, legs, _⟩ :=
      handleDepositCollateral_complete_noWrap bounds policy w.hProgNe2022 run
    have out := out.1
  case' withdrawCollateral =>
    obtain ⟨b, _, _, _, _, _, pre, out, legs, _, _, _⟩ :=
      handleWithdrawCollateral_complete bounds policy w.hProgNe2022 run
    have out := out.1
  case' depositCollateral | withdrawCollateral =>
    apply debtChainInv_of_vault_common h22 inv pre out
    · intro a' ha'
      obtain ⟨a1, ha1, hLegs⟩ := legs
      cases Option.some.inj (ha1.symm.trans ha')
      have hPOld : IsPflAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
      refine ⟨fun _ => ⟨inv.2.1 _ _ pre.stPresent hPOld, hLegs, hPOld⟩, fun _ => ?_⟩
      obtain ⟨a2, ha2, ho, hs, hr⟩ := out.stateCommit
      cases Option.some.inj (ha2.symm.trans ha')
      exact ⟨ho.trans pre.stOwner, hs.trans pre.stSize,
        (congrArg PortfolioHeader.magic hr).trans pre.stMagic⟩
    · intro a' ha'
      obtain ⟨a2, ha2, _, hs, _⟩ := out.stateCommit
      cases Option.some.inj (ha2.symm.trans ha')
      have hSz : a'.data.size = portfolioLayout.totalSize.toNat := hs.trans pre.stSize
      refine ⟨fun h => ((by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat)
          (hSz.symm.trans h.2.1)).elim, fun hL => ?_⟩
      rcases hL with hM | hR
      · exact ((by decide : portfolioLayout.totalSize.toNat ≠ Market.size.toNat)
          (pre.stSize.symm.trans hM.2.1)).elim
      · exact ((by decide : MAGIC_PORTFOLIO ≠ MAGIC_CLOSED) (pre.stMagic.symm.trans hR.2.2)).elim
  case' depositInsurance =>
    obtain ⟨b, _, _, _, _, _, pre, out, _⟩ := handleDepositInsurance_gen_noWrap bounds policy w.hProgNe2022 run
  case' depositBuffer =>
    obtain ⟨b, _, _, _, _, _, pre, out⟩ := handleDepositBuffer_gen bounds policy w.hProgNe2022 run
  case' withdrawInsurance =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out⟩ := handleWithdrawInsurance_gen bounds policy w.hProgNe2022 run
  case' withdrawBuffer =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out⟩ := handleWithdrawBuffer_gen bounds policy w.hProgNe2022 run
  case' claimReward =>
    obtain ⟨b, _, _, _, _, _, _, _, _, pre, out, _⟩ := handleClaimReward_complete bounds policy w.hProgNe2022 run
  all_goals
    apply debtChainInv_of_vault_common h22 inv pre out
    · intro a' ha'
      obtain ⟨a2, ha2, _, hs, _⟩ := out.stateCommit
      cases Option.some.inj (ha2.symm.trans ha')
      have hSz : a'.data.size = Market.size.toNat := hs.trans pre.stSize
      refine ⟨fun h => ((by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
          (hSz.symm.trans h.2.1)).elim, fun h => ((by decide : Market.size.toNat ≠ portfolioLayout.totalSize.toNat)
          (pre.stSize.symm.trans h.2.1)).elim⟩
    · intro a' ha'
      obtain ⟨a2, ha2, ho, hs, hr⟩ := out.stateCommit
      cases Option.some.inj (ha2.symm.trans ha')
      have hMOld : IsMktAcct w.progId (b.acct 1) := ⟨pre.stOwner, pre.stSize, pre.stMagic⟩
      have hMNew : IsMktAcct w.progId a' := ⟨ho.trans pre.stOwner, hs.trans pre.stSize,
        (congrArg Market.magic hr).trans pre.stMagic⟩
      refine ⟨fun _ => ⟨hMOld, fun ls u ok => ?_⟩, fun _ => Or.inl hMNew⟩
      change mktOf a' = _ at hr
      rw [hr]
      exact ok
#print axioms vault_preserves_debtChainInv
end Percolator.Verify.TypedResolveDebtVault
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolveDebtVault."
