import Percolator.Verify.TypedOpenEquityKernels
import Percolator.Verify.AbstractOpenOwnerSimpleVault
import Percolator.Verify.TypedSimpleSpecs
import Percolator.Verify.TypedVaultSpecs

namespace Percolator.Verify.TypedOpenStepSimpleOracle
open LeanSVM LeanSVM.Verify Percolator TypedChainComposition TypedCoreNoninterference
open TypedSimpleSpecs TypedVaultSpecs AgaveAuto TxCommitFrame TypedSimpleWire
open TypedCoreExactRules TypedOpenEquityKernels AbstractOpenOwnerBase AbstractOpenOwnerSimpleVault

/-- Direct non-existential delta for all 15 simple and vault Core operations when the portfolio
owner did not sign: either every portfolio byte and runtime owner is unchanged (preserving
`portfolioEquity` and every `legEquity` identically), or an unsigned positive collateral deposit
increases `capital` (and therefore `portfolioEquity` and every `legEquity`) by exactly `amount`. -/
inductive SimpleVaultDelta (op : LiveOp) (ix : ByteArray) : ChainAcct → ChainAcct → Prop where
  | dataUnchanged {before after : ChainAcct}
      (hOwn : after.owner = before.owner) (hData : after.data = before.data) :
      SimpleVaultDelta op ix before after
  | unsignedDeposit {before after : ChainAcct}
      (hOp : op = .depositCollateral)
      (hCredit : PositiveCollateralDelta before after (byteArrayReadU64 ix 1)) :
      SimpleVaultDelta op ix before after

theorem SimpleVaultDelta.preserves_open {progId dexKey ownerKey : Pubkey} {c c' : AccountDb}
    {op : LiveOp} {ix : ByteArray} {pKey : Pubkey} {before after : ChainAcct}
    (hOpen : OpenPortfolioAt progId dexKey ownerKey c pKey)
    (hPre : c.accts pKey = some before) (hPost : c'.accts pKey = some after)
    (hDelta : SimpleVaultDelta op ix before after) :
    OpenPortfolioAt progId dexKey ownerKey c' pKey := by
  cases hDelta with
  | dataUnchanged hOwn hData =>
    obtain ⟨a, ha, fields⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPre)
    refine ⟨after, hPost, ?_⟩
    simpa only [IsPflAcct, pflOf, hOwn, hData] using fields
  | unsignedDeposit _ hCredit =>
    exact hOpen.of_positiveCollateralDelta hPre hPost hCredit

theorem SimpleVaultDelta.equity_rule {op : LiveOp} {ix : ByteArray} {before after : ChainAcct}
    (hDelta : SimpleVaultDelta op ix before after) :
    (portfolioEquity after = portfolioEquity before ∧
      ∀ j : Fin 8, legEquity after j = legEquity before j) ∨
    ∃ amount : UInt64, 0 < amount.toNat ∧
      portfolioEquity after = portfolioEquity before + amount.toNat ∧
      ∀ j : Fin 8, legEquity after j = legEquity before j + amount.toNat := by
  cases hDelta with
  | dataUnchanged _ hData =>
    left
    rcases before with ⟨bK, bO, bL, bD, bE⟩
    rcases after with ⟨aK, aO, aL, aD, aE⟩
    dsimp only at hData
    subst hData
    exact ⟨rfl, fun _ => rfl⟩
  | unsignedDeposit _ hCredit =>
    right
    obtain ⟨hPos, _, _, hHdr, hCapNat, hLegs⟩ := hCredit
    have hTot : (pflOf after).totalLockedMm = (pflOf before).totalLockedMm := by
      rw [hHdr]
    have hSum : sumLegPosPnl after = sumLegPosPnl before :=
      congrArg List.sum (List.map_congr_left fun j hj =>
        congrArg (fun l => l.posPnl.toNat) (hLegs ⟨j, List.mem_range.mp hj⟩))
    refine ⟨byteArrayReadU64 ix 1, hPos, ?_, fun j => ?_⟩
    · unfold portfolioEquity
      rw [hCapNat, hTot, hSum]
      omega
    · unfold legEquity
      rw [hCapNat, hLegs j]
      omega

/-- Direct step-indexed classification of all 15 simple + vault Core operations for any open
portfolio without owner signature (zero existential chains). -/
theorem open_simple_and_vault_step_delta {w : TypedWorld} {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {ownerKey pflKey : Pubkey} {pre : ChainAcct}
    {sPost : SvmState} {hCpi : VerifyCpiHandler} {o : LiveOp}
    (scope : o ∈ [.initDex, .createMarket, .updateOracle, .initPortfolio, .startWindDown,
      .resolveMarket, .closeAccount, .setPortfolioMatcher, .depositCollateral, .withdrawCollateral,
      .depositInsurance, .withdrawInsurance, .claimReward, .depositBuffer, .withdrawBuffer])
    (hOpen : OpenPortfolioAt w.progId w.dexKey ownerKey c pflKey) (hPre : c.accts pflKey = some pre)
    (hNoSign : ownerKey ∉ signers) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () sPost) :
    ∃ after, (commitTx c metas signers sPost).accts pflKey = some after ∧
      SimpleVaultDelta o ix pre after := by
  obtain ⟨before, after, hBefore, hAfter, hDelta⟩ :=
    open_simple_and_vault_exact_delta scope hOpen hNoSign hB hPol h22 hRun
  cases Option.some.inj (hBefore.symm.trans hPre)
  exact ⟨after, hAfter, hDelta.elim
    (fun h => h ▸ .dataUnchanged rfl rfl)
    (fun h => h.elim (fun hLam => .dataUnchanged hLam.2.1 hLam.1)
      (fun ⟨hOp, hCred⟩ => .unsignedDeposit hOp hCred))⟩

#print axioms SimpleVaultDelta.equity_rule
#print axioms open_simple_and_vault_step_delta
end Percolator.Verify.TypedOpenStepSimpleOracle

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedOpenStepSimpleOracle."
