/-
  Percolator.Verify.AbstractToken2022Vault — Compiled Token-2022 preservation for all 7 vault
  transfer handlers (`depositCollateral`, `withdrawCollateral`, `depositInsurance`,
  `withdrawInsurance`, `depositBuffer`, `withdrawBuffer`, `claimReward`) via `AbstractToken2022VaultOps`.
-/
import Percolator.Verify.AbstractToken2022Simple
import Percolator.Verify.AbstractToken2022VaultOps
import Percolator.Verify.AbstractToken2022OpLiqFee
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022Vault

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultSpecs Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractToken2022VaultBase Percolator.Verify.AbstractToken2022VaultOps
  Percolator.Verify.AbstractToken2022OpLiqFee
open Percolator.Verify.TypedVaultWire (DirtyOK not_retired)
open Percolator.Verify.AbstractToken2022Scope Percolator.Verify.AbstractToken2022Simple

/-- Wire positions of vault transfers and the liquidation fee. -/
def token2022TransferSlots (o : LiveOp) : Fin 7 × Fin 7 × Fin 7 :=
  match o with
  | .depositCollateral | .depositInsurance | .depositBuffer => (3, 5, 4)
  | .claimReward => (4, 5, 3)
  | _ => (5, 3, 4)

/-- Input-only scope for a transfer against the tracked DEX and supported base token accounts. -/
structure Token2022TransferScope (w : TypedWorld) (o : LiveOp) (c : AccountDb)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  tracked : ∀ b : Slots c metas signers ix w.progId, b.key 0 = w.dexKey
  inputs : ∀ b : Slots c metas signers ix w.progId,
    TokenInputs b (token2022TransferSlots o).1
      (token2022TransferSlots o).2.1 (token2022TransferSlots o).2.2

section VaultLift

variable {w : TypedWorld} {o : LiveOp} {c : AccountDb}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {post : SvmState}

private inductive TransferMove {o : LiveOp} (b : Slots c metas signers ix w.progId) (amount : UInt64)
    (du : Dex → Dex) : Fin 7 → Fin 7 → Fin 7 → Prop where
  | deposit (auth : Authorization b vaultSlots)
      (credit : ∀ d, (du d).vaultBalance = d.vaultBalance + amount) : TransferMove (o := o) b amount du 3 5 4
  | withdraw {sl : TransferSlots} (auth : Authorization b sl)
      (funded : amount.toNat ≤ (dexOf (b.acct 0)).vaultBalance.toNat)
      (outflow : o.isOutflow = true)
      (debit : ∀ d, (du d).vaultBalance = d.vaultBalance - amount) :
      TransferMove (o := o) b amount du sl.vault sl.counterparty sl.mint

private theorem transfer_tracked {α : Type} {codec : TypedStructCodec α}
    {b bExact : Slots c metas signers ix w.progId} {stSz : UInt64} {stMagic : UInt32}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (inv : Inv w c) (tracked : b.key 0 = w.dexKey)
    (pre : PreGen codec b stSz stMagic)
    (records : PostGen codec b src dst mint amount du au hCpi post)
    (tokens : CollateralPostGen splToken2022ProgId bExact src dst mint amount post)
    (move : TransferMove (o := o) b amount du src dst mint)
    (state : DirtyOK w c (commitTx c metas signers post) (b.key 1))
    (fields : ∀ d, (du d).magic = d.magic ∧ (du d).vaultPda = d.vaultPda ∧
      (du d).quoteMint = d.quoteMint := by exact fun _ => ⟨rfl, rfl, rfl⟩) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  have facts : Facts w (.live o) c (commitTx c metas signers post) := by
    refine stepFacts_core inv (fun k => k = b.key 0 ∨ k = b.key 1 ∨ k = b.key src ∨ k = b.key dst)
      (fun k a nk ha => records.others k a (by simp_all) (by simp_all) (by simp_all) (by simp_all) ha)
      (fun k nk hn => records.othersNone k (by simp_all) (by simp_all) (by simp_all) (by simp_all) hn) ?_ ?_
    · rintro k (rfl | rfl | rfl | rfl)
      · obtain ⟨a, found, _, size, _⟩ := records.dexCommit
        exact DirtyOK.sized pre.dexPresent found (pre.dexSize ▸ by decide)
          (size.trans pre.dexSize ▸ by decide) (size.trans pre.dexSize ▸ by decide)
          (fun retired => (not_retired pre.dexMagic (by decide) retired).elim)
      · exact state
      · obtain ⟨_, found, owner, size, _, _, _, _, _, _, magic⟩ := tokens.srcCommit
        exact dirtyOK_token165 (token_slot_present tokens.srcSize) found tokens.srcSize size owner magic
      · obtain ⟨_, found, owner, size, _, _, _, _, _, _, magic⟩ := tokens.dstCommit
        exact dirtyOK_token165 (token_slot_present tokens.dstSize) found tokens.dstSize size owner magic
    · intro d v hd hv typed vault buckets token mintKey owner delegate backing
      have dEq : b.acct 0 = d := TypedSimpleWire.acct_eq b (tracked.symm ▸ hd)
      obtain ⟨d', foundD, ownerD, sizeD, readD⟩ := records.dexCommit
      obtain ⟨_, foundD', _, _, bucketsD⟩ := records.conservationCommit (dEq.symm ▸ buckets)
      have bucketsPost : Conserves (dexOf d') := Option.some.inj (foundD'.symm.trans foundD) ▸ bucketsD
      change dexOf d' = du (dexOf (b.acct 0)) at readD
      obtain ⟨magicD, vaultD, mintD⟩ := fields (dexOf (b.acct 0))
      have typedD : IsDexAcct w.progId d' :=
        ⟨ownerD.trans (dEq ▸ typed.1), sizeD.trans (dEq ▸ typed.2.1),
          (congrArg Dex.magic readD).trans (magicD.trans (dEq ▸ typed.2.2))⟩
      have quote : (dexOf d').quoteMint = (dexOf d).quoteMint := by rw [readD, mintD, dEq]
      have vault' : (dexOf d').vaultPda = w.vaultKey := by rw [readD, vaultD, dEq, vault]
      suffices ∃ (idx : Fin 7) (v' : ChainAcct), b.key idx = w.vaultKey ∧
          (commitTx c metas signers post).accts (bExact.key idx) = some v' ∧
          v'.owner = (bExact.acct idx).owner ∧ v'.data.size = 165 ∧ v'.splMint = bExact.key mint ∧
          v'.splOwner = (bExact.acct idx).splOwner ∧ (v'.splState = 1 ∨ v'.splState = 2) ∧
          ((bExact.acct idx).splDelegateOpt = 0 → v'.splDelegateOpt = 0) ∧
          (bExact.acct idx).owner = splToken2022ProgId ∧ (bExact.acct idx).splMint = bExact.key mint ∧
          (dexOf d').vaultBalance.toNat ≤ v'.splAmount.toNat ∧
          v.splAmount.toNat + (dexOf d').vaultBalance.toNat ≤ v'.splAmount.toNat + (dexOf d).vaultBalance.toNat ∧
          (o.isOutflow = false → v.splAmount.toNat ≤ v'.splAmount.toNat) by
        obtain ⟨idx, v', hA, fV, owV, szV, mnV, wlV, stV, dlV, owP, mnP, g1, g2, g3⟩ := this
        have vEq : bExact.acct idx = v := TypedSimpleWire.acct_eq bExact (hA.symm ▸ hv)
        exact ⟨d', v', tracked ▸ foundD, typedD, vault', bucketsPost, quote, hA ▸ fV,
          (isCollateralTokenFor_2022_iff v').mpr ⟨owV.trans owP, szV, stV⟩,
          mnV.trans (mnP.symm.trans ((congrArg ChainAcct.splMint vEq).trans (mintKey.trans quote.symm))),
          wlV.trans ((congrArg ChainAcct.splOwner vEq).trans owner),
          dlV ((congrArg ChainAcct.splDelegateOpt vEq).trans delegate), g1, g2, g3⟩
      cases move with
      | deposit auth credit =>
        have key : b.key 5 = w.vaultKey :=
          auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans (dEq ▸ vault))
        have vEq : bExact.acct 5 = v := TypedSimpleWire.acct_eq bExact (key.symm ▸ hv)
        obtain ⟨v', foundV, ownerV, sizeV, mintV, walletV, stateV, delegateV, room, balance, _⟩ := tokens.dstCommit
        have vBalance : v'.splAmount.toNat = v.splAmount.toNat + amount.toNat := by
          rw [balance, u64_add_toNat_noWrap room, vEq]
        have dBalance : (dexOf d').vaultBalance.toNat ≤ (dexOf d).vaultBalance.toNat + amount.toNat := by
          rw [readD, credit, UInt64.toNat_add, dEq]
          exact Nat.mod_le _ _
        exact ⟨5, v', key, foundV, ownerV, sizeV, mintV, walletV, Or.inl stateV, (delegateV.trans ·),
          tokens.dstOwner, tokens.dstMintPre, by omega, by omega, fun _ => by omega⟩
      | withdraw auth funded outflow debit =>
        have key : b.key _ = w.vaultKey :=
          auth.vault.trans ((congrArg Dex.vaultPda pre.dexRead.symm).trans (dEq ▸ vault))
        have vEq : bExact.acct _ = v := TypedSimpleWire.acct_eq bExact (key.symm ▸ hv)
        obtain ⟨v', foundV, ownerV, sizeV, mintV, walletV, stateV, delegateV, bound, balance, _⟩ := tokens.srcCommit
        have vBalance : v'.splAmount.toNat = v.splAmount.toNat - amount.toNat := by
          rw [balance, u64_sub_toNat_noWrap bound, vEq]
        have dBalance : (dexOf d').vaultBalance.toNat = (dexOf d).vaultBalance.toNat - amount.toNat := by
          rw [readD, debit, u64_sub_toNat_noWrap funded, dEq]
        rw [dEq] at funded
        exact ⟨_, v', key, foundV, ownerV, sizeV, mintV, walletV, Or.inl stateV, delegateV,
          tokens.srcOwner, tokens.srcMintPre, by omega, by omega, fun no => False.elim (by simp [outflow] at no)⟩
  exact ⟨facts.1, facts.2.1⟩

private theorem vault_pfl_dirty {b : Slots c metas signers ix w.progId}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : PortfolioHeader → PortfolioHeader}
    (inv : Inv w c) (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (records : PostGen (svm_codec PortfolioHeader) b src dst mint amount du au hCpi post)
    (hLegs : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
      ∀ j, j < 8 → legOf a j = legOf (b.acct 1) j)
    (hDex : ∀ p, (au p).dex = p.dex := by exact fun _ => rfl)
    (hMm : ∀ p, (au p).totalLockedMm = p.totalLockedMm := by exact fun _ => rfl) :
    DirtyOK w c (commitTx c metas signers post) (b.key 1) := by
  obtain ⟨a, lookup, legs⟩ := hLegs
  obtain ⟨_, lookup', _, size, read⟩ := records.stateCommit
  cases lookup.symm.trans lookup'
  exact dirtyOK_pfl_upd inv pre.stPresent lookup size pre.stOwner
    (pre.stSize.trans (congrArg UInt64.toNat portfolioLayout_totalSize)) pre.stMagic
    (fun p => ⟨hDex p, hMm p⟩) read fun j hj => legs j hj

private theorem vault_mkt_dirty {b : Slots c metas signers ix w.progId}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : Market → Market}
    (inv : Inv w c) (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (records : PostGen (svm_codec Market) b src dst mint amount du au hCpi post)
    (hInvU : ∀ m, MktGlobalInv m → MktGlobalInv (au m) := by exact fun _ h => h)
    (hMagU : ∀ m, (au m).magic = m.magic := by exact fun _ => rfl)
    (hDexU : ∀ m, (au m).dex = m.dex := by exact fun _ => rfl)
    (hFrzU : ∀ m, mktFrozenFields (au m) = mktFrozenFields m := by exact fun _ => rfl) :
    DirtyOK w c (commitTx c metas signers post) (b.key 1) :=
  let ⟨_, lookup, owner, size, read⟩ := records.stateCommit
  dirtyOK_mkt_upd inv pre.stPresent lookup owner size pre.stOwner pre.stSize pre.stMagic
    (fun m => ⟨hDexU m, hFrzU m, hMagU m, hInvU m⟩) read

/-- Seven executed vault handlers lift audited exact Token-2022 transfers to the chain invariant. -/
theorem vault {w : TypedWorld} {c : AccountDb} {o : LiveOp}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (covered : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
      .depositBuffer, .withdrawBuffer, .claimReward])
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022TransferScope w o c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : Inv w c) :
    Inv w (commitTx c metas signers post) ∧ w.Frozen c (commitTx c metas signers post) := by
  cases o
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, or_self] at covered
  case depositCollateral =>
    obtain ⟨eb, _, ep⟩ := handleDepositCollateral_token2022_exact bounds policy w.hProgNe2022 run
    obtain ⟨b, auth, _, _, _, pre, ⟨rec_, _⟩, legs⟩ :=
      handleDepositCollateral_complete bounds policy.toAgave w.hProgNe2022 run
    exact transfer_tracked (o := .depositCollateral) inv (scope.tracked b) pre rec_
      (ep (scope.inputs eb)) (.deposit auth fun _ => rfl) (vault_pfl_dirty inv pre rec_ legs)
  case withdrawCollateral =>
    obtain ⟨eb, _, ep⟩ := handleWithdrawCollateral_token2022_exact bounds policy w.hProgNe2022 run
    obtain ⟨b, auth, _, _, _, fnd, pre, ⟨rec_, _⟩, legs, _⟩ :=
      handleWithdrawCollateral_complete bounds policy.toAgave w.hProgNe2022 run
    exact transfer_tracked (o := .withdrawCollateral) inv (scope.tracked b) pre rec_
      (ep (scope.inputs eb)) (.withdraw auth fnd rfl fun _ => rfl) (vault_pfl_dirty inv pre rec_ legs)
  case depositInsurance =>
    obtain ⟨eb, _, ep⟩ := handleDepositInsurance_token2022_exact bounds policy w.hProgNe2022 run
    obtain ⟨b, auth, _, _, _, _, pre, rec_, _⟩ :=
      handleDepositInsurance_gen_noWrap bounds policy.toAgave w.hProgNe2022 run
    exact transfer_tracked (o := .depositInsurance) inv (scope.tracked b) pre rec_
      (ep (scope.inputs eb)) (.deposit auth fun _ => rfl) (vault_mkt_dirty inv pre rec_)
  case withdrawInsurance =>
    obtain ⟨eb, _, ep⟩ := handleWithdrawInsurance_token2022_exact bounds policy w.hProgNe2022 run
    obtain ⟨b, auth, _, _, _, _, _, _, fnd, pre, rec_⟩ :=
      handleWithdrawInsurance_gen bounds policy.toAgave w.hProgNe2022 run
    exact transfer_tracked (o := .withdrawInsurance) inv (scope.tracked b) pre rec_
      (ep (scope.inputs eb)) (.withdraw auth fnd rfl fun _ => rfl) (vault_mkt_dirty inv pre rec_)
  case depositBuffer =>
    obtain ⟨eb, _, ep⟩ := handleDepositBuffer_token2022_exact bounds policy w.hProgNe2022 run
    obtain ⟨b, auth, _, _, _, _, pre, rec_⟩ :=
      handleDepositBuffer_gen bounds policy.toAgave w.hProgNe2022 run
    exact transfer_tracked (o := .depositBuffer) inv (scope.tracked b) pre rec_
      (ep (scope.inputs eb)) (.deposit auth fun _ => rfl) (vault_mkt_dirty inv pre rec_)
  case withdrawBuffer =>
    obtain ⟨eb, _, ep⟩ := handleWithdrawBuffer_token2022_exact bounds policy w.hProgNe2022 run
    obtain ⟨b, auth, _, _, _, _, _, _, fnd, pre, rec_⟩ :=
      handleWithdrawBuffer_gen bounds policy.toAgave w.hProgNe2022 run
    exact transfer_tracked (o := .withdrawBuffer) inv (scope.tracked b) pre rec_
      (ep (scope.inputs eb)) (.withdraw auth fnd rfl fun _ => rfl) (vault_mkt_dirty inv pre rec_)
  case claimReward =>
    obtain ⟨eb, _, ep⟩ := handleClaimReward_token2022_exact bounds policy w.hProgNe2022 run
    obtain ⟨b, auth, _, _, _, _, _, _, fnd, pre, ⟨rec_, _⟩⟩ :=
      handleClaimReward_complete bounds policy.toAgave w.hProgNe2022 run
    exact transfer_tracked (o := .claimReward) inv (scope.tracked b) pre rec_
      (ep (scope.inputs eb)) (.withdraw auth fnd rfl fun _ => rfl) (vault_mkt_dirty inv pre rec_)

end VaultLift
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Vault."
end Percolator.Verify.AbstractToken2022Vault
