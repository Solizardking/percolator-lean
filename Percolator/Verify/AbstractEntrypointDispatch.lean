import Percolator.Verify.AbstractEntrypointDispatchB
/-! Core entry-point protocol safety, noninterference, constructive exit and quote noninterference. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractEntrypointDispatch
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.WireAuto Percolator
open LeanSVM.AccountView OracleAdapter TypedAccounts
open TypedChainComposition in
/-- Full Core entry success preserves the protocol invariant, frozen authorization keys, and
vault backing inequality by composing the concrete handler preservation theorems. -/
theorem core_entrypoint_protocol (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {cpi : VerifyCpiHandler} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (policy : CpiPolicyAgave w.progId cpi) (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤
        w.splBal (commitTx c metas signers t) + w.vaultBal c := by
  have run : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () t :=
    (entry_ok_iff .percolator).mp success
  obtain ⟨k, step⟩ := typed_of_exec w bounds policy h22 signed scope
  have committed : executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix cpi =
      commitTx c metas signers t := by
    simp only [executeChainTxnWithCpi, run]
  rw [committed] at step
  have facts := step.facts (TypedComposition.waveHandlers w) inv
  exact ⟨facts.1, facts.2.1, facts.2.2.1⟩
open TypedChainComposition in
/-- Under the unified Agave + Token-2022 CPI policy, `Token2022NoOwnerEscalation` is discharged
automatically with no separate Token-2022 frame hypothesis. -/
theorem core_entrypoint_protocol_token2022Policy (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {t : SvmState}
    (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c) (policy : CpiPolicyAgaveToken2022 w.progId cpi)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤
        w.splBal (commitTx c metas signers t) + w.vaultBal c :=
  core_entrypoint_protocol w bounds inv policy.toAgave
    (TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy) signed scope success
open TypedChainComposition in
/-- Under the classic SPL-Token `defaultCpiHandler`, both CPI policy and Token-2022 non-escalation
are discharged unconditionally, so classic SPL-Token market safety is unchanged. -/
theorem core_entrypoint_protocol_defaultCpi (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix defaultCpiHandler)
    (success : Core.entrypoint ACC_MEM_LO (serializeTx c metas signers ix w.progId) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤
        w.splBal (commitTx c metas signers t) + w.vaultBal c :=
  core_entrypoint_protocol w bounds inv (defaultCpiHandler_satisfies_cpiPolicyAgave w.progId)
    (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation w.progId) signed scope success
open TypedChainComposition TypedCoreNoninterference in
/-- Successful Core entry preserves another owner's flat, nondelegated portfolio and capital floor. -/
theorem core_entrypoint_noninterference {w : TypedWorld} {c metas signers ix cpi} {ownerKey pflKey : Pubkey}
    {minCap : Nat} {t : SvmState} (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgave w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers t) pflKey minCap := by
  have run : Core.dispatch ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId cpi) = .ok () t :=
    (entry_ok_iff .percolator).mp success
  simpa only [executeChainTxnWithCpi, run] using
    TypedCoreUnconditionalExit.core_dispatch_preserves_flat_nondelegated flat absent bounds policy h22
open TypedChainComposition TypedCoreNoninterference in
/-- Under the unified Agave + Token-2022 CPI policy, another owner's flat nondelegated portfolio
is preserved with no separate Token-2022 frame hypothesis. -/
theorem core_entrypoint_noninterference_token2022Policy {w : TypedWorld} {c metas signers ix cpi}
    {ownerKey pflKey : Pubkey} {minCap : Nat} {t : SvmState}
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap) (absent : ownerKey ∉ signers)
    (bounds : AgaveTxBounds c metas signers ix) (policy : CpiPolicyAgaveToken2022 w.progId cpi)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers t) pflKey minCap :=
  core_entrypoint_noninterference flat absent bounds policy.toAgave
    (TypedToken2022Guard.token2022NoOwnerEscalation_of_policy policy) success
open TypedChainComposition TypedCoreNoninterference in
/-- Under the classic SPL-Token `defaultCpiHandler`, flat-portfolio noninterference holds with no
extra CPI or Token-2022 hypotheses. -/
theorem core_entrypoint_noninterference_defaultCpi {w : TypedWorld} {c metas signers ix} {ownerKey pflKey : Pubkey}
    {minCap : Nat} {t : SvmState} (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap)
    (absent : ownerKey ∉ signers) (bounds : AgaveTxBounds c metas signers ix)
    (success : Core.entrypoint ACC_MEM_LO (serializeTx c metas signers ix w.progId) = (0, t)) :
    FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey (commitTx c metas signers t) pflKey minCap :=
  core_entrypoint_noninterference flat absent bounds (defaultCpiHandler_satisfies_cpiPolicyAgave w.progId)
    (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation w.progId) success
open TypedChainComposition TypedCoreNoninterference in
/-- Classic SPL-Token collateral isolation: under `CpiPolicyAgaveToken2022`, any successful Core
entrypoint execution (including transactions passing Token-2022 accounts) preserves an SPL-Token
DEX's invariant, frozen authorities, vault backing inequality, and non-signing flat portfolios. -/
theorem core_entrypoint_spl_collateral_safety_unchanged (w : TypedWorld) {c : AccountDb} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} {cpi : VerifyCpiHandler} {ownerKey pflKey : Pubkey} {minCap : Nat}
    {t : SvmState} (bounds : AgaveTxBounds c metas signers ix) (inv : w.Inv c)
    (policy : CpiPolicyAgaveToken2022 w.progId cpi)
    (signed : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (scope : w.TxVaultScope c metas signers ix cpi)
    (flat : FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey c pflKey minCap) (absent : ownerKey ∉ signers)
    (success : Core.entrypoint ACC_MEM_LO (serializeTxWithCpi c metas signers ix w.progId cpi) = (0, t)) :
    w.Inv (commitTx c metas signers t) ∧ w.Frozen c (commitTx c metas signers t) ∧
      w.splBal c + w.vaultBal (commitTx c metas signers t) ≤ w.splBal (commitTx c metas signers t) + w.vaultBal c ∧
      FlatNonDelegatedPortfolioAt w.progId w.dexKey ownerKey
        (commitTx c metas signers t) pflKey minCap := by
  have proto := core_entrypoint_protocol_token2022Policy w bounds inv policy signed scope success
  have ni := core_entrypoint_noninterference_token2022Policy flat absent bounds policy success
  exact ⟨proto.1, proto.2.1, proto.2.2, ni⟩
open TypedOutageExit AbstractWindDownTrace TypedChainComposition LeanSVM.Verify.ChainLiveness in
theorem core_entrypoint_exit_exists (c : Chain) (pid dexKey pflKey ownerKey destKey mintKey vaultKey tokKey : Pubkey)
    (d f dst mnt vlt : ChainAcct) (ix : ByteArray) (amount : UInt64)
    (bounds : AgaveTxBounds c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix)
    (distinct : [dexKey, pflKey, ownerKey, destKey, mintKey, vaultKey, tokKey].Nodup) (hd : c.accts dexKey = some d)
    (hf : c.accts pflKey = some f) (hdst : c.accts destKey = some dst) (hmnt : c.accts mintKey = some mnt)
    (hvlt : c.accts vaultKey = some vlt) (ixOp : byteArrayRead ix 0 = IxOp.withdrawCollateral) (ixLen : 9 ≤ ix.size)
    (ixAmt : byteArrayReadU64 ix 1 = amount) (amtPos : 0 < amount.toNat) (owner : d.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (dexOf d).magic = MAGIC_DEX ∧ (pflOf f).magic = MAGIC_PORTFOLIO)
    (linked : (pflOf f).dex = dexKey ∧ (pflOf f).owner = ownerKey) (tokId : tokKey = splTokenProgId)
    (dexMint : (dexOf d).quoteMint = mintKey) (dexVault : (dexOf d).vaultPda = vaultKey)
    (flat : ∀ j : UInt64, j.toNat < 8 → (portfolioLayout.readSlotBytes f.data j.toNat).active = 0 ∨
    (portfolioLayout.readSlotBytes f.data j.toNat).side = SIDE_FLAT) (capGe : amount.toNat ≤ (pflOf f).capital.toNat)
    (noOv : ((pflOf f).capital.toNat - amount.toNat) + (pflOf f).totalLockedMm.toNat < 2 ^ 64)
    (imOk : (pflOf f).totalIm.toNat ≤ ((pflOf f).capital.toNat - amount.toNat) + (pflOf f).totalLockedMm.toNat)
    (totCapGe : amount.toNat ≤ (dexOf d).totalCapital.toNat) (vaultBalGe : amount.toNat ≤ (dexOf d).vaultBalance.toNat)
    (splOwn : vlt.owner = splTokenProgId ∧ mnt.owner = splTokenProgId ∧ dst.owner = splTokenProgId)
    (splSz : vlt.data.size = 165 ∧ mnt.data.size = 82 ∧ dst.data.size = 165) (mintInit : byteArrayRead mnt.data 45 = 1)
    (mintDec : byteArrayRead mnt.data 44 = (dexOf d).decimals) (vaultSt : byteArrayRead vlt.data 108 = 1)
    (destSt : byteArrayRead dst.data 108 = 1) (vaultMint : byteArrayReadPubkey vlt.data 0 = mintKey)
    (destMint : byteArrayReadPubkey dst.data 0 = mintKey) (vaultNN : byteArrayReadU32 vlt.data 109 = 0)
    (destNN : byteArrayReadU32 dst.data 109 = 0) (vaultAuth : byteArrayReadPubkey vlt.data 32 = vaultKey)
    (splBal : amount.toNat ≤ vlt.splAmount.toNat) (splNoOv : dst.splAmount.toNat + amount.toNat < 2 ^ 64)
    (pda : pdaDerive (pda3SeedsBytes TAG_DEX_VAULT dexKey (dexOf d).vaultBump) (pubkeyToBytes pid) = pubkeyToBytes
    vaultKey) (offCurve : ConcreteIsOffCurvePda vaultKey)
    (vaultDelegate : byteArrayReadU32 vlt.data 72 = 1 → byteArrayReadPubkey vlt.data 76 ≠ vaultKey) : ∃ t,
      Core.entrypoint ACC_MEM_LO
    (serializeTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] ix pid) = (0, t)
    ∧ ∃ vlt' dst',
      (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t).accts
        vaultKey = some vlt' ∧
      (commitTx c (withdrawMetas dexKey pflKey ownerKey destKey mintKey vaultKey tokKey) [ownerKey] t).accts
        destKey = some dst' ∧
      vlt'.splAmount = vlt.splAmount - amount ∧ dst'.splAmount = dst.splAmount + amount := by
  obtain ⟨t, run, post⟩ := TypedOutageExit.op7_withdraw_constructive c pid dexKey pflKey ownerKey destKey mintKey
    vaultKey tokKey d f dst mnt vlt ix amount bounds distinct hd hf hdst hmnt hvlt ixOp ixLen ixAmt amtPos owner size
    magic linked tokId dexMint dexVault flat capGe noOv imOk totCapGe vaultBalGe splOwn splSz mintInit mintDec vaultSt
    destSt vaultMint destMint vaultNN destNN vaultAuth splBal splNoOv pda offCurve vaultDelegate
  obtain ⟨_, _, d', f', vlt', dst', _, _, hv, hd, rest⟩ := post
  exact ⟨t, (entry_ok_iff .percolator).mpr run, vlt', dst', hv, hd, rest.2.2.2.2.2.2.2.2.2.2.2⟩
/-- Quote soundness together with account non-interference at transaction commit.
Read-only protection includes duplicate-meta privilege merging and accounts absent from `metas`. -/
theorem oracle_amm_quote_noninterference {input : Ptr} {s t : SvmState} {c : Chain} {metas : List TxAccMeta}
    {signers : List Pubkey} {key : Pubkey} (opcode : OpcodeInput 2 input s)
    (success : OracleAmmMatcher.entrypoint input s = (0, t)) (readonly : metaIsWritable metas key = false) :
    (∃ (ctx feed lp : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr),
      parseStrict3 input PErr.aliasedAccounts s = .ok (ctx, feed, lp, ix, pid) s ∧
      readPubkey s lp.keyPtr = readPubkey s (ctx.dataPtr + OracleAmmMatcher.AmmOff.lpPfl)) ∧
    (commitTx c metas signers t).accts key = c.accts key := by
  obtain ⟨ctx, feed, lp, ix, pid, d, seq, qty, parsed, hd, _, _, _, pinned, _⟩ :=
    oracle_amm_quote_sound opcode success
  exact ⟨⟨ctx, feed, lp, ix, pid, parsed, hd ▸ pinned⟩, commitTx_readOnly_eq c metas signers t readonly⟩
end Percolator.Verify.AbstractEntrypointDispatch
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractEntrypointDispatch."
