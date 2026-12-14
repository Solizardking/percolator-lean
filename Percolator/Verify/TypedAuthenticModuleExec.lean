import Percolator.Verify.TypedAuthenticModuleDepositCommit
import Percolator.Verify.TypedAuthenticModuleWithdrawCommit

/-!
Closes Issue #133 Part 1 (Astra 6.3 P1): executes compiled `InsuranceModule.dispatch` in
`.committed` CPI mode (`serializeLinkedCoreTx`, `linkedCalleeProgs := [pubkeyToBytes w.progId]`)
under `AuthenticCpi w hCpi` (`calleeLinkedProgramCpiHandler w.progId Core.dispatch defaultCpiHandler`)
so BOTH Core DEX/market accounting AND SPL vault/user token balances move atomically by `+amt` /
`-amt`, preserving `w.Inv` (`dex.vaultBalance ≤ vault.splAmount`) even at the exact funded
boundary `dex.vaultBalance = vault.splAmount`.

Exports all 4 end-to-end committed-mode pool operations (`insDeposit`, `bufDeposit`, `insWithdraw`,
`bufWithdraw`) deriving `w.Inv c'`, `w.Frozen c c'`, post-`Snapshot t`, `Good`, and
`PoolNavEdgeFacts` with ZERO assumed postconditions, readbacks, or unaffected-pool frames.
-/
namespace Percolator.Verify.TypedAuthenticModuleExec

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticModuleDepositCommit
open Percolator.Verify.TypedAuthenticModuleWithdrawCommit Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedCorePoolNavComplete

/-- Committed-mode authentic insurance deposit (`op = 1`, `kind = 0`) on `serializeLinkedCoreTx`. -/
theorem authentic_linked_insDeposit_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav :=
  authentic_linked_deposit_step false s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hSign hDisp

/-- Committed-mode authentic buffer deposit (`op = 1`, `kind = 1`) on `serializeLinkedCoreTx`. -/
theorem authentic_linked_bufDeposit_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool)
    (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav :=
  authentic_linked_deposit_step true s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hSign hDisp

/-- Committed-mode authentic insurance withdrawal (`op = 2`, `kind = 0`) on `serializeLinkedCoreTx`. -/
theorem authentic_linked_insWithdraw_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool)
    (hRetain : ∀ p, s1.chain.accts t.insPool = some p →
      (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav := by
  obtain ⟨hI, hF, s2, hC, hD, hG, hE, _⟩ :=
    authentic_linked_withdraw_step false s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hRetain hDisp
  exact ⟨hI, hF, s2, hC, hD, hG, hE⟩

/-- Committed-mode authentic buffer withdrawal (`op = 2`, `kind = 1`) on `serializeLinkedCoreTx`. -/
theorem authentic_linked_bufWithdraw_step {w : TypedWorld} {t : Tracking w} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (s1 : Snapshot t) (env : ModuleEnv w t)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good)
    (bounds : AgaveTxBounds s1.chain metas sg ix) (hAuth : AuthenticCpi w hCpi)
    (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
    (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool)
    (hRetain : ∀ p, s1.chain.accts t.bufPool = some p →
      (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
    (hDisp : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId s1.chain metas sg ix t.moduleId hCpi) = .ok () post) :
    let c' := commitTx s1.chain metas sg post
    w.Inv c' ∧ w.Frozen s1.chain c' ∧
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ PoolNavEdgeFacts t.cap s1.nav s2.nav := by
  obtain ⟨hI, hF, s2, hC, hD, hG, hE, _⟩ :=
    authentic_linked_withdraw_step true s1 env hInv hDex hGood bounds hAuth hLen hOp hPool0 hRetain hDisp
  exact ⟨hI, hF, s2, hC, hD, hG, hE⟩

#print axioms authentic_linked_insDeposit_step
#print axioms authentic_linked_bufDeposit_step
#print axioms authentic_linked_insWithdraw_step
#print axioms authentic_linked_bufWithdraw_step
end Percolator.Verify.TypedAuthenticModuleExec
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleExec."
