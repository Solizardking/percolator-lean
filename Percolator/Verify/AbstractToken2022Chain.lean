/-
  Percolator.Verify.AbstractToken2022Chain — Compiled Token-2022 chain verification across ALL 21
  Core `LiveOp`s under `CpiPolicyAgaveToken2022`, plus `Token2022ExternalScope`, foreign external
  programs, slot ticks, and reverts, preserving full `TypedToken2022GlobalInvAt` (including
  `PflMmExact`) and transitive `w.Frozen c0 cN` (including retired-market permanence).
-/
import Percolator.Verify.AbstractToken2022Scope
import Percolator.Verify.AbstractToken2022Simple
import Percolator.Verify.AbstractToken2022Lifecycle
import Percolator.Verify.AbstractToken2022Vault
import Percolator.Verify.AbstractToken2022Dmp
import Percolator.Verify.AbstractToken2022Trade
import Percolator.Verify.AbstractToken2022LiqTail
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022Chain

open LeanSVM LeanSVM.Verify
open Percolator Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractToken2022Scope
open Percolator.Verify.AbstractToken2022Simple
open Percolator.Verify.AbstractToken2022Vault

export Percolator.Verify.AbstractToken2022Scope
  (mintSnapshot mintDataPtr mintPermanentDelegate supportedMint Token2022AccountRule
   Token2022ExternalScope token2022_external_preserves_globalInv
   token2022_foreign_preserves_globalInv token2022_accts_eq_preserves_globalInv)

export Percolator.Verify.AbstractToken2022Vault
  (token2022TransferSlots Token2022TransferScope)

/-- All scope clauses concern transaction inputs, authorities or the chosen DEX. -/
structure Token2022CoreScope (w : TypedWorld) (o : LiveOp) (c : AccountDb)
    (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray) : Prop where
  present : ∀ k, c.accts k = none → metaIsWritable metas k = false
  transfer : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
    .depositBuffer, .withdrawBuffer, .claimReward, .liquidate] →
    Token2022TransferScope w o c metas signers ix
  signers : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers
  vaultSeed : w.VaultSeedScope o metas
  matcher : o = .tradeWithMatcher → (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId

/-- Every Core LiveOp preserves the Token-2022 invariant under the canonical mixed-token CPI policy. -/
theorem token2022_core_preserves_globalInv {w : TypedWorld} {c : AccountDb} (o : LiveOp)
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022CoreScope w o c metas signers ix)
    (run : o.handler ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey (commitTx c metas signers post) w.dexKey ∧
      w.Frozen c (commitTx c metas signers post) := by
  cases o with
  | initDex | createMarket | updateOracle | resolveMarket | closeAccount =>
    exact AbstractToken2022Lifecycle.lifecycle (by simp) bounds policy run inv
  | initPortfolio => exact token2022_initPortfolio_preserves_globalInv bounds scope.present run inv
  | startWindDown => exact token2022_startWindDown_preserves_globalInv bounds scope.present run inv
  | setPortfolioMatcher => exact token2022_setPortfolioMatcher_preserves_globalInv bounds scope.present run inv
  | depositCollateral | withdrawCollateral | depositInsurance | withdrawInsurance
  | depositBuffer | withdrawBuffer | claimReward =>
    exact AbstractToken2022Vault.vault (by simp) bounds policy (scope.transfer (by simp)) run inv
  | refreshLeg | clearDeadLeg | claimResolved => exact AbstractToken2022Dmp.core (by simp) bounds run inv
  | trade => exact AbstractToken2022Trade.trade bounds run inv
  | tradeWithMatcher => exact AbstractToken2022Trade.tradeWithMatcher bounds policy (scope.matcher rfl) run inv
  | liquidate =>
    exact AbstractToken2022LiqTail.core bounds inv policy (scope.transfer (by simp)) scope.signers scope.vaultSeed run

/-- Executed steps cover all 21 Core LiveOps under the mixed-token CPI policy. -/
inductive Token2022ScopedStep (w : TypedWorld) : AccountDb → AccountDb → Prop where
  | live {c : AccountDb} (o : LiveOp)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (scope : Token2022CoreScope w o c metas signers ix)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | foreign {c c'} (ext : Pubkey) (different : ext ≠ w.progId)
      (notToken2022 : ext ≠ splToken2022ProgId)
      (runtime : AgaveExternalIxStep ext w.isOffCurve
        (fun k => k = w.vaultKey) w.allowedSigners c c') : Token2022ScopedStep w c c'
  | tick {c c'} (slotMono : c.slot.toNat ≤ c'.slot.toNat) (same : c'.accts = c.accts) :
      Token2022ScopedStep w c c'
  | external {c c'} (scope : Token2022ExternalScope w c c') : Token2022ScopedStep w c c'
  | core {c : AccountDb} (o : LiveOp)
      (covered : o ∈ [.initPortfolio, .startWindDown, .setPortfolioMatcher,
        .initDex, .createMarket, .updateOracle, .resolveMarket, .closeAccount,
        .refreshLeg, .clearDeadLeg, .claimResolved])
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (present : ∀ k, c.accts k = none → metaIsWritable metas k = false)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | trading {c : AccountDb} (o : LiveOp) (covered : o = .trade ∨ o = .tradeWithMatcher)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (matcher : o = .tradeWithMatcher → (metas[4]?).map TxAccMeta.key ≠ some splToken2022ProgId)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | transfer {c : AccountDb} (o : LiveOp)
      (covered : o ∈ [.depositCollateral, .withdrawCollateral, .depositInsurance, .withdrawInsurance,
        .depositBuffer, .withdrawBuffer, .claimReward])
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (scope : Token2022TransferScope w o c metas signers ix)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post)
      (run : o.handler ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedStep w c (commitTx c metas signers post)
  | revert {c : AccountDb} (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (code : UInt64) (post : SvmState)
      (run : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix w.progId hCpi) = .err code post) :
      Token2022ScopedStep w c
        (executeChainTxnWithCpi c w.progId Core.dispatch metas signers ix hCpi)

/-- Single-step preservation uses handler proofs, with no post-invariant premise. -/
theorem token2022_step_preserves_globalInv {w : TypedWorld} {c c' : AccountDb}
    (step : Token2022ScopedStep w c c')
    (inv : TypedToken2022GlobalInvAt w.progId w.vaultKey c w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c' w.dexKey ∧ w.Frozen c c' := by
  cases step with
  | live o metas signers ix hCpi post bounds policy scope _ run =>
    exact token2022_core_preserves_globalInv o bounds policy scope run inv
  | foreign ext different notToken2022 runtime =>
    exact token2022_foreign_preserves_globalInv different notToken2022 runtime inv
  | tick _ same => exact token2022_accts_eq_preserves_globalInv same inv
  | external scope => exact token2022_external_preserves_globalInv scope inv
  | core o covered metas signers ix hCpi post bounds policy present _ run =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
    rcases covered with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | c
    · exact token2022_initPortfolio_preserves_globalInv bounds present run inv
    · exact token2022_startWindDown_preserves_globalInv bounds present run inv
    · exact token2022_setPortfolioMatcher_preserves_globalInv bounds present run inv
    · exact AbstractToken2022Lifecycle.lifecycle (by simp) bounds policy run inv
    · exact AbstractToken2022Lifecycle.lifecycle (by simp) bounds policy run inv
    · exact AbstractToken2022Lifecycle.lifecycle (by simp) bounds policy run inv
    · exact AbstractToken2022Lifecycle.lifecycle (by simp) bounds policy run inv
    · exact AbstractToken2022Lifecycle.lifecycle (by simp) bounds policy run inv
    · exact AbstractToken2022Dmp.core (by simpa using c) bounds run inv
  | trading o covered metas signers ix hCpi post bounds policy matcher _ run =>
    rcases covered with rfl | rfl
    · exact AbstractToken2022Trade.trade bounds run inv
    · exact AbstractToken2022Trade.tradeWithMatcher bounds policy (matcher rfl) run inv
  | transfer o covered metas signers ix hCpi post bounds policy scope _ run =>
    exact AbstractToken2022Vault.vault covered bounds policy scope run inv
  | revert metas signers ix hCpi _ code post run =>
    simpa only [executeChainTxnWithCpi, run] using (And.intro inv (AuthFrozen.refl w.progId w.dexKey c))

/-- Complete interleaved traces of all 21 Core LiveOps, reverts, ticks and external custody steps. -/
inductive Token2022ScopedTrace (w : TypedWorld) : AccountDb → AccountDb → Prop where
  | refl (c) : Token2022ScopedTrace w c c
  | step {c0 c1 c2} (pre : Token2022ScopedTrace w c0 c1)
      (next : Token2022ScopedStep w c1 c2) : Token2022ScopedTrace w c0 c2
  | tick {c0 c1 c2} (pre : Token2022ScopedTrace w c0 c1)
      (slotMono : c1.slot.toNat ≤ c2.slot.toNat) (same : c2.accts = c1.accts) :
      Token2022ScopedTrace w c0 c2
  | revert {c0 c1 : AccountDb} (pre : Token2022ScopedTrace w c0 c1)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (code : UInt64) (post : SvmState)
      (run : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas signers ix w.progId hCpi) = .err code post) :
      Token2022ScopedTrace w c0
        (executeChainTxnWithCpi c1 w.progId Core.dispatch metas signers ix hCpi)
  | initPortfolio {c0 c1 : AccountDb} (pre : Token2022ScopedTrace w c0 c1)
      (metas : List TxAccMeta) (signers : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas signers ix)
      (policy : CpiPolicyAgaveToken2022 w.progId hCpi)
      (present : ∀ k, c1.accts k = none → metaIsWritable metas k = false)
      (dispatchRun : Core.dispatch ACC_MEM_LO
        (serializeTxWithCpi c1 metas signers ix w.progId hCpi) = .ok () post)
      (run : LiveOp.initPortfolio.handler ACC_MEM_LO
        (serializeTxWithCpi c1 metas signers ix w.progId hCpi) = .ok () post) :
      Token2022ScopedTrace w c0 (commitTx c1 metas signers post)
  | external {c0 c1 c2} (pre : Token2022ScopedTrace w c0 c1)
      (scope : Token2022ExternalScope w c1 c2) : Token2022ScopedTrace w c0 c2

theorem token2022_trace_preserves_globalInv (w : TypedWorld) {c0 cN : AccountDb}
    (tr : Token2022ScopedTrace w c0 cN)
    (h0 : TypedToken2022GlobalInvAt w.progId w.vaultKey c0 w.dexKey) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey cN w.dexKey ∧ w.Frozen c0 cN := by
  induction tr with
  | refl => exact ⟨h0, AuthFrozen.refl _ _ _⟩
  | step _ next ih => exact (token2022_step_preserves_globalInv next ih.1).imp_right ih.2.trans
  | tick _ _ same ih => exact (token2022_accts_eq_preserves_globalInv same ih.1).imp_right ih.2.trans
  | revert _ _ _ _ _ _ _ _ run ih => simpa only [executeChainTxnWithCpi, run] using ih
  | initPortfolio _ _ _ _ _ _ bounds _ present _ run ih =>
    exact (token2022_initPortfolio_preserves_globalInv bounds present run ih.1).imp_right ih.2.trans
  | external _ scope ih => exact (token2022_external_preserves_globalInv scope ih.1).imp_right ih.2.trans

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022Chain."
end Percolator.Verify.AbstractToken2022Chain
