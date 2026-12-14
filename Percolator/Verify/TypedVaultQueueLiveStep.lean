import Percolator.Verify.TypedVaultQueueCpiDeposit
import Percolator.Verify.TypedVaultQueueCpiWithdraw
import Percolator.Verify.TypedVaultQueueLiveQueueOp
import LeanSVM.Verify.Hygiene

/-!
Compiled live-AMM + multi-LP queue step relation (Issue #152, Deliverable 2).

Admits ALL realistic concurrent Vault + Core + OracleAmm activity during LP A's withdraw delay
with ZERO assumed `VaultDepositCommitSpec` or `VaultWithdrawCpiContract`:
- LP B's compiled Op 2 (`DepositVault`) & Op 3 (`WithdrawVault`) under derived `AuthenticCpi`
  (`calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler`, arbitrary `linked`)
- Vault queue ops (Op 5 `RequestWithdrawVault`, Op 6 `CancelWithdrawVault`, invalid/short ops)
- Vault Op 1 (`SetVaultMatcher` + Core Op 22) and Op 4 (`VaultTakeoverLiquidate` + Core Op 12)
- Core `OracleAmmMatcher` fills (`handleTradeWithMatcher` + `handleOracleAmmQuote`)
- Compiled `Core.dispatch` (all 21 ops: fills, refreshes, liquidations, claims, deposits, cranks)
- Read-only vault ops, `InitPortfolio`, Insurance/Reward Core CPIs, external Agave txs, slot ticks.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueLiveStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.VaultOps Percolator.Core.SimpleOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCoreOwnerScopedNi
open Percolator.Verify.TypedOpenOwnerScopedNi Percolator.Verify.TypedShareLedgerTrace
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueLiveMath

/-- Compiled live-AMM + multi-LP step relation tracking realised LP portfolio loss `lossDelta`. -/
inductive CompiledVaultLiveQueueStep (cfg : VaultLpConfig) (rKey lpOwner : Pubkey) :
    Chain → Chain → Nat → Prop where
  | vaultDepositAuth {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (linked : List (List UInt8))
      (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 2)
      (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
      (hRecRO : ∀ m ∈ metas, m.key = rKey → m.isWritable = false) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c
        (executeChainTxnWithLinkedCpi c cfg.vaultProgId PercolatorVault.dispatch metas sg ix
          (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) linked) 0
  | vaultWithdrawAuth {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (linked : List (List UInt8))
      (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size) (hOp : byteArrayRead ix 0 = 3)
      (hVaultMeta : ∀ m0, metas.head? = some m0 → m0.key = cfg.vaultKey)
      (hRecRO : ∀ m ∈ metas, m.key = rKey → m.isWritable = false) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c
        (executeChainTxnWithLinkedCpi c cfg.vaultProgId PercolatorVault.dispatch metas sg ix
          (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler) linked) 0
  | vaultQueueOp {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas sg ix)
      (kind : ix.size = 0 ∨ byteArrayRead ix 0 = 5 ∨ byteArrayRead ix 0 = 6 ∨
        9 ≤ byteArrayRead ix 0)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c
        (executeChainTxnWithCpi c cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi) 0
  | vaultCancelQueue {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (post : SvmState) (bounds : AgaveTxBounds c metas sg ix) (hNoSign : lpOwner ∉ sg)
      (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (run : handleCancelWithdrawVault ACC_MEM_LO
        (serializeTx c metas sg ix cfg.vaultProgId) = .ok () post) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c (commitTx c metas sg post) 0
  | vaultSetMatcher {c : Chain} (pvMetas : List TxAccMeta) (pvSg : List Pubkey) (pvIx : ByteArray)
      (pvCpi : VerifyCpiHandler) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSg pvIx cfg.vaultProgId 6)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK2 : bPv.key 2 = cfg.lpPflKey)
      (hPvK3 : bPv.key 3 = cfg.vaultAuthPda) (hw0 : WritableSlot bPv 0)
      (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ rKey)
      (pvRun : handleSetVaultMatcher ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSg pvIx cfg.vaultProgId pvCpi) = .ok () tPv)
      (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
      (hData104 : AccMemUnchanged bPv.sPre tPv (bPv.dataPtr 0) 104)
      (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
      (hTotSame : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
        bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares))
      (coreMetas : List TxAccMeta) (coreSg : List Pubkey) (coreIx : ByteArray) (postCore : SvmState)
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSg tPv) coreMetas coreSg coreIx)
      (hCoreLink : cfg.vaultAuthPda ∈ coreSg ∧
        (coreMetas[0]?).map TxAccMeta.key = some cfg.lpPflKey ∧
        (coreMetas[2]?).map TxAccMeta.key = some (bPv.key 5))
      (coreRun : handleSetPortfolioMatcher ACC_MEM_LO
        (serializeTx (commitTx c pvMetas pvSg tPv) coreMetas coreSg coreIx cfg.w.progId) =
          .ok () postCore) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c
        (commitTx (commitTx c pvMetas pvSg tPv) coreMetas coreSg postCore) 0
  | vaultTakeover {c : Chain} (pvMetas : List TxAccMeta) (pvSg : List Pubkey) (pvIx : ByteArray)
      (pvCpi : VerifyCpiHandler) (tPv : SvmState)
      (bPv : TxSlotBundle c pvMetas pvSg pvIx cfg.vaultProgId 13)
      (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK2 : bPv.key 2 = cfg.w.dexKey)
      (hPvK9 : bPv.key 9 = cfg.lpPflKey) (hw0 : WritableSlot bPv 0)
      (hPflROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecROPv : ∀ m ∈ pvMetas, m.isWritable = true → m.key ≠ rKey)
      (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
        (serializeTxWithCpi c pvMetas pvSg pvIx cfg.vaultProgId pvCpi) = .ok () tPv)
      (hHdr0 : AccMemUnchanged bPv.sPre tPv (bPv.slotPtr 0) 88)
      (hData104 : AccMemUnchanged bPv.sPre tPv (bPv.dataPtr 0) 104)
      (hMag0 : tPv.readU32 (bPv.dataPtr 0 + 0) = MAGIC_PVAULT)
      (hTotSame : tPv.readU64 (bPv.dataPtr 0 + PvOff.totalShares) =
        bPv.sPre.readU64 (bPv.dataPtr 0 + PvOff.totalShares))
      (coreMetas : List TxAccMeta) (coreSg : List Pubkey) (coreIx : ByteArray)
      (cpi : VerifyCpiHandler) (postCore : SvmState)
      (hInv : cfg.w.Inv (commitTx c pvMetas pvSg tPv))
      (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSg tPv) coreMetas coreSg coreIx)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSg)
      (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
      (hCoreLink : cfg.vaultAuthPda ∈ coreSg ∧ byteArrayReadU64 coreIx 1 = byteArrayReadU64 pvIx 1 ∧
        ∀ bC : TxSlotBundle (commitTx c pvMetas pvSg tPv) coreMetas coreSg
          coreIx cfg.w.progId 8, bC.key 0 = bPv.key 2 ∧ bC.key 1 = bPv.key 3 ∧
          bC.key 2 = bPv.key 4 ∧ bC.key 7 = bPv.key 9)
      (hNotVictim : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSg tPv) coreMetas coreSg
        coreIx cfg.w.progId 7, cfg.lpPflKey ≠ bC.key 2)
      (coreRun : handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi (commitTx c pvMetas pvSg tPv) coreMetas coreSg coreIx cfg.w.progId cpi) =
          .ok () postCore) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c
        (commitTx (commitTx c pvMetas pvSg tPv) coreMetas coreSg postCore)
        (vaultCapNav c cfg.lpPflKey -
          vaultCapNav (commitTx (commitTx c pvMetas pvSg tPv) coreMetas coreSg postCore) cfg.lpPflKey)
  | coreOracleAmmFill {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (cpi : VerifyCpiHandler) (post : SvmState) (absent : cfg.vaultAuthPda ∉ sg)
      (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave cfg.w.progId cpi)
      (b : TxSlotBundle c metas sg ix cfg.w.progId 6) (target : cfg.lpPflKey = b.key 3)
      (coreRun : handleTradeWithMatcher ACC_MEM_LO
        (serializeTxWithCpi c metas sg ix cfg.w.progId cpi) = .ok () post)
      (ammInput : Ptr) (sQuote tQuote : SvmState)
      (ammRun : handleOracleAmmQuote ammInput sQuote = .ok () tQuote)
      (hAgree : ∀ (settlePre : SvmState) (ctx : Ptr)
          (ctxAcc feedAcc lpPfl : AccountView) (ix' : LeanSVM.ByteSlice) (progId : Ptr),
        settlePre.readU64 (ctx + 16) = (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 5 →
        settleMatcherOffersLoop
          ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 0)
          ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 1)
          ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 3) ctx 0 settlePre = .ok () post →
        Input.parseStrict3 ammInput PErr.aliasedAccounts sQuote =
          .ok (ctxAcc, feedAcc, lpPfl, ix', progId) sQuote →
        SpanValid ctxAcc.dataPtr AmmOff.size ∧
        readPubkey sQuote (AccountView.keyPtr ctxAcc) =
          (mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).key 5 ∧
        readPubkey sQuote (AccountView.keyPtr lpPfl) = cfg.lpPflKey ∧
        ∀ off : UInt64, off.toNat < 32 →
          settlePre.readU8 ((mkCanonBundle (progId := cfg.w.progId) bounds b.hLen).dataPtr 5 + off) =
            tQuote.readU8 (ctxAcc.dataPtr + off))
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c (commitTx c metas sg post)
        (vaultCapNav c cfg.lpPflKey - vaultCapNav (commitTx c metas sg post) cfg.lpPflKey)
  | coreDispatchNonOwner {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (cpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas sg ix)
      (policy : CpiPolicyAgave cfg.w.progId cpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
      (scope : CoreTxDisjointFromPortfolio cfg.lpPflKey metas sg cfg.vaultAuthPda)
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c
        (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas sg ix cpi)
        (vaultCapNav c cfg.lpPflKey -
          vaultCapNav (executeChainTxnWithCpi c cfg.w.progId Core.dispatch metas sg ix cpi) cfg.lpPflKey)
  | vaultDispatchRO {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (bounds : AgaveTxBounds c metas sg ix)
      (env : CpiAgaveTxStrict cfg.vaultProgId
        (txSlotLayout c metas sg ix cfg.vaultProgId hCpi bounds) hCpi)
      (hVaultRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.vaultKey)
      (hPflRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ cfg.lpPflKey)
      (hRecRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ rKey) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c
        (executeChainTxnWithCpi c cfg.vaultProgId PercolatorVault.dispatch metas sg ix hCpi) 0
  | vaultInitPflCpi {c : Chain} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (post : SvmState) (bounds : AgaveTxBounds c metas sg ix)
      (coreRun : handleInitPortfolio ACC_MEM_LO
        (serializeTx c metas sg ix cfg.w.progId) = .ok () post) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c (commitTx c metas sg post) 0
  | insRewCoreCpi {c : Chain} (op : LiveOp)
      (hOp : op ∈ [.depositInsurance, .withdrawInsurance, .claimReward,
        .depositBuffer, .withdrawBuffer])
      (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (post : SvmState)
      (bounds : AgaveTxBounds c metas sg ix)
      (hTok : ∀ b : TxSlotBundle c metas sg ix cfg.w.progId 7, b.key 6 = splTokenProgId)
      (coreRun : op.handler ACC_MEM_LO (serializeTx c metas sg ix cfg.w.progId) = .ok () post) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c (commitTx c metas sg post) 0
  | externalTx {c c' : Chain} (extProg : Pubkey)
      (neCore : extProg ≠ cfg.w.progId) (neVault : extProg ≠ cfg.vaultProgId)
      (isOffCurve : IsOffCurvePda) (isProgPda allowedSigners : Pubkey → Prop)
      (run : AgaveExternalIxStep extProg isOffCurve isProgPda allowedSigners c c') :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c c' 0
  | slotTick {c c' : Chain} (hSlot : c.slot.toNat ≤ c'.slot.toNat) (hAccts : c'.accts = c.accts) :
      CompiledVaultLiveQueueStep cfg rKey lpOwner c c' 0

/-- Total loss-budget update (returns `L` unchanged whenever `loss = 0` or `shares = 0`). -/
def addStepOpt (L : LossBudget) (loss shares : Nat) : LossBudget :=
  if h : loss = 0 ∨ shares = 0 then L
  else L.addStep loss shares (Nat.pos_of_ne_zero (fun hs => h (Or.inr hs)))

theorem addStepOpt_zero (L : LossBudget) (shares : Nat) : addStepOpt L 0 shares = L := by
  unfold addStepOpt
  simp

theorem addStepOpt_pos (L : LossBudget) (loss shares : Nat) (hPos : 0 < shares) :
    addStepOpt L loss shares = L.addStep loss shares hPos := by
  unfold addStepOpt
  by_cases h0 : loss = 0
  · simp [h0, LossBudget.addStep]
  · have hNe : ¬ (loss = 0 ∨ shares = 0) := by omega
    simp [hNe]

/-- Multi-step compiled live-AMM + multi-LP trace accumulating ONLY realised AMM/Core/Takeover
trading losses into `LossBudget` (zero increase on LP B deposits/withdrawals or non-loss ops). -/
inductive CompiledVaultLiveQueueTrace (cfg : VaultLpConfig) (rKey lpOwner : Pubkey) :
    Chain → Chain → LossBudget → Prop where
  | refl (c : Chain) : CompiledVaultLiveQueueTrace cfg rKey lpOwner c c LossBudget.zero
  | snoc {c0 c1 c2 : Chain} {L : LossBudget} {lossDelta : Nat} :
      CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L →
      CompiledVaultLiveQueueStep cfg rKey lpOwner c1 c2 lossDelta →
      CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c2
        (addStepOpt L lossDelta (vaultTotalShares c1 cfg.vaultKey))

/-- Convenience constructor for non-loss steps (`lossDelta = 0`): `L` is syntactically unchanged. -/
theorem CompiledVaultLiveQueueTrace.snocZero {cfg : VaultLpConfig} {rKey lpOwner : Pubkey}
    {c0 c1 c2 : Chain} {L : LossBudget}
    (tr : CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c1 L)
    (step : CompiledVaultLiveQueueStep cfg rKey lpOwner c1 c2 0) :
    CompiledVaultLiveQueueTrace cfg rKey lpOwner c0 c2 L := by
  simpa only [addStepOpt_zero] using tr.snoc step

#print axioms addStepOpt_zero
#print axioms CompiledVaultLiveQueueTrace.snocZero

end Percolator.Verify.TypedVaultQueueLiveStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueLiveStep."
