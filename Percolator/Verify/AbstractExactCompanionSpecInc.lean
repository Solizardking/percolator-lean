import Percolator.Verify.AbstractExactCompanionSpecModel
import Percolator.Verify.AbstractIncClaimOp3Aux
import Percolator.Verify.AbstractIncClaimExists
import Percolator.Verify.AbstractIncInitPoolExists
import Percolator.Verify.AbstractIncSubmitExists
import LeanSVM.Verify.Hygiene
/-! # Exact Companion Specs: `IncentivesModule` Refinement (`AbstractExactCompanionSpecInc`, Issue #171)

The compiled `IncentivesModule` handlers compute exactly the pure record functions of
`AbstractExactCompanionSpecModel`.  Every theorem here is a corollary of an existing theorem and carries exactly
that theorem's hypotheses.  No handler is executed symbolically in this leaf.

Covered exactly:

* Op 3 (`ClaimEpoch`) is exact in two forms.
  * At the prefix state, from any successful `claimPrefix` run (`claim_prefix_exact`, from
    `AbstractIncClaimOp3Aux.claimPrefix_write_frame`): the pool record at the state handed to the PDA-signed SPL
    `MintTo` CPI is `incClaimPool` of the record before the run, the checkpoint record is `incClaimChk` of the
    record before the run, and the amount handed to the mint is `incPayoutNat`.
  * End to end in the canonical forward form (`claim_commit_exact`, from
    `AbstractIncClaimExists.inc_dispatch_claimEpoch_exists`): on the committed chain the pool, the checkpoint, the
    mint supply and the destination balance all move by exactly the model payout.
* Op 1 (`InitEpochPool`, register) is exact in the canonical forward form only, on a fresh pool
  (`register_exact`, from `AbstractIncInitPoolExists.inc_dispatch_initEpochPool_exists`).
* Op 2 (`SubmitReceipt`) is exact on the pool record in the canonical forward form only, on a fresh checkpoint
  with `targetKind = 0` (`submit_exact`, from `AbstractIncSubmitExists.inc_dispatch_submitReceipt_exists`).

Not covered: register and submit have no exact statement from an arbitrary successful run here.  The repo has no
whole-record from-run spec for `ReceiptCheckpoint.receiptKey` and `ReceiptCheckpoint.owner` after submit, so
`submit_exact` pins the checkpoint only through the fields its source theorem pins (`lastEpoch`, `hasClaimed`,
`epochScore`, `target`) together with `IncChkLive`. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractExactCompanionSpecInc
open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxBuilderAuto Percolator Percolator.IncentivesModule
open Percolator.Verify.AbstractGovUnlockLayout (splTokenAmount)
open Percolator.Verify.TypedIncSafetyDefs (IncCfg incPoolRecord incChkRecord)
open Percolator.Verify.AbstractIncClaimLayout (IncPoolCfg chkRecord poolRecord claimMetas claimIx cfgClaimOpenSlot
  ClaimKeysDistinct ClaimSizeBounds)
open Percolator.Verify.AbstractIncSafetyData (initPoolMetas initPoolIx submitMetas submitIx)
open Percolator.Verify.AbstractIncInitPoolRun (InitPoolPre initPoolCapNat)
open Percolator.Verify.AbstractIncSubmitRun (SubmitPre)
open Percolator.Verify.AbstractExactCompanionSpecModel

/-! ### Op 3 (`ClaimEpoch`) -/

/-- Op 3 up to the mint CPI computes exactly `incClaimPool` and `incClaimChk`, and hands `incPayoutNat` to the
    mint.  `poolA` and `chkA` are the second and third accounts of the parsed input. -/
theorem claim_prefix_exact {s sMid : SvmState}
    {tokProg mint destTok incAuth : AccountView} {payout : UInt64} {cfgKey : Ptr} {bump : UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : claimPrefix ACC_MEM_LO s = .ok (tokProg, mint, destTok, incAuth, payout, cfgKey, bump) sMid) :
    ∃ n cfgA ixS pidPtr poolA chkA ownerA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok poolA s ∧
      AccountView.nextCursor poolA s = .ok chkA s ∧
      AccountView.nextCursor chkA s = .ok ownerA s ∧
      AccountView.nextCursor ownerA s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok destTok s ∧
      AccountView.nextCursor destTok s = .ok incAuth s ∧
      AccountView.nextCursor incAuth s = .ok tokProg s ∧
      payout.toNat = incPayoutNat
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).epochScore.toNat
        (EpochPool.read s (AccountView.dataPtr poolA)).epochMintCap.toNat
        (EpochPool.read s (AccountView.dataPtr poolA)).totalScore.toNat ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).totalMinted.toNat + payout.toNat < 2 ^ 64 ∧
      (SpanValid (AccountView.dataPtr poolA) EpochPool.size →
       SpanValid (AccountView.dataPtr chkA) ReceiptCheckpoint.size →
       spansDisjoint (AccountView.dataPtr poolA) EpochPool.size (AccountView.dataPtr chkA) ReceiptCheckpoint.size →
       EpochPool.read sMid (AccountView.dataPtr poolA) =
         incClaimPool (EpochPool.read s (AccountView.dataPtr poolA)) payout ∧
       ReceiptCheckpoint.read sMid (AccountView.dataPtr chkA) =
         incClaimChk (ReceiptCheckpoint.read s (AccountView.dataPtr chkA))) := by
  obtain ⟨n, cfgA, ixS, pidPtr, poolA, chkA, ownerA, hParse, h1, h2, h3, h4, h5, h6, h7, hRest⟩ :=
    Percolator.Verify.AbstractIncClaimOp3Aux.claimPrefix_write_frame hLo hHi hOk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPay, hFit, -, -, -, -,
    hRec⟩ := hRest
  exact ⟨n, cfgA, ixS, pidPtr, poolA, chkA, ownerA, hParse, h1, h2, h3, h4, h5, h6, h7, hPay, hFit, hRec⟩

/-- Op 3 end to end, mint included: the canonical claim transaction runs, and on the committed chain the
    checkpoint is `incClaimChk`, the pool is `incClaimPool` at the model payout, and the mint supply and the
    destination balance both grow by exactly that payout. -/
theorem claim_commit_exact {cfg : IncPoolCfg} {chkKey ownerKey destTokKey : Pubkey} {c : Chain}
    (hWf : cfg.WellFormed) (hC : Percolator.Verify.AbstractIncClaimLayout.IncCfgLive cfg c)
    (hP : Percolator.Verify.AbstractIncClaimLayout.IncPoolLive cfg c)
    (hK : Percolator.Verify.AbstractIncClaimLayout.IncChkLive cfg chkKey ownerKey c)
    (hM : Percolator.Verify.AbstractIncClaimLayout.IncMintLive cfg c)
    (hD : Percolator.Verify.AbstractIncClaimLayout.IncDestTokenLive cfg destTokKey c)
    (hDist : ClaimKeysDistinct cfg chkKey ownerKey destTokKey) (hSz : ClaimSizeBounds cfg ownerKey c)
    (hSlot : cfgClaimOpenSlot cfg c ≤ c.slot.toNat) (hUncl : (chkRecord c chkKey).hasClaimed = 0)
    (hScPos : 0 < (chkRecord c chkKey).epochScore.toNat)
    (hTotPos : 0 < (poolRecord c cfg.poolKey).totalScore.toNat)
    (hCapPos : 0 < (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hPayoutFit : (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
      (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hCapOk : (poolRecord c cfg.poolKey).totalMinted.toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat ≤ (poolRecord c cfg.poolKey).epochMintCap.toNat)
    (hSupFit : (Percolator.Verify.AbstractIncClaimLayout.splMintSupply c cfg.mintKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64)
    (hDstFit : (splTokenAmount c destTokKey).toNat +
      (chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat < 2 ^ 64) :
    let metas := claimMetas cfg chkKey ownerKey destTokKey
    let s0 := serializeTx c metas [ownerKey] claimIx cfg.incProg
    let payout : UInt64 := UInt64.ofNat
      ((chkRecord c chkKey).epochScore.toNat * (poolRecord c cfg.poolKey).epochMintCap.toNat /
        (poolRecord c cfg.poolKey).totalScore.toNat)
    ∃ sPost,
      handleClaimEpoch ACC_MEM_LO s0 = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [ownerKey] claimIx = c' ∧
      payout.toNat = incPayoutNat (chkRecord c chkKey).epochScore.toNat
        (poolRecord c cfg.poolKey).epochMintCap.toNat (poolRecord c cfg.poolKey).totalScore.toNat ∧
      chkRecord c' chkKey = incClaimChk (chkRecord c chkKey) ∧
      poolRecord c' cfg.poolKey = incClaimPool (poolRecord c cfg.poolKey) payout ∧
      (Percolator.Verify.AbstractIncClaimLayout.splMintSupply c' cfg.mintKey).toNat =
        (Percolator.Verify.AbstractIncClaimLayout.splMintSupply c cfg.mintKey).toNat + payout.toNat ∧
      (splTokenAmount c' destTokKey).toNat = (splTokenAmount c destTokKey).toNat + payout.toNat ∧
      Percolator.Verify.AbstractIncClaimLayout.IncMintLive cfg c' ∧
      (∀ k, k ≠ cfg.poolKey → k ≠ chkKey → k ≠ cfg.mintKey → k ≠ destTokKey → c'.accts k = c.accts k) :=
  Percolator.Verify.AbstractIncClaimExists.inc_dispatch_claimEpoch_exists hWf hC hP hK hM hD hDist hSz hSlot hUncl
    hScPos hTotPos hCapPos hPayoutFit hCapOk hSupFit hDstFit

/-! ### Op 1 (`InitEpochPool`, register) -/

/-- Op 1 in the canonical forward form: the committed pool record is exactly `incInitPool` at the cap the
    handler derives from the config and the epoch. -/
theorem register_exact {cfg : IncCfg} {targetKey poolKey : Pubkey} {c : Chain}
    {epoch : UInt64} {pBump : UInt8} (h : InitPoolPre cfg targetKey poolKey c epoch pBump) :
    let metas := initPoolMetas cfg.cfgKey targetKey poolKey
    let ix := initPoolIx epoch
    let s0 := serializeTx c metas [] ix cfg.incProg
    ∃ sPost,
      handleInitEpochPool ACC_MEM_LO s0 = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [] sPost
      executeChainTxn c cfg.incProg IncentivesModule.dispatch metas [] ix = c' ∧
      Percolator.Verify.TypedIncSafetyDefs.IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey =
        incInitPool cfg.cfgKey targetKey epoch (UInt64.ofNat (initPoolCapNat cfg targetKey c epoch)) ∧
      (∀ k, k ≠ poolKey → c'.accts k = c.accts k) :=
  Percolator.Verify.AbstractIncInitPoolExists.inc_dispatch_initEpochPool_exists h

/-! ### Op 2 (`SubmitReceipt`) -/

/-- Op 2 in the canonical forward form (fresh checkpoint, `targetKind = 0`): the committed pool record is exactly
    `incSubmitPool` at the receipt's score delta, and the checkpoint fields the source pins are kept. -/
theorem submit_exact {cfg : IncCfg}
    {targetKey poolKey chkKey rcptKey ownerKey : Pubkey} {c : Chain}
    {tBump cBump : UInt8} {delta : UInt64}
    (h : SubmitPre cfg targetKey poolKey chkKey rcptKey ownerKey c tBump cBump delta) :
    let metas := submitMetas cfg.cfgKey targetKey poolKey chkKey rcptKey ownerKey
    let s0 := serializeTx c metas [ownerKey] (submitIx 0) cfg.incProg
    ∃ sPost,
      handleSubmitReceipt ACC_MEM_LO s0 = .ok () sPost ∧
      IncentivesModule.dispatch ACC_MEM_LO s0 = .ok () sPost ∧
      let c' := commitTx c metas [ownerKey] sPost
      Percolator.Verify.TypedIncSafetyDefs.IncPoolLive cfg poolKey c' ∧
      incPoolRecord c' poolKey = incSubmitPool (incPoolRecord c poolKey) delta ∧
      Percolator.Verify.TypedIncSafetyDefs.IncChkLive cfg chkKey ownerKey c' ∧
      (incChkRecord c' chkKey).lastEpoch = (incPoolRecord c poolKey).epoch ∧
      (incChkRecord c' chkKey).hasClaimed = 0 ∧
      (incChkRecord c' chkKey).epochScore = delta ∧
      (incChkRecord c' chkKey).target = targetKey ∧
      (∀ k, k ≠ poolKey → k ≠ chkKey → c'.accts k = c.accts k) :=
  Percolator.Verify.AbstractIncSubmitExists.inc_dispatch_submitReceipt_exists h

end Percolator.Verify.AbstractExactCompanionSpecInc
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractExactCompanionSpecInc."
