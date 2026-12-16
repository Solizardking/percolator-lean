import Percolator.Verify.AbstractVaultLinkedTakeoverLiqStep
import LeanSVM.Verify.Hygiene

/-!
The liquidation CPI of a compiled `PercolatorVault` Op 4 run refines an exact Core step (Issue #176).

`takeover_liq_cpi_refines`: for any successful compiled `handleVaultTakeoverLiquidate` run on the linked entry
state under the clock-carrying handler `linkedCoreClock coreId c`, with any number of trailing market
accounts, there is a state `s1` of the run, reached right after the Core `Liquidate` CPI, whose commit on
the outer transaction relates to a world `wMid` with `AbstractCore21Step dexKey w wMid`, and whose share
projection is the entry one. Every CPI wire fact is derived from the handler run.

Scope. This is the first of the two CPIs of the handler. The fee check, the optional Core `DepositCollateral`
sweep CPI, the takeover counter writes and the entry-cap check that follow `s1` are returned as runs, but
they are not related to `AbsRel` here, so this is not yet a statement about the transaction's final commit
and `PercolatorVault` Op 4 is not a step of any trace theorem.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverFirst

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCore21TierA Percolator.Verify.AbstractCore21ForeignFrame
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractLinkedCpiListSkel
open Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases Percolator.Verify.AbstractVaultLinkedTakeoverWire
open Percolator.Verify.AbstractVaultLinkedTakeoverMid Percolator.Verify.AbstractVaultLinkedTakeoverLiq
open Percolator.Verify.AbstractVaultLinkedTakeoverLiqStep

theorem takeover_liq_cpi_refines {coreId vaultId dexKey : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel coreId c w) (hB : AgaveTxBounds c metas sg ix)
    (hPres : WritablePresent c metas) (hMax : SizesOk c metas)
    (hCore11 : metaKeyOrZero metas 11 = coreId) (hVSpl : SingleDexHasVaultSpl coreId c dexKey)
    (hV0 : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 2))
    (hDisj : ForeignVaultDistinct coreId dexKey c (metaKeyOrZero metas 2))
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    let s := serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)
    let specs := txAccSpecs c metas sg
    ∃ (wMid : AbstractWorld) (mid gap preFee preRaw : Ptr) (postFee : UInt64) (s1 s2 s3 : SvmState),
      AbsRel coreId (commitTx c metas sg s1) wMid ∧ AbstractCore21Step dexKey w wMid ∧
      (∀ track, CoreSep coreId track → sharesOf track (commitTx c metas sg s1) = sharesOf track c) ∧
      Skel c metas sg s s1 ∧ s1.txDataAllocated = 0 ∧ s1.linkedCalleeProgs = [pubkeyToBytes coreId] ∧
      s1.cpiHandler = linkedCoreClock coreId c ∧ s1.callerSlotPrivileges = s.callerSlotPrivileges ∧
      pvCheckTakeoverFee (accPtr ACC_MEM_LO specs 5) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)) mid gap preFee
        preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ (accs7 : Ptr) (u2 : SvmState) (vk : Ptr) (bump : UInt8),
        takeoverSweepAccounts (accPtr ACC_MEM_LO specs 2) (accPtr ACC_MEM_LO specs 9) (accPtr ACC_MEM_LO specs 10)
          (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 7)
          (accPtr ACC_MEM_LO specs 8) s2 = .ok accs7 u2 ∧
        cpiVaultTransfer7 (accPtr ACC_MEM_LO specs 11) accs7 IxOp.depositCollateral (postFee - preFee) vk bump
          1 0 0 u2 = .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      finishBody (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 9) preFee postFee s3 = .ok () post := by
  intro s specs
  obtain ⟨n, mid, gap, preFee, preRaw, vk, accs, qty, count, trail, bump, postFee, s0, s1, s2, s3, u, call, dp,
    hLen, hNdAll, hAbove0, hHi0, hP0, hWire, hOp, hUCpi, hUA, _, _, hUL, hSys, _, hFee, hSweep, hFin⟩ :=
    takeover_liq_wire hB hRun
  obtain ⟨wMid, hRel, h21, hSh, sk1, hA1, hL1, hH1, hP1, _⟩ := takeover_liq_step hB hPres hMax hR hCore11 hVSpl hV0
    hDisj hLen hNdAll hAbove0 hHi0 hP0 hWire hOp hUCpi hUA hUL hSys
  exact ⟨wMid, mid, gap, preFee, preRaw, postFee, s1, s2, s3, hRel, h21, hSh, sk1, hA1, hL1, hH1, hP1, hFee,
    hSweep.imp (fun ⟨h, a, u2, r1, r2⟩ => ⟨h, a, u2, vk, bump, r1, r2⟩) id, hFin⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverFirst."
end Percolator.Verify.AbstractVaultLinkedTakeoverFirst
