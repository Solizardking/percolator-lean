import Percolator.Verify.AbstractLinkedCpi7Finish
import Percolator.Verify.AbstractVaultLinkedWithdrawCallee
import Percolator.Verify.AbstractVaultLinkedWithdrawReplay
import Percolator.Verify.AbstractVaultLinkedWithdrawCommit
import Percolator.Verify.AbstractCoreStep
import Percolator.Verify.AbstractCoreShareFrameVault
import LeanSVM.Verify.Hygiene

/-!
`AbsRel`-level replay of a linked Core Op 7 `WithdrawCollateral` CPI under the clock-carrying callee
(Issue #176).

`linked_collateral_withdraw_full` takes the wire facts of one linked `sysInvokeSignedC` into Core, issued
under `linkedCoreClock coreId c`, from a caller whose pre-CPI writes stay in the data of its own slots 0 and
1, with the seven Core accounts at pairwise distinct outer slots `(j0, .., j6)` below 10 and the Core program
at any account `pp`. From `AbsRel coreId c w` alone it derives that the committed chain relates to a world
`w'` reached by the exact top-level `AbstractCoreStep` (`WithdrawCollateral`), and that every key outside the
DEX, portfolio, destination token and vault accounts equals the pre-CPI commit.

Scope. The CPI carries exactly seven accounts (no trailing market accounts), and the caller's pre-CPI
footprint is the data of slots 0 and 1 only (no lamport writes).
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawRefine

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticLinkedCommitOther Percolator.Verify.AbstractAuthenticLinkedMidInv
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractInsLinkedCpiRefine Percolator.Verify.AbstractLinkedCpi7Bridge
open Percolator.Verify.AbstractLinkedCpi7Replay Percolator.Verify.AbstractLinkedCpi7Other
open Percolator.Verify.AbstractLinkedCpi7Commit Percolator.Verify.AbstractLinkedCpi7Finish
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractVaultLinkedWithdrawCallee Percolator.Verify.AbstractVaultLinkedWithdrawReplay
open Percolator.Verify.AbstractVaultLinkedWithdrawCommit
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractCoreShareFrameVault

private theorem tok_of_dex {progId : Pubkey} {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta}
    {signers : List Pubkey} {ix : ByteArray} (hR : AbsRel progId c w) (b : Slots c metas signers ix progId)
    (hPre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (hAuth : Authorization b vaultSlots)
    (hVaultSpl : ∀ d, w.dex (b.key 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal) :
    b.key 6 = splTokenProgId := by
  have hDexW : w.dex (b.key 0) = some (dexOf (b.acct 0)) :=
    (hR.dexRel _ _).mpr ⟨b.acct 0, hPre.dexPresent, ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩, rfl⟩
  obtain ⟨vBal, hvBal⟩ := hVaultSpl _ hDexW
  have hvKey : b.key 5 = (dexOf (b.acct 0)).vaultPda :=
    hAuth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)
  rw [← hvKey] at hvBal
  obtain ⟨vA, hvLk, hvSpl, _⟩ := (hR.splRel _ _).mp hvBal
  have hEqV : b.acct 5 = vA := acctOrEmpty_eq_of_lookup hvLk
  exact hAuth.vaultOwner.symm.trans (hEqV ▸ hvSpl.1)

/-- **Linked Core `WithdrawCollateral` CPI under the clock-carrying callee as a top-level Core step over
    `AbsRel`**, for any slot order of the seven Core accounts and any invoked program account `pp`, with the
    companion share frame of the CPI: `sharesOf` of the committed chain is `sharesOf` of the pre-CPI commit
    whenever Core and the token programs are untracked. -/
theorem linked_collateral_withdraw_full {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {cpiStart u cpiEnd : SvmState}
    {call : CpiCallArgs} {pp : AccountView} {dp amt : Ptr} {j0 j1 j2 j3 j4 j5 j6 : Fin 10} {w : AbstractWorld}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hD : Distinct7 j0 j1 j2 j3 j4 j5 j6)
    (hPPMem : WireAuto.CpiBufAuto.inAccMem pp 88)
    (hPPKey : readPubkey cpiStart (AccountView.keyPtr pp) = coreId)
    (hFr : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix modId hCpi) cpiStart (fun x =>
      let specs := txAccSpecs c metas sg
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (specs[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (specs[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
    (hHi : cpiStart.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hDp : dp.toNat + 9 ≤ STACK_MEM_HI.toNat)
    (hWire : let specs := txAccSpecs c metas sg
      CpiInvokeSpec cpiStart u call pp ⟨dp, 9⟩
        [(accPtr ACC_MEM_LO specs j0.val, 1, 0), (accPtr ACC_MEM_LO specs j1.val, 1, 0),
         (accPtr ACC_MEM_LO specs j2.val, 0, 1), (accPtr ACC_MEM_LO specs j3.val, 1, 0),
         (accPtr ACC_MEM_LO specs j4.val, 0, 0), (accPtr ACC_MEM_LO specs j5.val, 1, 0),
         (accPtr ACC_MEM_LO specs j6.val, 0, 0)]
        [accPtr ACC_MEM_LO specs j0.val, accPtr ACC_MEM_LO specs j1.val, accPtr ACC_MEM_LO specs j2.val,
         accPtr ACC_MEM_LO specs j3.val, accPtr ACC_MEM_LO specs j4.val, accPtr ACC_MEM_LO specs j5.val,
         accPtr ACC_MEM_LO specs j6.val])
    (hUCpi : u.cpiHandler = linkedCoreClock coreId c)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes coreId]) (hUAlloc : u.txDataAllocated = 0)
    (hPriv : cpiStart.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).callerSlotPrivileges)
    (hOp : u.mem (call.inv u).dataPtr = IxOp.withdrawCollateral)
    (hAmt : memReadU64 u.mem ((call.inv u).dataPtr + 1) = amt)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd)
    (hR : AbsRel coreId c w) (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = modId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = modId)
    (hNeCore : modId ≠ coreId) (hNeSpl : modId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hVaultSpl : ∀ d, w.dex (metas[j0.val]'(by omega)).key = some d →
      ∃ vBal, w.splBalances d.vaultPda = some vBal) :
    let cMid := commitTx c metas sg cpiStart
    let c' := commitTx c metas sg cpiEnd
    let k (j : Fin 10) : Pubkey := (metas[j.val]'(by omega)).key
    ∃ w', AbsRel coreId c' w' ∧ AbstractCoreStep w w' ∧
      (∀ key, key ≠ k j0 → key ≠ k j1 → key ≠ k j3 → key ≠ k j5 → c'.accts key = cMid.accts key) ∧
      (∀ track, CoreSep coreId track → sharesOf track c' = sharesOf track cMid) := by
  intro cMid c' k
  have hRMid : AbsRel coreId cMid w := absRel_cMid bounds hLen hNd hW0 hW1 hFr hR hOwn0 hOwn1 hNeCore hNeSpl
  obtain ⟨hAgB, _, hRes, hLenI, hInfosEq, hWrIdx, cs, cs', _, hSpecsEq, hStateEq, hvCs, hOpCs, hDisp, hEndMem⟩ :=
    pgen7_replay (prog := coreDispatchClock c) bounds hLen hNd hW0 hW1 hD hPPMem hPPKey hFr hHi hDp hWire hUCpi
      hULk hUAlloc hOp hAmt hSys
  obtain ⟨cs2', hRun2, hMem2⟩ := replay_core_withdrawCollateral hStateEq
    (dispatch_withdrawCollateral (validInput_withChainClock hvCs) hOpCs hDisp)
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave coreId
  let cpiMetas : List TxAccMeta :=
    [⟨k j0, true⟩, ⟨k j1, true⟩, ⟨k j2, false⟩, ⟨k j3, true⟩, ⟨k j4, false⟩, ⟨k j5, true⟩, ⟨k j6, false⟩]
  have hAgEmpty : AgaveTxBounds cMid cpiMetas [k j2] ByteArray.empty :=
    ⟨hAgB.1, hAgB.2.1, Nat.lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) _) hAgB.2.2⟩
  have hEqOf (hL : Gen7Lens c metas sg hLen j0 j1 j2 j3 j4 j5 j6 cpiStart cs2') (key : Pubkey) :
      c'.accts key = (commitTx cMid cpiMetas [k j2] cs2').accts key :=
    pgen7_commit_eq bounds hLen hNd hW0 hW1 hD hFr hHi hWire hPriv hRes hLenI hInfosEq
      hWrIdx hSpecsEq hAgEmpty hMem2 hEndMem hL key
  obtain ⟨b, hAuth, -, -, -, -, hPre, ⟨hPost, -⟩, -⟩ :=
    handleWithdrawCollateral_complete hAgB hPol hNe22 hRun2
  obtain ⟨hEqA, hOth⟩ := gen7_finish (by decide) bounds hLen hNd hW0 hW1 hD hFr (Or.inr ⟨rfl, rfl⟩) b hPre
    hPost (tok_of_dex hRMid b hPre hAuth hVaultSpl) hEqOf
  obtain ⟨w', hR', hStep⟩ := compiled_op7_refines_abstract (metas := cpiMetas) hRMid hVaultSpl hAgB hPol
    hNe22 hRun2
  refine ⟨w', absRel_of_accts_eq hR' hEqA rfl, hStep, hOth, fun track hSep => ?_⟩
  have hSh : sharesOf track c' = sharesOf track (commitTx cMid cpiMetas [k j2] cs2') := by
    funext key
    unfold sharesOf
    rw [hEqA key]
  exact hSh.trans (postGen_sharesFrame hSep hPre hPost (tok_of_dex hRMid b hPre hAuth hVaultSpl))

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawRefine."
end Percolator.Verify.AbstractVaultLinkedWithdrawRefine
