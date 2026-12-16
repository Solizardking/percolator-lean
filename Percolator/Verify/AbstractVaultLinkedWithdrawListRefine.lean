import Percolator.Verify.AbstractVaultLinkedWithdrawLens
import Percolator.Verify.AbstractVaultLinkedWithdrawCallee
import Percolator.Verify.AbstractLinkedCpiListReplay
import Percolator.Verify.AbstractLinkedCpiListCommitEq
import Percolator.Verify.AbstractCoreStep
import Percolator.Verify.AbstractInsLinkedCpiRefine
import Percolator.Verify.AbstractCoreShareFrameVault
import LeanSVM.Verify.Hygiene

/-!
`AbsRel`-level replay of a linked Core Op 7 `WithdrawCollateral` CPI through the list-generic replay
(Issue #176).

`list_collateral_withdraw` is `AbstractVaultLinkedWithdrawRefine.linked_collateral_withdraw_full` with the
caller side stated as slot agreement instead of a data-only frame: the seven CPI accounts are any
non-duplicate outer slots that agree with the pre-CPI commit `cM` (`SlotAgree`), the outer data-length words
are kept (`LensKept`), and `AbsRel coreId cM w` is a premise. Nothing is assumed about which other bytes the
caller wrote before the CPI, so lamport writes on other accounts are allowed. The marshal replay is
`AbstractLinkedCpiListReplay.list_replay`, the commit equality `list_commit_eq`.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawListRefine

open LeanSVM LeanSVM.Verify LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractVaultSpecs Percolator.Verify.TypedVaultWire
open Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractInsLinkedCpiRefine Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractLinkedCoreClock
open Percolator.Verify.AbstractCoreShareFrame Percolator.Verify.AbstractCoreShareFrameVault
open Percolator.Verify.AbstractVaultLinkedWithdrawCallee Percolator.Verify.AbstractVaultLinkedWithdrawLens
open Percolator.Verify.AbstractLinkedCpiListPriv Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractLinkedCpiListWriteback Percolator.Verify.AbstractLinkedCpiListOuter
open Percolator.Verify.AbstractLinkedCpiListReplay Percolator.Verify.AbstractLinkedCpiListCommitEq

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

/-- The seven accounts of a Core vault-transfer CPI in Core order, with the Core privilege shape. -/
def acs7 (v0 v1 v2 v3 v4 v5 v6 : AccountView) (k0 k1 k2 k3 k4 k5 k6 : Pubkey) : List CpiAcc :=
  [⟨v0, k0, true, false⟩, ⟨v1, k1, true, false⟩, ⟨v2, k2, false, true⟩, ⟨v3, k3, true, false⟩,
   ⟨v4, k4, false, false⟩, ⟨v5, k5, true, false⟩, ⟨v6, k6, false, false⟩]

theorem list_collateral_withdraw {coreId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {s0 sP u cpiEnd : SvmState} {ixLen : UInt64} {call : CpiCallArgs} {pp : AccountView} {dp : Ptr}
    {v0 v1 v2 v3 v4 v5 v6 : AccountView} {k0 k1 k2 k3 k4 k5 k6 : Pubkey} {w : AbstractWorld}
    (hv : ValidSerializedInput s0 ACC_MEM_LO (txAccSpecs c metas sg) ixLen)
    (hLenS : LensKept c metas sg sP)
    (hSlots : OuterSlots c metas sg (acs7 v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6))
    (hAg : ∀ a ∈ acs7 v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6, SlotAgree (commitTx c metas sg sP) sP a.view a.key)
    (hKeys : ((acs7 v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6).map (·.key)).Nodup)
    (hWrOf : ∀ a ∈ acs7 v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6, ∀ pI : Ptr,
      cpiMetaAllowsWrite u.mem (call.inv u) (expectedCpiInfo sP pI a.view) = true →
      metaIsWritable metas a.key = true)
    (hProgWin : WireAuto.CpiBufAuto.inAccMem pp 88) (hProgKey : accKey sP pp = coreId)
    (hHi : sP.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hWire : CpiInvokeSpec sP u call pp ⟨dp, 9⟩ (entriesOf (acs7 v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6))
      (viewsOf (acs7 v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6)))
    (hUCpi : u.cpiHandler = linkedCoreClock coreId c)
    (hULk : u.linkedCalleeProgs = [pubkeyToBytes coreId]) (hUAlloc : u.txDataAllocated = 0)
    (hOp : u.mem (call.inv u).dataPtr = IxOp.withdrawCollateral)
    (hSys : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 cpiEnd)
    (hRMid : AbsRel coreId (commitTx c metas sg sP) w) (hNe22 : coreId ≠ splToken2022ProgId)
    (hVaultSpl : ∀ d, w.dex k0 = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal) :
    ∃ w', AbsRel coreId (commitTx c metas sg cpiEnd) w' ∧ AbstractCoreStep w w' ∧
      ∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg cpiEnd) = sharesOf track (commitTx c metas sg sP) := by
  let acs := acs7 v0 v1 v2 v3 v4 v5 v6 k0 k1 k2 k3 k4 k5 k6
  have hAL : acs.length = 7 := rfl
  obtain ⟨hAgB, hRes, hInfosEq, hWk, hSpecsEq, -, cs, cs', hM, hStateEq, hvCs, hDisp, hEndMem⟩ :=
    list_replay (prog := coreDispatchClock c) hAg hKeys hProgWin hProgKey hHi hWire hUCpi hULk hUAlloc hSys
  have hDLen : (call.inv u).dataLen = 9 := hWire.dataLen
  have hOpCs : cs.mem (afterAccsPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg sP) (metasOf acs)
      (signersOf acs)) + 8) = IxOp.withdrawCollateral := by
    have hIx0 := marshalCpiCalleeState_ix_byte hM (off := 0) (by
      rw [hDLen]
      decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0, hSpecsEq] at hIx0
    exact hIx0.trans hOp
  obtain ⟨t, hRun2, hMem2⟩ := replay_core_withdrawCollateral hStateEq
    (dispatch_withdrawCollateral (validInput_withChainClock hvCs) hOpCs hDisp)
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave coreId
  obtain ⟨b, hAuth, -, -, -, -, hPre, ⟨hPost, -⟩, -⟩ := handleWithdrawCollateral_complete hAgB hPol hNe22 hRun2
  have hTok := tok_of_dex hRMid b hPre hAuth hVaultSpl
  obtain ⟨w', hR', hStep⟩ :=
    compiled_op7_refines_abstract (metas := metasOf acs) hRMid hVaultSpl hAgB hPol hNe22 hRun2
  have hSpl := hPost.spl hTok
  obtain ⟨d', hd', -, hdSz', -⟩ := hPost.dexCommit
  obtain ⟨mPost, hmPost, -, hmPostS, -⟩ := hPost.stateCommit
  obtain ⟨s', hs', -, hsSz', -⟩ := hSpl.srcCommit
  obtain ⟨t', ht', -, htSz', -⟩ := hSpl.dstCommit
  have hGet (k : Nat) (hk : k < acs.length) := hAg _ (List.getElem_mem hk)
  have hStS := hmPostS.trans hPre.stSize
  have hLens : ∀ k (hk : k < acs.length), (acs[k]'hk).w = true →
      t.readU64 (accPtr ACC_MEM_LO (txAccSpecs (commitTx c metas sg sP) (metasOf acs) (signersOf acs)) k +
        ABI.accDataLenOffset) = lenAt sP (acs[k]'hk) ∧ lenAt sP (acs[k]'hk) ≤ MAX_ACCOUNT_DATA_LEN := by
    intro k hk hw
    match k, hk with
    | 0, hk => exact lens_of_sizes hKeys hk hw (hGet 0 hk) (by decide) hPre.dexSize hd' (hdSz'.trans hPre.dexSize)
    | 1, hk => exact lens_of_sizes hKeys hk hw (hGet 1 hk) (by decide) hPre.stSize hmPost hStS
    | 2, hk => cases hw
    | 3, hk => exact lens_of_sizes hKeys hk hw (hGet 3 hk) (by decide) hSpl.dstSize ht' htSz'
    | 4, hk => cases hw
    | 5, hk => exact lens_of_sizes hKeys hk hw (hGet 5 hk) (by decide) hSpl.srcSize hs' hsSz'
    | 6, hk => cases hw
    | k + 7, hk => exact absurd hk (by
        rw [hAL]
        omega)
  have hWrO : ∀ a ∈ acs, a.w = true → metaIsWritable metas a.key = true := by
    intro a ha hw
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
    have hVL : (viewsOf acs).length = acs.length := by simp [viewsOf]
    obtain ⟨pI, hEl⟩ := infosList_getElem sP call.infosPtr (viewsOf acs) k (hVL ▸ hk)
    have hIL : k < (call.inv u).infos.length := by
      rw [hInfosEq, infosList_length, hVL]
      exact hk
    have hWr := hWk k hk hIL
    have hEq : (call.inv u).infos[k]'hIL = expectedCpiInfo sP pI (acs[k]'hk).view := by
      simp only [hInfosEq]
      rw [hEl]
      simp [viewsOf]
    rw [hEq, hw] at hWr
    exact hWrOf _ ha pI hWr
  have hEnd : call.infosPtr.toNat + 56 * acs.length ≤ STACK_MEM_HI.toNat := by
    rw [hAL]
    have h := hWire.infosEnd
    rw [show (viewsOf acs).length = 7 from by simp [viewsOf, hAL]] at h
    exact h
  have hEqA (key : Pubkey) := list_commit_eq (coreId := coreId) hv hLenS hSlots hWrO hKeys
    (fun x hx => hWire.above x (Nat.le_trans hHi hx)) hRes hInfosEq hEnd hWk hSpecsEq hAgB hMem2 hEndMem hLens key
  refine ⟨w', absRel_of_accts_eq hR' hEqA rfl, hStep, fun track hSep => ?_⟩
  have hSh : sharesOf track (commitTx c metas sg cpiEnd) =
      sharesOf track (commitTx (commitTx c metas sg sP) (metasOf acs) (signersOf acs) t) := by
    funext key
    unfold sharesOf
    rw [hEqA key]
  exact hSh.trans (postGen_sharesFrame hSep hPre hPost hTok)

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawListRefine."
end Percolator.Verify.AbstractVaultLinkedWithdrawListRefine
