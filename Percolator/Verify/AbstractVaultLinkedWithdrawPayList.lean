import Percolator.Verify.AbstractVaultLinkedWithdrawPay
import Percolator.Verify.AbstractVaultLinkedWithdrawMidRel
import Percolator.Verify.AbstractVaultLinkedWithdrawListRefine
import LeanSVM.Verify.Hygiene

/-!
The paying branch of the compiled `PercolatorVault` Op 3 with lamport writes allowed (Issue #176).

`withdraw_pay_list` is `AbstractVaultLinkedWithdrawPay.withdraw_pay_branch` with the data-only frame replaced
by `MidKeep`: before the CPI the handler may have written the data of the vault and the receipt and the
lamport words of the receipt and the owner (a full burn closes the receipt). The Core side goes through the
list-generic replay (`list_collateral_withdraw`).
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawPayList




open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.AgaveAuto LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractAuthenticCorePoolFrame Percolator.Verify.AbstractAuthenticCoreReplayPrims
open Percolator.Verify.AbstractVaultQueueCpiPriv Percolator.Verify.AbstractVaultQueueNiReadback
open Percolator.Verify.AbstractShareLedgerVaultWithdraw
open Percolator.Verify.AbstractAuthenticModuleSlotRead
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractInsLinkedCpiRefine Percolator.Verify.AbstractLinkedCpi7Bridge
open Percolator.Verify.AbstractLinkedCoreClock Percolator.Verify.AbstractVaultLinkedDepositTx
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultQueueLiveStagePriv
open Percolator.Verify.AbstractVaultLinkedWithdrawPre Percolator.Verify.AbstractVaultLinkedWithdrawCpi
open Percolator.Verify.AbstractVaultLinkedWithdrawRefine
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitPrims Percolator.Verify.AbstractLinkedCpiListSpec
open Percolator.Verify.AbstractVaultLinkedWithdrawMid Percolator.Verify.AbstractVaultLinkedWithdrawMidRel
open Percolator.Verify.AbstractVaultLinkedWithdrawLens Percolator.Verify.AbstractVaultLinkedWithdrawListRefine

theorem withdraw_pay_list {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {w : AbstractWorld} {a : Accs} {uB2 tC : SvmState}
    {payout mk : UInt64} {bump : UInt8}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hLen11 : metas.length = 11) (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hNdAll : ∀ (k : Nat) (hk : k < 11), ((txAccSpecs c metas sg)[k]'(by
      rw [txAccSpecs_length]
      omega)).isDup = false)
    (hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true)
    (hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true)
    (hOwn0 : (c.acctOrEmpty (metas[0]'(by omega)).key).owner = vaultId)
    (hOwn1 : (c.acctOrEmpty (metas[1]'(by omega)).key).owner = vaultId)
    (edx : a.dex = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)
    (epfl : a.vaultPfl = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)
    (eauth : a.vaultAuthPda = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6)
    (ed : a.destTok = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3)
    (emt : a.mint = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7)
    (edv : a.dexVault = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8)
    (etp : a.tokProg = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)
    (epr : a.percProg = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 10)
    (hKeep : MidKeep c metas sg
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) uB2)
    (hH : uB2.cpiHandler = linkedCoreClock coreId c) (hL : uB2.linkedCalleeProgs = [pubkeyToBytes coreId])
    (hP : uB2.callerSlotPrivileges =
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).callerSlotPrivileges)
    (hTx2 : uB2.txDataAllocated = 0) (hSpLo : 1265 ≤ uB2.stackSp.toNat)
    (hSpHi : uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpiRun : cpiVaultTransfer7 a.percProg (uB2.stackSp - 56) IxOp.withdrawCollateral payout
      (AccountView.keyPtr a.vault) bump 1 mk 0 (stk7 a uB2) = .ok () tC) :
    ∃ w', AbsRel coreId (commitTx c metas sg tC) w' ∧ AbstractCoreStep w w' ∧
      ∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg tC) = sharesOf track (commitTx c metas sg (stk7 a uB2)) := by
  have hLen : 10 ≤ metas.length := by omega
  have hSL : (txAccSpecs c metas sg).length = 11 := (txAccSpecs_length c metas sg).trans hLen11
  have hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false := fun j => hNdAll j.val (by omega)
  have hKey (j : Nat) (hj : j < 11) : metaKeyOrZero metas j = (metas[j]'(by omega)).key := by
    unfold metaKeyOrZero
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hSp2 : 1265 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat := ⟨hSpLo, hSpHi⟩
  have hRoom : StackRoom uB2 56 := ⟨by omega, hSp2.2⟩
  obtain ⟨t0, t1, t2, t3, t4, t5, t6⟩ := stk7_table a uB2 hRoom
  have hStkFr := stk7_frame a uB2 hRoom
  have hStkSp : (stk7 a uB2).stackSp = uB2.stackSp - 56 := rfl
  have hSub : (uB2.stackSp - 56).toNat = uB2.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by
    change 56 ≤ uB2.stackSp.toNat
    omega)
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId (linkedCoreClock coreId c)
    bounds
  have hb (k : Nat) (hk : k < 11) := nonDup_slot_bounds hv (by omega : k < (txAccSpecs c metas sg).length)
    (hNdAll k hk)
  have hMem (k : Nat) (hk : k < 11) :
      WireAuto.CpiBufAuto.inAccMem (accPtr ACC_MEM_LO (txAccSpecs c metas sg) k) 88 := by
    have hbk := hb k hk
    dsimp only at hbk
    rw [hbk.2.2.1] at hbk
    exact ⟨by omega, by omega⟩
  rw [edx] at t0
  rw [epfl] at t1
  rw [eauth] at t2
  rw [ed] at t3
  rw [emt] at t4
  rw [edv] at t5
  rw [etp] at t6
  have hHiS : (stk7 a uB2).stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    rw [hStkSp, hSub]
    omega
  obtain ⟨u, hWire, hSys, uTx, uLk, hOp, hAmt⟩ := withdraw_cpi_linked_spec (pp := a.percProg) (amount := payout)
    (s := stk7 a uB2) ⟨by
      rw [hStkSp, hSub]
      omega, hHiS⟩ (UInt64.lt_iff_toNat_lt.mpr (by
      rw [hStkSp, hSub]
      change 1208 < uB2.stackSp.toNat - 56
      omega)) (fun v hvm => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hvm
      rcases hvm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hMem 4 (by decide)
      · exact hMem 5 (by decide)
      · exact hMem 6 (by decide)
      · exact hMem 3 (by decide)
      · exact hMem 7 (by decide)
      · exact hMem 8 (by decide)
      · exact hMem 9 (by decide)) t0 t1 t2 t3 t4 t5 t6 hCpiRun
  rw [epr] at hWire
  have hLen3 : 3 ≤ metas.length := by omega
  have hNd3 : ∀ k (hk : k < 3),
      ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false :=
    fun k hk => hNdAll k (by omega)
  have hKeepS : MidKeep c metas sg
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) (stk7 a uB2) :=
    fun x hx hD => (hStkFr x fun h => h.elim (fun lo => by
      have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      omega) id).trans (hKeep x hx hD)
  have hAgJ (j : Nat) (hj : j < 11) (hj3 : 3 ≤ j) :=
    mid_slot_agree bounds hLen3 hNd3 hKeepS (j := j) (by omega) hj3 (hNdAll j hj)
  have hNeK (i j : Nat) (hi : i < 11) (hj : j < 11) (hne : i ≠ j) :
      (metas[i]'(by omega)).key ≠ (metas[j]'(by omega)).key :=
    txAccSpecs_nonDup_key_ne c metas sg (by omega) (by omega) hne (hNdAll i hi) (hNdAll j hj)
  have hPrivEq := hWire.privileges.trans hP
  refine list_collateral_withdraw (v0 := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)
    (v1 := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 5)
    (v2 := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 6) (v3 := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 3)
    (v4 := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 7) (v5 := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 8)
    (v6 := accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)
    (k0 := (metas[4]'(by omega)).key) (k1 := (metas[5]'(by omega)).key) (k2 := (metas[6]'(by omega)).key)
    (k3 := (metas[3]'(by omega)).key) (k4 := (metas[7]'(by omega)).key) (k5 := (metas[8]'(by omega)).key)
    (k6 := (metas[9]'(by omega)).key) hv (lensKept_of_mid bounds hLen3 hNd3 hKeepS) ?_ ?_ ?_ ?_
    (hMem 10 (by decide)) ((hAgJ 10 (by decide) (by decide)).keyEq.trans ((hKey 10 (by decide)).symm.trans hCore10))
    hHiS hWire (hWire.handler.trans hH) (uLk.trans hL) (uTx.trans hTx2) hOp hSys
    (absRel_mid bounds hLen3 hNd3 hKeepS hW0 hW1 hR hOwn0 hOwn1 hNeCore hNeSpl) hNe22
    ((hKey 4 (by decide)) ▸ lift_single_vault_spl hR hV)
  · intro x hx
    simp only [acs7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, by omega, hNdAll 4 (by decide), rfl, rfl⟩
    · exact ⟨5, by omega, hNdAll 5 (by decide), rfl, rfl⟩
    · exact ⟨6, by omega, hNdAll 6 (by decide), rfl, rfl⟩
    · exact ⟨3, by omega, hNdAll 3 (by decide), rfl, rfl⟩
    · exact ⟨7, by omega, hNdAll 7 (by decide), rfl, rfl⟩
    · exact ⟨8, by omega, hNdAll 8 (by decide), rfl, rfl⟩
    · exact ⟨9, by omega, hNdAll 9 (by decide), rfl, rfl⟩
  · intro x hx
    simp only [acs7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hAgJ 4 (by decide) (by decide)
    · exact hAgJ 5 (by decide) (by decide)
    · exact hAgJ 6 (by decide) (by decide)
    · exact hAgJ 3 (by decide) (by decide)
    · exact hAgJ 7 (by decide) (by decide)
    · exact hAgJ 8 (by decide) (by decide)
    · exact hAgJ 9 (by decide) (by decide)
  · simp only [acs7, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.nodup_nil, and_true]
    exact ⟨⟨hNeK 4 5 (by decide) (by decide) (by decide), hNeK 4 6 (by decide) (by decide) (by decide),
        hNeK 4 3 (by decide) (by decide) (by decide), hNeK 4 7 (by decide) (by decide) (by decide),
        hNeK 4 8 (by decide) (by decide) (by decide), hNeK 4 9 (by decide) (by decide) (by decide)⟩,
      ⟨hNeK 5 6 (by decide) (by decide) (by decide), hNeK 5 3 (by decide) (by decide) (by decide),
        hNeK 5 7 (by decide) (by decide) (by decide), hNeK 5 8 (by decide) (by decide) (by decide),
        hNeK 5 9 (by decide) (by decide) (by decide)⟩,
      ⟨hNeK 6 3 (by decide) (by decide) (by decide), hNeK 6 7 (by decide) (by decide) (by decide),
        hNeK 6 8 (by decide) (by decide) (by decide), hNeK 6 9 (by decide) (by decide) (by decide)⟩,
      ⟨hNeK 3 7 (by decide) (by decide) (by decide), hNeK 3 8 (by decide) (by decide) (by decide),
        hNeK 3 9 (by decide) (by decide) (by decide)⟩,
      ⟨hNeK 7 8 (by decide) (by decide) (by decide), hNeK 7 9 (by decide) (by decide) (by decide)⟩,
      hNeK 8 9 (by decide) (by decide) (by decide), not_false⟩

  · intro x hx pI hWr
    simp only [acs7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdAll 4 (by decide)) hPrivEq hWr
    · exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdAll 5 (by decide)) hPrivEq hWr
    · exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdAll 6 (by decide)) hPrivEq hWr
    · exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdAll 3 (by decide)) hPrivEq hWr
    · exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdAll 7 (by decide)) hPrivEq hWr
    · exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdAll 8 (by decide)) hPrivEq hWr
    · exact metaIsWritable_of_cpiMetaAllowsWrite bounds (by omega) (hNdAll 9 (by decide)) hPrivEq hWr

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawPayList."
end Percolator.Verify.AbstractVaultLinkedWithdrawPayList
