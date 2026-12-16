import Percolator.Verify.AbstractVaultLinkedWithdrawPre
import Percolator.Verify.AbstractVaultLinkedWithdrawCpi
import Percolator.Verify.AbstractVaultLinkedWithdrawRefine
import Percolator.Verify.AbstractVaultLinkedDeposit
import LeanSVM.Verify.Hygiene

/-!
The paying branch of the compiled `PercolatorVault` Op 3 (Issue #176).

`withdraw_pay_branch` takes the state `uB2` after the receipt update of an eleven-account withdrawal, whose
writes so far stay in the vault and receipt data, and the successful `cpiVaultTransfer7` run from the staged
seven-account table `stk7 a uB2`. It derives the wire of the PDA-signed CPI, the Core program key at slot 10
from the untouched header, and applies `linked_collateral_withdraw_full`: the committed chain is reached by
the exact Core `WithdrawCollateral` step, and its share projection is that of the pre-CPI commit.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawPay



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


theorem withdraw_pay_branch {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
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
    (hFr2 : MemStackOr (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) uB2 (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
        ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x))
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
  have hFrS := hFr2.trans_same (hStkFr.weaken fun _ h => h.elim)
  have hPPKey : readPubkey (stk7 a uB2) (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 10)) =
      coreId := by
    have hHdr := linked_slot_header (coreId := coreId) (modId := vaultId) (hCpi := linkedCoreClock coreId c)
      bounds (by omega : 10 < metas.length) (hNdAll 10 (by decide))
    rw [← hCore10, hKey 10 (by decide), ← hHdr.1]
    have hb10 := hb 10 (by decide)
    have hb0 := hb 0 (by decide)
    have hb1 := hb 1 (by decide)
    dsimp only at hb10 hb0 hb1
    rw [hb10.2.2.1] at hb10
    rw [hb0.2.2.1] at hb0
    rw [hb1.2.2.1] at hb1
    have hK : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 10)).toNat =
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 10).toNat + 8 := u64_add_ofNat_toNat_noWrap (by
      change _ + 8 < 2 ^ 64
      omega)
    have hD (j : Nat) (hj : j < 11) (hbj : (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 < 2 ^ 64) :
        (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j)).toNat =
          (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by
        change _ + 88 < 2 ^ 64
        omega)]
      rfl
    have hd0 := slot_disj_other hv (by omega : 10 < (txAccSpecs c metas sg).length)
      (by omega : 0 < (txAccSpecs c metas sg).length) (by decide)
    have hd1 := slot_disj_other hv (by omega : 10 < (txAccSpecs c metas sg).length)
      (by omega : 1 < (txAccSpecs c metas sg).length) (by decide)
    have h32 : (32 : UInt64).toNat = 32 := rfl
    refine readPubkey_eq_of_memEqRange (by omega) fun x hx => hFrS x fun hSR => ?_
    unfold inSpan at hx
    rw [hK, h32] at hx
    rcases hSR with hLo | h0 | h1
    · omega
    · unfold inSpan at h0
      rw [hD 0 (by decide) (by omega)] at h0
      omega
    · unfold inSpan at h1
      rw [hD 1 (by decide) (by omega)] at h1
      omega
  have hDp : ((stk7 a uB2).stackSp - 1208 + 1120).toNat + 9 ≤ STACK_MEM_HI.toNat := by
    have hStH : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hS2 : ((stk7 a uB2).stackSp - 1208).toNat = (stk7 a uB2).stackSp.toNat - 1208 :=
      u64_sub_toNat_noWrap (by
        rw [hStkSp, hSub]
        change 1208 ≤ uB2.stackSp.toNat - 56
        omega)
    have hAdd : ((stk7 a uB2).stackSp - 1208 + 1120).toNat = ((stk7 a uB2).stackSp - 1208).toNat + 1120 :=
      u64_add_toNat_noWrap (by
        change ((stk7 a uB2).stackSp - 1208).toNat + 1120 < 2 ^ 64
        omega)
    omega
  obtain ⟨w', hR', hStep, -, hShare⟩ :=
    linked_collateral_withdraw_full (j0 := 4) (j1 := 5) (j2 := 6) (j3 := 3) (j4 := 7) (j5 := 8) (j6 := 9)
      bounds hLen hNd hW0 hW1 (by
        unfold Distinct7
        decide) (hMem 10 (by decide)) hPPKey hFrS hHiS hDp hWire
      (hWire.handler.trans hH) (uLk.trans hL)
      (uTx.trans hTx2) hP hOp hAmt hSys hR hOwn0 hOwn1 hNeCore hNeSpl hNe22
      ((hKey 4 (by decide)) ▸ lift_single_vault_spl hR hV)
  exact ⟨w', hR', hStep, hShare⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawPay."
end Percolator.Verify.AbstractVaultLinkedWithdrawPay
