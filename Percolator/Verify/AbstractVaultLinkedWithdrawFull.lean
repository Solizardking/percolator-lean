import Percolator.Verify.AbstractVaultLinkedWithdrawPre
import Percolator.Verify.AbstractVaultLinkedWithdrawPay
import Percolator.Verify.AbstractVaultLinkedDeposit
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 3 with its linked Core Op 7 CPI under the clock-carrying callee: the full
export behind `AbstractVaultLinkedWithdraw.vault_withdraw_linked_core_refines` and the share-side theorem
`AbstractVaultLinkedWithdrawShares.vault_withdraw_linked_shares` (Issue #176, partial).

Scope, as premises: eleven accounts (`hLen11`, no trailing market accounts) and a partial burn (`hPart`, the
receipt is not closed). See `AbstractVaultLinkedWithdraw` for what is not covered.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawFull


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
open Percolator.Verify.AbstractVaultLinkedWithdrawRefine Percolator.Verify.AbstractVaultLinkedWithdrawPay
open Percolator.Verify.AbstractCompShares Percolator.Verify.AbstractCoreShareFrame

/-- **Export bundle of the linked vault withdrawal.** `staged` is the caller state the payment CPI starts
    from (the final state for a zero payout) and `burn` the burned share count. Slots 0 to 9 are canonical,
    the vault and the receipt are writable accounts of sizes 304 and 152, the receipt is owned by the vault
    program and has the receipt magic at entry, memory above the stack changed only inside the vault and
    receipt data, the receipt share word at `staged` is the entry word minus `burn`, the queue word is the
    entry queue minus `burn` (truncated), the Core world moves by the exact step or not at all, and the share
    projection of the committed chain is that of the commit of `staged`. -/
def WithdrawFull (coreId vaultId : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (post : SvmState) (w : AbstractWorld) : Prop :=
  let s := serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)
  let rD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
  ∃ (hLen : 10 ≤ metas.length) (staged : SvmState) (burn : UInt64),
    (∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false) ∧
    metaIsWritable metas (metas[0]'(by omega)).key = true ∧
    metaIsWritable metas (metas[1]'(by omega)).key = true ∧
    (c.acctOrEmpty (metas[1]'(by omega)).key).owner = vaultId ∧
    MemStackOr s staged (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan rD ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) ∧
    (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PvOff.size.toNat ∧
    (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat ∧
    s.readU32 (rD + PvRecOff.magic) = MAGIC_PVREC ∧
    burn ≤ s.readU64 (rD + PvRecOff.shares) ∧
    staged.readU64 (rD + PvRecOff.shares) = s.readU64 (rD + PvRecOff.shares) - burn ∧
    (staged.readU64 (rD + PvRecOff.pendingWithdrawShares)).toNat =
      (s.readU64 (rD + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat ∧
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ (AbstractCoreStep w w' ∨ w' = w) ∧
      ∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg staged)

/-- **Linked vault withdrawal, full export** (eleven accounts, partial burn). -/
theorem vault_withdraw_linked_full {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hLen11 : metas.length = 11)
    (hPart : byteArrayReadU64 ix 1 ≠
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat)
    (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    WithdrawFull coreId vaultId c metas sg ix post w := by
  let s0 := serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)
  obtain ⟨b, a, payout, mk, nm, uB1, hnd, hW0b, hW1b, hBind, hOwn0, hOwn1, hSz0, hSz1, hR1Span, hMag, hPendB1, hFr1,
    hPriv1, hTx1,
    hSpLo, hSpHi, hFit, hBurnCur, hB2⟩ := wd_run_to_b1 (linked := [pubkeyToBytes coreId]) bounds hRun
  simp only [List.cons.injEq, and_true] at hBind
  obtain ⟨ev, er, eo, ed, edx, epfl, eauth, emt, edv, etp, epr⟩ := hBind
  have hLen : 10 ≤ metas.length := by omega
  have hSL : (txAccSpecs c metas sg).length = 11 := (txAccSpecs_length c metas sg).trans hLen11
  have hNdAll (k : Nat) (hk : k < 11) : ((txAccSpecs c metas sg)[k]'(by omega)).isDup = false :=
    b.hNonDup ⟨k, hk⟩ (hnd _)
  have hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false := fun j => hNdAll j.val (by omega)
  have hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true := hW0b.2
  have hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true := hW1b.2
  have hKey (j : Nat) (hj : j < 11) : metaKeyOrZero metas j = (metas[j]'(by omega)).key := by
    unfold metaKeyOrZero
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hNm : nm = 0 := UInt64.toNat_inj.mp (by
    change nm.toNat = 0
    omega)
  subst hNm
  have hCur : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) =
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat := by
    rw [hKey 1 (by decide)]
    exact AbstractVaultQueueNiFixture.tx_data_u64 (pid := vaultId) rfl bounds (by omega) (hNdAll 1 (by decide))
      (off := PvRecOff.shares.toNat) (by
        rw [show (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat from hSz1]
        decide)
  rw [← hCur] at hPart
  unfold hwB2 at hB2
  obtain ⟨_, uB2, hApp, hCpi⟩ := (bind_ok_iff ..).mp hB2
  have hrem : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) - byteArrayReadU64 ix 1 ≠ 0 := fun h0 => by
    have hsub := u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp hBurnCur)
    rw [h0] at hsub
    exact hPart (UInt64.toNat_inj.mp (by
      have hle := UInt64.le_iff_toNat_le.mp hBurnCur
      change (0 : Nat) = _ at hsub
      change (byteArrayReadU64 ix 1).toNat = (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares)).toNat
      omega))
  have hRecSp : SpanValid a.receipt.dataPtr PvRecOff.size := er ▸ hR1Span
  obtain ⟨hAppFr, hShW, hPdW⟩ := vault_apply_partial_effect hRecSp (by omega) hSpHi hrem hApp
  obtain ⟨hAppPl, hAppSt⟩ := app_pl a.receipt a.owner _ _ uB1 () uB2 (by omega) hApp
  have hPriv2 : PrivCfg s0 uB2 := hPriv1.trans (applyWithdraw_priv hApp)
  have hTx2 : uB2.txDataAllocated = 0 := by
    obtain ⟨m0, q0, heq⟩ := hAppPl
    rw [heq]
    exact hTx1
  have hSz0' : PvOff.size.toNat ≤ ((txAccSpecs c metas sg)[0]'(by omega)).dataLen.toNat := by
    rw [(txAccSpecs_nonDup_fields c metas sg (by omega) (hNdAll 0 (by decide))).2.2.2.2.2.2]
    exact Nat.le_of_eq (by
      rw [show (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PvOff.size.toNat from hSz0]
      rfl)
  have hSz1' : PvRecOff.size.toNat ≤ ((txAccSpecs c metas sg)[1]'(by omega)).dataLen.toNat := by
    rw [(txAccSpecs_nonDup_fields c metas sg (by omega) (hNdAll 1 (by decide))).2.2.2.2.2.2]
    exact Nat.le_of_eq (by
      rw [show (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat from hSz1]
      rfl)
  have hFr2 : MemStackOr s0 uB2 (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0))
        ((txAccSpecs c metas sg)[0]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1))
        ((txAccSpecs c metas sg)[1]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen x) :=
    (hFr1.trans_same ((er ▸ hAppFr).weaken fun x h => Or.inr (by
      have e : (b.dataPtr 1 + PvRecOff.shares).toNat = (b.dataPtr 1).toNat + PvRecOff.shares.toNat :=
        (hR1Span.field_noWrap (by decide : PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)).1
      have e72 : PvRecOff.shares.toNat = 72 := rfl
      change (b.dataPtr 1 + PvRecOff.shares).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1 + PvRecOff.shares).toNat + 64 at h
      change (b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1).toNat + 152
      omega))).weaken fun x hx => hx.imp
      (fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hSz0' _)⟩)
      (fun h => ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left hSz1' _)⟩)
  have hSp2 : 1265 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hAppSt.1
    have := hAppSt.2
    omega
  rw [er] at hPdW hShW
  have hPdW' : (uB2.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat =
      (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat - (byteArrayReadU64 ix 1).toNat := by
    rw [← hPendB1]
    exact hPdW
  have hShW' : uB2.readU64 (b.dataPtr 1 + PvRecOff.shares) =
      b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) - byteArrayReadU64 ix 1 := hShW
  have rd32 (p : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).readU32 p =
      b.sPre.readU32 p := rfl
  have rd64 (p : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).readU64 p =
      b.sPre.readU64 p := rfl
  have pack : ∀ (staged : SvmState) (w' : AbstractWorld), MemStackOr uB2 staged (fun _ => False) →
      AbsRel coreId (commitTx c metas sg post) w' → (AbstractCoreStep w w' ∨ w' = w) →
      (∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg staged)) →
      WithdrawFull coreId vaultId c metas sg ix post w := fun staged w' hF hR' hSt hSh => by
    unfold WithdrawFull
    refine ⟨hLen, staged, byteArrayReadU64 ix 1, hNd, hW0, hW1, hOwn1,
      hFr2.trans_same (hF.weaken fun _ h => h.elim), hSz0, hSz1, ?_, ?_, ?_, ?_, w', hR', hSt, hSh⟩
    · exact (rd32 _).trans hMag
    · exact (rd64 _).symm ▸ hBurnCur
    · exact ((AbstractVaultDustSettleGeom.keepWord hF hR1Span (by decide) fun _ _ _ h => h).trans hShW').trans
        (congrArg (· - byteArrayReadU64 ix 1) (rd64 _).symm)
    · exact ((congrArg UInt64.toNat (AbstractVaultDustSettleGeom.keepWord hF hR1Span (by decide)
        fun _ _ _ h => h)).trans hPdW').trans (congrArg (fun v : UInt64 => v.toNat - (byteArrayReadU64 ix 1).toNat)
        (rd64 _).symm)
  by_cases hp : payout > 0
  · rw [hwCpi_eq a payout mk 0 uB2 hp] at hCpi
    obtain ⟨_, tC, hCpiRun, hGate⟩ := (bind_ok_iff ..).mp hCpi
    have hPostEq : post = tC := by
      unfold hwGate pvRequireExitGate at hGate
      svm_symexec hGate
      exact hpost
    subst hPostEq
    obtain ⟨w', hR', hStep, hShare⟩ := withdraw_pay_branch hR bounds hNeCore hNeSpl hNe22 hLen11 hCore10 hV hNdAll
      hW0 hW1 hOwn0 hOwn1 edx epfl eauth ed emt edv etp epr hFr2 (hPriv2.1.trans rfl) (hPriv2.2.2.trans rfl) hPriv2.2.1
      hTx2 hSp2.1 hSp2.2 hCpiRun
    exact pack _ w' (stk7_frame a uB2 ⟨by omega, hSp2.2⟩) hR' (Or.inl hStep) hShare
  · have hp0 : payout = 0 := UInt64.toNat_inj.mp (Nat.le_zero.mp (Nat.le_of_not_lt fun h =>
      hp (UInt64.lt_iff_toNat_lt.mpr h)))
    subst hp0
    have hPostEq : post = uB2 := by
      unfold hwCpi hwGate pvRequireExitGate at hCpi
      svm_symexec hCpi
      exact hpost
    subst hPostEq
    exact pack _ w (fun _ _ => rfl) (absRel_cMid bounds hLen hNd hW0 hW1 hFr2 hR hOwn0 hOwn1 hNeCore hNeSpl)
      (Or.inr rfl) fun _ _ => rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawFull."
end Percolator.Verify.AbstractVaultLinkedWithdrawFull
