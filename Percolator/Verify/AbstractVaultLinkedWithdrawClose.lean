import Percolator.Verify.AbstractVaultLinkedWithdrawFull
import Percolator.Verify.AbstractVaultLinkedWithdrawPayList
import Percolator.Verify.AbstractVaultLinkedWithdrawCloseFrame
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 3 that burns the whole receipt (Issue #176, partial).

`vault_withdraw_linked_close`: when the burn equals the share balance of the receipt, the handler closes the
receipt (zeroes it, writes the closed magic, moves its lamports to the owner) before the Core CPI. The
pre-CPI commit is handled through `MidKeep` (lamport writes allowed) and the list-generic replay. The
export `WithdrawClose` gives the Core step, the closed magic of the receipt at the staged state and the share
frame of the CPI. Scope: eleven accounts (`hLen11`, no trailing market accounts).
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawClose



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
open Percolator.Verify.AbstractVaultLinkedWithdrawMid Percolator.Verify.AbstractVaultLinkedWithdrawMidRel
open Percolator.Verify.AbstractVaultLinkedWithdrawPayList Percolator.Verify.AbstractVaultLinkedWithdrawCloseFrame

/-- **Export bundle of the linked vault withdrawal that closes the receipt.** `staged` is the caller state
    the payment CPI starts from (the final state for a zero payout). It agrees with the entry state outside
    `WdDirty`, the vault and the receipt are writable accounts of the vault program of sizes 304 and 152, the
    receipt carries the closed magic at `staged`, the Core world moves by the exact step or not at all, and
    the share projection of the committed chain is that of the commit of `staged`. -/
def WithdrawClose (coreId vaultId : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (post : SvmState) (w : AbstractWorld) : Prop :=
  ∃ (staged : SvmState) (hLen : 3 ≤ metas.length),
    (∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false) ∧
    MidKeep c metas sg (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) staged ∧
    metaIsWritable metas (metas[0]'(by omega)).key = true ∧
    metaIsWritable metas (metas[1]'(by omega)).key = true ∧
    (c.acctOrEmpty (metas[0]'(by omega)).key).owner = vaultId ∧
    (c.acctOrEmpty (metas[1]'(by omega)).key).owner = vaultId ∧
    (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PvOff.size.toNat ∧
    (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat ∧
    staged.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) + PvRecOff.magic) =
      MAGIC_CLOSED ∧
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ (AbstractCoreStep w w' ∨ w' = w) ∧
      ∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg staged)

/-- **Linked vault withdrawal that closes the receipt, full export** (eleven accounts). -/
theorem vault_withdraw_linked_close {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hLen11 : metas.length = 11)
    (hFullBurn : byteArrayReadU64 ix 1 =
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat)
    (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    WithdrawClose coreId vaultId c metas sg ix post w := by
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
  have hZero : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) - byteArrayReadU64 ix 1 = 0 := by
    rw [hCur, ← hFullBurn]
    exact UInt64.sub_self _
  unfold hwB2 at hB2
  obtain ⟨_, uB2, hApp, hCpi⟩ := (bind_ok_iff ..).mp hB2
  rw [hZero] at hApp
  have hLen3 : 3 ≤ metas.length := by omega
  have hNd3 : ∀ k (hk : k < 3),
      ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false :=
    fun k hk => hNdAll k (by omega)
  have g0 := geo bounds (by omega : 0 < metas.length) (hNdAll 0 (by decide))
  have g1 := geo bounds (by omega : 1 < metas.length) (hNdAll 1 (by decide))
  have g2 := geo bounds (by omega : 2 < metas.length) (hNdAll 2 (by decide))
  have a12 := apart bounds (by omega : 1 < metas.length) (by omega : 2 < metas.length) (by decide)
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  rw [show (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PvOff.size.toNat from hSz0] at g0
  rw [show (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat from hSz1] at g1
  have c304 : PvOff.size.toNat = 304 := rfl
  have c152 : PvRecOff.size.toNat = 152 := rfl
  have rspan0 : SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) 240 := by
    refine ⟨?_, ?_⟩
    · omega
    · show (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 240 < 2 ^ 64
      omega
  have ospan0 : SpanValid (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) 88 := by
    refine ⟨?_, ?_⟩
    · omega
    · show (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2).toNat + 88 < 2 ^ 64
      omega
  have hDisj0 : spansDisjoint (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) 240
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2) 88 := by
    show (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat + 240 ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2).toNat ∨
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2).toNat + 88 ≤
        (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1).toNat
    omega
  have er' : a.receipt = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 := er
  have eo' : a.owner = accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2 := eo
  have rspan : SpanValid a.receipt 240 := er' ▸ rspan0
  have ospan : SpanValid a.owner 88 := eo' ▸ ospan0
  have hDisjRO : spansDisjoint a.receipt 240 a.owner 88 := er' ▸ eo' ▸ hDisj0
  have hFr1' : MemStackOr b.sPre uB1 (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 0)) PvOff.size x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)) PvRecOff.size x) := hFr1
  have hAppFr := close_frame rspan (by omega) hSpHi hApp
  have hClosed := (vault_apply_full_effect rspan ospan hDisjRO hApp).2.1
  rw [er', eo'] at hAppFr
  rw [er'] at hClosed
  have dp (p : Ptr) (hp : p.toNat + 88 < 2 ^ 64) : (AccountView.dataPtr p).toNat = p.toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by
      change p.toNat + 88 < 2 ^ 64
      omega)]
    rfl
  have lp (p : Ptr) (hp : p.toNat + 88 < 2 ^ 64) : (p + ABI.accLamportsOffset).toNat = p.toNat + 72 :=
    u64_add_toNat_noWrap (by
      change p.toNat + 72 < 2 ^ 64
      omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hKeep2 : MidKeep c metas sg s0 uB2 := fun x hx hD => by
    rw [keyOr (by omega : 0 < metas.length), keyOr (by omega : 1 < metas.length),
      show (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PvOff.size.toNat from hSz0,
      show (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat from hSz1] at hD
    unfold WdDirty at hD
    refine (hAppFr x fun h => ?_).trans (hFr1' x fun h => ?_)
    · rcases h with h | h | h | h
      · omega
      · unfold inSpan at h
        rw [dp _ (by omega), c152] at h
        omega
      · unfold inSpan at h
        rw [lp _ (by omega), h8] at h
        omega
      · unfold inSpan at h
        rw [lp _ (by omega), h8] at h
        omega
    · rcases h with h | h | h
      · omega
      · unfold inSpan at h
        rw [dp _ (by omega), c304] at h
        omega
      · unfold inSpan at h
        rw [dp _ (by omega), c152] at h
        omega
  obtain ⟨hAppPl, hAppSt⟩ := app_pl a.receipt a.owner _ _ uB1 () uB2 (by omega) hApp
  have hPriv2 : PrivCfg s0 uB2 := hPriv1.trans (applyWithdraw_priv hApp)
  have hTx2 : uB2.txDataAllocated = 0 := by
    obtain ⟨m0, q0, heq⟩ := hAppPl
    rw [heq]
    exact hTx1
  have hSp2 : 1265 ≤ uB2.stackSp.toNat ∧ uB2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have := hAppSt.1
    have := hAppSt.2
    omega
  have pack : ∀ (staged : SvmState) (w' : AbstractWorld), MemStackOr uB2 staged (fun _ => False) →
      AbsRel coreId (commitTx c metas sg post) w' → (AbstractCoreStep w w' ∨ w' = w) →
      (∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg staged)) →
      WithdrawClose coreId vaultId c metas sg ix post w := fun staged w' hF hR' hStp hSh => by
    unfold WithdrawClose
    refine ⟨staged, hLen3, hNd3, fun x hx hD => (hF x fun h => h.elim (fun lo => by omega) id).trans
      (hKeep2 x hx hD), hW0, hW1, hOwn0, hOwn1, hSz0, hSz1, ?_, w', hR', hStp, hSh⟩
    exact (hF.readU32_outside hR1Span (by decide) fun _ _ h => h).trans hClosed
  by_cases hp : payout > 0
  · rw [hwCpi_eq a payout mk 0 uB2 hp] at hCpi
    obtain ⟨_, tC, hCpiRun, hGate⟩ := (bind_ok_iff ..).mp hCpi
    have hPostEq : post = tC := by
      unfold hwGate pvRequireExitGate at hGate
      svm_symexec hGate
      exact hpost
    subst hPostEq
    obtain ⟨w', hR', hStep, hShare⟩ := withdraw_pay_list hR bounds hNeCore hNeSpl hNe22 hLen11 hCore10 hV hNdAll
      hW0 hW1 hOwn0 hOwn1 edx epfl eauth ed emt edv etp epr hKeep2 (hPriv2.1.trans rfl) (hPriv2.2.2.trans rfl)
      hPriv2.2.1 hTx2 hSp2.1 hSp2.2 hCpiRun
    exact pack _ w' (stk7_frame a uB2 ⟨by omega, hSp2.2⟩) hR' (Or.inl hStep) hShare
  · have hp0 : payout = 0 := UInt64.toNat_inj.mp (Nat.le_zero.mp (Nat.le_of_not_lt fun h =>
      hp (UInt64.lt_iff_toNat_lt.mpr h)))
    subst hp0
    have hPostEq : post = uB2 := by
      unfold hwCpi hwGate pvRequireExitGate at hCpi
      svm_symexec hCpi
      exact hpost
    subst hPostEq
    exact pack _ w (fun _ _ => rfl)
      (absRel_mid bounds hLen3 hNd3 hKeep2 hW0 hW1 hR hOwn0 hOwn1 hNeCore hNeSpl) (Or.inr rfl) fun _ _ => rfl

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawClose."
end Percolator.Verify.AbstractVaultLinkedWithdrawClose
