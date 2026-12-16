import Percolator.Verify.AbstractVaultLinkedWithdrawClose
import Percolator.Verify.AbstractVaultLinkedWithdrawPreMk
import Percolator.Verify.AbstractVaultLinkedWithdrawPayTrail
import LeanSVM.Verify.Hygiene

/-!
Compiled `PercolatorVault` Op 3 with its linked Core CPI, any account count and any burn (Issue #176).

`vault_withdraw_linked_trail`: the full export of a successful compiled `handleWithdrawVault` under the
clock-carrying callee, with no premise on the number of accounts. The payment CPI passes the seven Core
accounts and the trailing market accounts read-only (`withdraw_pay_trail`). `WithdrawTrail` gives the Core
step, the share frame of the CPI, and the receipt at the staged state: either the closed magic (the burn
equals the share balance) or the burned share and queue words.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawTrail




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
open Percolator.Verify.AbstractVaultLinkedWithdrawPreMk Percolator.Verify.AbstractVaultLinkedWithdrawPayTrail

/-- **Export bundle of the linked vault withdrawal.** `staged` is the caller state the payment CPI starts from
    (the final state for a zero payout) and `burn` is the share count read from the instruction. `staged`
    agrees with the entry
    state outside `WdDirty`, the vault and the receipt are writable accounts of the vault program of sizes 304
    and 152, the receipt has the receipt magic at entry, and at `staged` it either carries the closed magic or
    its share and queue words are the entry words minus `burn`. The Core world moves by the exact step or not
    at all, and the share projection of the committed chain is that of the commit of `staged`. -/
def WithdrawTrail (coreId vaultId : Pubkey) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (post : SvmState) (w : AbstractWorld) : Prop :=
  let s := serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)
  let burn := byteArrayReadU64 ix 1
  let rD := AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)
  ∃ (staged : SvmState) (hLen : 3 ≤ metas.length),
    (∀ k (hk : k < 3), ((txAccSpecs c metas sg)[k]'(txAccSpecs_length c metas sg ▸ (by omega))).isDup = false) ∧
    MidKeep c metas sg s staged ∧
    metaIsWritable metas (metas[0]'(by omega)).key = true ∧
    metaIsWritable metas (metas[1]'(by omega)).key = true ∧
    (c.acctOrEmpty (metas[0]'(by omega)).key).owner = vaultId ∧
    (c.acctOrEmpty (metas[1]'(by omega)).key).owner = vaultId ∧
    (c.acctOrEmpty (metas[0]'(by omega)).key).data.size = PvOff.size.toNat ∧
    (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat ∧
    s.readU32 (rD + PvRecOff.magic) = MAGIC_PVREC ∧ burn ≤ s.readU64 (rD + PvRecOff.shares) ∧
    (staged.readU32 (rD + PvRecOff.magic) = MAGIC_CLOSED ∨
      (staged.readU64 (rD + PvRecOff.shares) = s.readU64 (rD + PvRecOff.shares) - burn ∧
        (staged.readU64 (rD + PvRecOff.pendingWithdrawShares)).toNat =
          (s.readU64 (rD + PvRecOff.pendingWithdrawShares)).toNat - burn.toNat)) ∧
    ∃ w', AbsRel coreId (commitTx c metas sg post) w' ∧ (AbstractCoreStep w w' ∨ w' = w) ∧
      ∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg staged)

/-- **Linked vault withdrawal, full export for any account count and any burn.** -/
theorem vault_withdraw_linked_trail {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {post : SvmState} {w : AbstractWorld}
    (hR : AbsRel coreId c w) (bounds : AgaveTxBounds c metas sg ix)
    (hNeCore : vaultId ≠ coreId) (hNeSpl : vaultId ≠ splTokenProgId) (hNe22 : coreId ≠ splToken2022ProgId)
    (hCore10 : metaKeyOrZero metas 10 = coreId)
    (hV : SingleDexHasVaultSpl coreId c (metaKeyOrZero metas 4))
    (hRun : PercolatorVault.handleWithdrawVault ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)) = .ok () post) :
    WithdrawTrail coreId vaultId c metas sg ix post w := by
  let s0 := serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)
  obtain ⟨b, a, payout, mk, nm, uB1, hnd, hW0b, hW1b, hBind, hOwn0, hOwn1, hSz0, hSz1, hR1Span, hMag, hPendB1, hFr1,
    hPriv1, hTx1,
    hSpLo, hSpHi, hFit, hMk11, hBurnCur, hB2⟩ := wd_run_to_b1_mk (linked := [pubkeyToBytes coreId]) bounds hRun
  simp only [List.cons.injEq, and_true] at hBind
  obtain ⟨ev, er, eo, ed, edx, epfl, eauth, emt, edv, etp, epr⟩ := hBind
  have hLen : 11 ≤ metas.length := by omega
  have hSL : (txAccSpecs c metas sg).length = metas.length := txAccSpecs_length c metas sg
  have hNdAll (k : Nat) (hk : k < 11) : ((txAccSpecs c metas sg)[k]'(by omega)).isDup = false :=
    b.hNonDup ⟨k, hk⟩ (hnd _)
  have hW0 : metaIsWritable metas (metas[0]'(by omega)).key = true := hW0b.2
  have hW1 : metaIsWritable metas (metas[1]'(by omega)).key = true := hW1b.2
  have hKey (j : Nat) (hj : j < 11) : metaKeyOrZero metas j = (metas[j]'(by omega)).key := by
    unfold metaKeyOrZero
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have hCur : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) =
      byteArrayReadU64 (c.acctOrEmpty (metaKeyOrZero metas 1)).data PvRecOff.shares.toNat := by
    rw [hKey 1 (by decide)]
    exact AbstractVaultQueueNiFixture.tx_data_u64 (pid := vaultId) rfl bounds (by omega) (hNdAll 1 (by decide))
      (off := PvRecOff.shares.toNat) (by
        rw [show (c.acctOrEmpty (metas[1]'(by omega)).key).data.size = PvRecOff.size.toNat from hSz1]
        decide)
  unfold hwB2 at hB2
  obtain ⟨_, uB2, hApp, hCpi⟩ := (bind_ok_iff ..).mp hB2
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
  have hAppBoth : MemStackOr uB1 uB2 (fun x =>
        inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1)) PvRecOff.size x ∨
        inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 2 + ABI.accLamportsOffset) 8 x) ∧
      (uB2.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) + PvRecOff.magic) = MAGIC_CLOSED ∨
        (uB2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) + PvRecOff.shares) =
            b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) - byteArrayReadU64 ix 1 ∧
          (uB2.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 1) +
              PvRecOff.pendingWithdrawShares)).toNat =
            (b.sPre.readU64 (b.dataPtr 1 + PvRecOff.pendingWithdrawShares)).toNat -
              (byteArrayReadU64 ix 1).toNat)) := by
    by_cases hZ : b.sPre.readU64 (b.dataPtr 1 + PvRecOff.shares) - byteArrayReadU64 ix 1 = 0
    · rw [hZ] at hApp
      have hF := close_frame rspan (by omega) hSpHi hApp
      have hC := (vault_apply_full_effect rspan ospan hDisjRO hApp).2.1
      rw [er', eo'] at hF
      rw [er'] at hC
      exact ⟨hF, Or.inl hC⟩
    · have hRecSp : SpanValid a.receipt.dataPtr PvRecOff.size := by
        rw [er']
        exact hR1Span
      obtain ⟨hF, hSh, hPd⟩ := vault_apply_partial_effect hRecSp (by omega) hSpHi hZ hApp
      rw [er'] at hF hSh hPd
      refine ⟨hF.weaken fun x h => Or.inl ?_, Or.inr ⟨hSh, ?_⟩⟩
      · have e := (hR1Span.field_noWrap
          (by decide : PvRecOff.shares.toNat + (64 : UInt64).toNat ≤ PvRecOff.size.toNat)).1
        have e72 : PvRecOff.shares.toNat = 72 := rfl
        change (b.dataPtr 1 + PvRecOff.shares).toNat ≤ x.toNat ∧
          x.toNat < (b.dataPtr 1 + PvRecOff.shares).toNat + 64 at h
        change (b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1).toNat + 152
        omega
      · rw [← hPendB1]
        exact hPd
  obtain ⟨hAppFr, hRec⟩ := hAppBoth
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
  have rd32 (p : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).readU32 p =
      b.sPre.readU32 p := rfl
  have rd64 (p : Ptr) : (serializeLinkedCoreTx coreId c metas sg ix vaultId (linkedCoreClock coreId c)).readU64 p =
      b.sPre.readU64 p := rfl
  have pack : ∀ (staged : SvmState) (w' : AbstractWorld), MemStackOr uB2 staged (fun _ => False) →
      AbsRel coreId (commitTx c metas sg post) w' → (AbstractCoreStep w w' ∨ w' = w) →
      (∀ track, CoreSep coreId track →
        sharesOf track (commitTx c metas sg post) = sharesOf track (commitTx c metas sg staged)) →
      WithdrawTrail coreId vaultId c metas sg ix post w := fun staged w' hF hR' hStp hSh => by
    unfold WithdrawTrail
    refine ⟨staged, hLen3, hNd3,
      fun x hx hD => (hF x fun h => h.elim (fun lo => by omega) id).trans (hKeep2 x hx hD), hW0, hW1, hOwn0,
      hOwn1, hSz0, hSz1, (rd32 _).trans hMag, (rd64 _).symm ▸ hBurnCur, ?_, w', hR', hStp, hSh⟩
    rcases hRec with hC | ⟨hS, hPd⟩
    · exact Or.inl ((hF.readU32_outside hR1Span (by decide) fun _ _ h => h).trans hC)
    · exact Or.inr ⟨((AbstractVaultDustSettleGeom.keepWord hF hR1Span (by decide) fun _ _ _ h => h).trans
          hS).trans (congrArg (· - byteArrayReadU64 ix 1) (rd64 _).symm),
        ((congrArg UInt64.toNat (AbstractVaultDustSettleGeom.keepWord hF hR1Span (by decide)
          fun _ _ _ h => h)).trans hPd).trans (congrArg (fun v : UInt64 => v.toNat - (byteArrayReadU64 ix 1).toNat)
          (rd64 _).symm)⟩
  by_cases hp : payout > 0
  · rw [hwCpi_eq a payout mk nm uB2 hp] at hCpi
    obtain ⟨_, tC, hCpiRun, hGate⟩ := (bind_ok_iff ..).mp hCpi
    have hPostEq : post = tC := by
      unfold hwGate pvRequireExitGate at hGate
      svm_symexec hGate
      exact hpost
    subst hPostEq
    obtain ⟨w', hR', hStep, hShare⟩ := withdraw_pay_trail hR bounds hNeCore hNeSpl hNe22 hFit hCore10 hV hNdAll
      hW0 hW1 hOwn0 hOwn1 edx epfl eauth ed emt edv etp epr hKeep2 (hPriv2.1.trans rfl) (hPriv2.2.2.trans rfl)
      hPriv2.2.1 hTx2 hSp2.1 hSp2.2 hMk11 hCpiRun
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

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawTrail."
end Percolator.Verify.AbstractVaultLinkedWithdrawTrail
