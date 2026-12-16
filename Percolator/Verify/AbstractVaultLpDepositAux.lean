import Percolator.Verify.AbstractVaultLpVaultLink
import Percolator.Verify.AbstractVaultDepositNavPost
import Percolator.Verify.AbstractVaultQueueLiveStagePriv

/-!
Pre-CPI stack, `cpiHandler`, layout, and frame helpers for compiled `handleDepositVault` under
`deferredCoreCpiHandler` (fixing Astra 6.3 Findings #1 and #3).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpDepositAux

open LeanSVM LeanSVM.Verify
open Percolator.PercolatorVault
open Percolator.Verify.AbstractVaultDeposit Percolator.Verify.AbstractExactVaultSpecFrame
open Percolator.Verify.AbstractVaultQueueNiWithdrawCfg

private theorem receiptBranch_cpi {vault receipt depositor : AccountView} {magic : UInt32}
    {s t : SvmState} (h : depositReceiptBranch vault receipt depositor magic s = .ok () t) :
    t.cpiHandler = s.cpiHandler :=
  (AbstractVaultQueueLiveStagePriv.depInit_priv (a := ⟨0, vault, receipt, depositor, 0, 0, 0, 0, 0, 0, 0,
    ⟨0, 0⟩, 0⟩) h).1

private theorem navCtx_cpi {nMkts mCtx : UInt64} {perc : AccountView} {s t : SvmState}
    (room : 24 ≤ s.stackSp.toNat)
    (h : Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx nMkts perc s = .ok mCtx t) :
    t.cpiHandler = s.cpiHandler := by
  unfold Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx
    Percolator.Verify.AbstractVaultAmmRewards.withNavCtx at h
  svm_symexec +split h
  all_goals first | exact room | simp_all only [writeU64_cpiHandler, SymExec.withStackSp]

/-- Receipt-only memory frame through the clock read and, once the market count is capped, stack
headroom, pre-NAV memory frame, and `cpiHandler` invariance through `pvCheckDepositSpotAligned`. -/
theorem deposit_aligned_stack_cpi {vault receipt depositor pfl perc : AccountView}
    {n nMkts mCtx slot nav : UInt64} {s ready sC sM pre navOut aligned : SvmState}
    (hSp : s.stackSp = STACK_MEM_HI)
    (hValid : SpanValid (AccountView.dataPtr receipt) PvRecOff.size)
    (hRec : depositReceiptBranch vault receipt depositor
      (s.readU32 (AccountView.dataPtr receipt + PvRecOff.magic)) s = .ok () ready)
    (hClk : PercolatorVault.getClockSlot ready = .ok slot sC)
    (hCnt : pvDepositMktCount vault.dataPtr pfl n sC = .ok nMkts sM)
    (hCtx : Percolator.Verify.AbstractVaultAmmRewards.pvNavCtx nMkts perc sM = .ok mCtx pre)
    (hNav : loadFreshPvNav vault.dataPtr pfl perc mCtx slot 1 pre = .ok (nav, nav) navOut)
    (hSpot : pvCheckDepositSpotAligned vault.dataPtr pfl perc mCtx false navOut = .ok () aligned) :
    MemStackOr s sC (inSpan (AccountView.dataPtr receipt) PvRecOff.size) ∧
    (nMkts.toNat ≤ 8 → MemStackOr s pre (inSpan (AccountView.dataPtr receipt) PvRecOff.size) ∧
      192 ≤ pre.stackSp.toNat ∧ pre.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      1272 ≤ aligned.stackSp.toNat ∧ aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      aligned.cpiHandler = s.cpiHandler) := by
  have hHiTot : 3640 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨rF, rS⟩ := receipt_frame hValid hRec
  have rSp := rS.1
  have rHi := rS.2
  rw [hSp] at rSp rHi
  obtain ⟨cF, cS⟩ := clock_frame (by omega) hClk
  have cSp := cS.1
  have cHi := cS.2
  refine ⟨(rF.trans_false_right cF).to_memStackOr (hSp ▸ Nat.le_refl _), fun hCount => ?_⟩
  cases count_pure vault.dataPtr pfl n sC nMkts sM hCnt
  obtain ⟨xF, xS, xAddr, xSp, _, xCount⟩ := context_frame (by omega) hCtx
  have xSpLe := xS.1
  have xHi := xS.2
  obtain ⟨nF, nS⟩ := nav_frame (by omega) hNav
  have nSp := nS.1
  have nHi := nS.2
  have navCount : navOut.readU64 (mCtx + 16) = nMkts :=
    (frame_false_u64 nF (by
      rw [xSp]
      u64_arith) (by u64_arith)).trans xCount
  have aS := (spot_frame (by
    rw [navCount]
    omega) hSpot).2
  rw [navCount] at aS
  have aSp := aS.1
  have aHi := aS.2
  exact ⟨((rF.trans_false_right cF).trans_false_right xF).to_memStackOr (hSp ▸ Nat.le_refl _),
    by omega, by omega, by omega, by omega,
    (spotAligned_cpi (by omega) hSpot).trans ((loadFreshPvNav_cpi hNav).trans ((navCtx_cpi (by omega) hCtx).trans
      ((getClockSlot_cpi (by omega) hClk).trans (receiptBranch_cpi hRec))))⟩

/-- Stack headroom and `cpiHandler` invariance through `mulDiv64` and `pvApplyDepositReceipt`. -/
theorem deposit_post_stack_cpi {rData vData : Ptr} {existing : Bool}
    {amt totSh nav mint slot newTot : UInt64} {aligned sPre sPost : SvmState}
    (hLo : 1272 ≤ aligned.stackSp.toNat) (hHi : aligned.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMul : Math.mulDiv64 amt totSh nav aligned = .ok mint sPre)
    (hApp : pvApplyDepositReceipt rData vData existing slot amt mint newTot sPre = .ok () sPost) :
    1264 ≤ sPost.stackSp.toNat ∧ sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
    sPost.cpiHandler = aligned.cpiHandler := by
  have hAppSp : sPost.stackSp = sPre.stackSp := by
    unfold pvApplyDepositReceipt accruePvReceipt at hApp
    svm_symexec +split hApp
    all_goals simp_all only [writeU64_stackSp]
  have hSub : (aligned.stackSp - 8).toNat = aligned.stackSp.toNat - 8 :=
    u64_sub_toNat_noWrap (by change 8 ≤ aligned.stackSp.toNat
                             omega)
  refine ⟨?_, ?_, (AbstractVaultQueueLiveStagePriv.depApply_priv hApp).1.trans
    ((LinkedCpiAuto.SwapCpiFree.mulDiv64 _ _ _).preserves_cfg hMul).1⟩
  all_goals
    rw [hAppSp]
    rcases (Math.mulDiv64_ok_spec _ _ _ _ _ _ (by omega) hMul).2.2.1 with h | h
    all_goals
      rw [h]
      omega

/-- Derive `DepositReadLayout` directly from a canonical 10-slot bundle. -/
theorem deposit_read_layout_of_bundle {vaultProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (b : TxSlotBundle c metas sg ix vaultProgId 10) (hNd : ∀ i : Fin 10, b.nonDup i = true) :
    DepositReadLayout (serializeTxWithCpi c metas sg ix vaultProgId hCpi)
      (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 5) := by
  have within (i : Fin 10) (sz : UInt64) (fit : sz.toNat ≤ ABI.maxPermittedDataIncrease.toNat) :
      FrameAuto.WithinSlot b i (b.dataPtr i.val) sz :=
    FrameAuto.slot_data_span (hNd i) (Nat.le_trans fit (Nat.le_add_left _ _))
  have v := within 0 PvOff.size (by decide)
  have r := within 1 PvRecOff.size (by decide)
  have p := within 5 PflOff.size (by decide)
  exact ⟨FrameAuto.slot_spanValid r (hNd 1), FrameAuto.slot_spanValid v (hNd 0),
    FrameAuto.slot_spanValid p (hNd 5), FrameAuto.slots_disjoint r v (by decide) (hNd 1) (hNd 0),
    FrameAuto.slots_disjoint r p (by decide) (hNd 1) (hNd 5),
    FrameAuto.slots_disjoint v p (by decide) (hNd 0) (hNd 5),
    (FrameAuto.slot_spanValid v (hNd 0)).1, (FrameAuto.slot_spanValid p (hNd 5)).1,
    (by decide : 512 ≤ STACK_MEM_HI.toNat)⟩

#print axioms deposit_aligned_stack_cpi
#print axioms deposit_post_stack_cpi
#print axioms deposit_read_layout_of_bundle

end Percolator.Verify.AbstractVaultLpDepositAux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpDepositAux."
