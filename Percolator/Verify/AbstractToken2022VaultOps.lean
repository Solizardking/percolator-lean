/-
  Percolator.Verify.AbstractToken2022VaultOps — Exact Token-2022 committed accounting for all 7
  compiled Core vault/market/reward transfer handlers (Ops 6, 7, 8, 9, 10, 17, 18).
-/
import Percolator.Verify.AbstractToken2022VaultBase
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractToken2022VaultOps
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.AgaveAuto TypedArrayAuto WireAuto.CpiBufAuto
open Percolator.Core.VaultOps Percolator.Verify.AbstractToken2022VaultCpi
open Percolator.Verify.AbstractToken2022VaultBase

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}

/-- Op 6 exact committed Token-2022 accounting. -/
theorem handleDepositCollateral_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (h : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 3 5 4 → CollateralPostGen splToken2022ProgId b 3 5 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleDepositCollateral at h
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at h
  obtain ⟨b, nd, h⟩ := peel_vault_prefix hB h
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aF, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a : StateSlot b 1 PortfolioHeader.size :=
    ⟨aF.present, Nat.le_trans (by decide) aF.fits,
      (portfolioLayout.frame_of_spanValid aF.span).hdr_spanValid, aF.writable⟩
  obtain ⟨_, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  have h := checkedAmount b (of_decide_eq_true len) (checkedTransfer vaultSlots h)
  svm_step_one h
  obtain ⟨⟨⟩, _, hXfer, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨_, _, fv, _, h⟩ :=
    fieldStep (nd 0) d h (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, fc, _, h⟩ :=
    fieldStep (nd 0) d h (fun v t => Dex.read_after_add_totalCapital (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, _, fp, _, h⟩ :=
    fieldStep (nd 1) a h (fun v t => PortfolioHeader.read_after_add_capital _ _ v _ t a.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
  exact ⟨b, nd, fun inputs => exact_tail nd inputs (unsigned_exact hp ne b nd inputs hXfer)
    ((writes_join (fv.trans_same fc) fp).weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, by simpa [or_comm] using hi, hn, hx⟩)
    (by decide) (by decide)⟩

set_option hygiene false in
local macro "mkt_vault_prefix" : tactic => `(tactic| (
  obtain ⟨b, nd, run⟩ := peel_vault_prefix hB run
  obtain ⟨len, run⟩ := SvmPeel.bind_require_ok run
  obtain ⟨_, wd, wa, run⟩ := vaultFlags b nd run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  obtain ⟨d, run⟩ := checkedStateSlot (nd 0) wd (by decide) run
  obtain ⟨a, run⟩ := checkedStateSlot (nd 1) wa (by decide) run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run))

set_option hygiene false in
local macro "mkt_deposit_body " mSpec:term ", " dSpec:term : tactic => `(tactic| (
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  mkt_vault_prefix
  have run := checkedTransfer vaultSlots run
  svm_step_one run
  obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
  have run := checkedAmount b (of_decide_eq_true len) run
  svm_step_one run
  obtain ⟨⟨⟩, _, hXfer, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, fm, _, run⟩ := fieldStep (nd 1) a run $mSpec
  obtain ⟨_, _, fd', _, run⟩ := fieldStep (nd 0) d run $dSpec
  obtain ⟨_, _, fv, _, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_add_vaultBalance (b.dataPtr 0) _ v _ t d.span)
  obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp run
  exact ⟨b, nd, fun inputs => exact_tail nd inputs (unsigned_exact hp ne b nd inputs hXfer)
    ((writes_join fm (fd'.trans_same fv)).weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, by simpa [or_comm] using hi, hn, hx⟩)
    (by decide) (by decide)⟩))

set_option hygiene false in
local macro "mkt_signed_finish " mSpec:term ", " dSpec:term : tactic => `(tactic| (
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges (b.sPreCpi hCpi) :=
    ⟨hp.toAgave, rfl, rfl, rfl, show 449 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  obtain ⟨_, _, fm, write, run⟩ := fieldStep (nd 1) a run $mSpec
  have signer := signer.sub write
  obtain ⟨_, _, fd', write, run⟩ := fieldStep (nd 0) d run $dSpec
  have signer := signer.sub write
  obtain ⟨_, _, fv, write, run⟩ := fieldStep (nd 0) d run
    (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  have signer := signer.sub write
  svm_peel_body run
  have pre : MemStackOr b.sPre _ (TxCommitFrame.dirtyData b [0, 1]) := fun x outside =>
    (((writes_join fm (fd'.trans_same fv)).weaken fun _ ⟨i, hi, hn, hx⟩ =>
      ⟨i, by simpa [or_comm] using hi, hn, hx⟩) x outside).trans (congrFun (b.sPreCpi_mem hCpi) x)
  exact ⟨b, nd, fun inputs => signed_exact hp ne b nd inputs (by decide) (by decide) signer pre run⟩))

set_option hygiene false in
local macro "mkt_withdraw_body " mSpec:term ", " dSpec:term : tactic => `(tactic| (
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  mkt_vault_prefix
  have run := checkedAmount b (of_decide_eq_true len) (checkedTransfer vaultSlots (checkedAuthority run))
  svm_step_one run
  obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
  mkt_signed_finish $mSpec, $dSpec))

/-- Op 8 exact committed Token-2022 accounting. -/
theorem handleDepositInsurance_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (run : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 3 5 4 → CollateralPostGen splToken2022ProgId b 3 5 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleDepositInsurance at run
  mkt_deposit_body (fun v t => Market.read_after_add_insurance (b.dataPtr 1) _ v _ t a.span),
    (fun v t => Dex.read_after_add_totalInsurance (b.dataPtr 0) _ v _ t d.span)

/-- Op 17 exact committed Token-2022 accounting. -/
theorem handleDepositBuffer_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (run : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 3 5 4 → CollateralPostGen splToken2022ProgId b 3 5 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleDepositBuffer at run
  mkt_deposit_body (fun v t => Market.read_after_add_buffer (b.dataPtr 1) _ v _ t a.span),
    (fun v t => Dex.read_after_add_totalBuffer (b.dataPtr 0) _ v _ t d.span)

/-- Op 9 exact committed Token-2022 accounting. -/
theorem handleWithdrawInsurance_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (run : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 5 3 4 → CollateralPostGen splToken2022ProgId b 5 3 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleWithdrawInsurance at run
  mkt_withdraw_body (fun v t => Market.read_after_sub_insurance (b.dataPtr 1) _ _ v _ t a.span),
    (fun v t => Dex.read_after_sub_totalInsurance (b.dataPtr 0) _ _ v _ t d.span)

/-- Op 18 exact committed Token-2022 accounting. -/
theorem handleWithdrawBuffer_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (run : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 5 3 4 → CollateralPostGen splToken2022ProgId b 5 3 4 (byteArrayReadU64 ix 1) post) := by
  unfold handleWithdrawBuffer at run
  mkt_withdraw_body (fun v t => Market.read_after_sub_buffer (b.dataPtr 1) _ _ v _ t a.span),
    (fun v t => Dex.read_after_sub_totalBuffer (b.dataPtr 0) _ _ v _ t d.span)

/-- Op 10 exact committed Token-2022 accounting. -/
theorem handleClaimReward_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (run : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 4 5 3 → CollateralPostGen splToken2022ProgId b 4 5 3
        (if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued
        else byteArrayReadU64 ix 1) post) := by
  unfold handleClaimReward at run
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  mkt_vault_prefix
  have run := SvmPeel.bind_loadU64_ok (checkedAuthority (checkedTransfer rewardSlots run))
  rw [amount_read b (of_decide_eq_true len)] at run
  svm_step_one run
  obtain ⟨_, run⟩ := SvmPeel.bind_require_ok run
  have hP1 : AccountView.dataPtr (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5,
      b.slotPtr 6, (⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩ : LeanSVM.ByteSlice),
      b.progIdPtr).2.fst = b.dataPtr 1 := rfl
  rw [hP1, readCpi Market.read b] at run
  mkt_signed_finish (fun v t => Market.read_after_sub_rewardAccrued (b.dataPtr 1) _ _ v _ t a.span),
    (fun v t => Dex.read_after_sub_totalRewards (b.dataPtr 0) _ _ v _ t d.span)

/-- Op 7 exact committed Token-2022 accounting after freshness and margin checks. -/
theorem handleWithdrawCollateral_token2022_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (h : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      (TokenInputs b 5 3 4 → CollateralPostGen splToken2022ProgId b 5 3 4 (byteArrayReadU64 ix 1) post) := by
  rcases (bind_ok_iff ..).mp h with ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, parsed, h⟩
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) hB rfl parsed
  obtain ⟨len, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, wd, wa, h⟩ := vaultFlags b nd h
  obtain ⟨d, h⟩ := checkedStateSlot (nd 0) wd (by decide) h
  obtain ⟨aF, h⟩ := checkedStateSlot (nd 1) wa (by decide) h
  let a : StateSlot b 1 PortfolioHeader.size :=
    ⟨aF.present, Nat.le_trans (by decide) aF.fits,
      (portfolioLayout.frame_of_spanValid aF.span).hdr_spanValid, aF.writable⟩
  obtain ⟨_, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨_, h⟩ := PeelFrameAuto.bind_requireKeyEq_ok h
  obtain ⟨fresh, prep, hSpLo, hSpHi, hCpiF, hCalF, hPrivF, h⟩ :=
    withdraw_fresh b (checkedAmount b (of_decide_eq_true len) (checkedTransfer vaultSlots h))
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges fresh :=
    ⟨hp.toAgave, hCpiF, hCalF, hPrivF, hSpLo, hSpHi⟩
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_capital_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, _, h⟩ := HandlerStepAuto.step_sub h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalLockedMm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, _, h⟩ := HandlerStepAuto.step_add h
  replace h := HandlerStepAuto.step_get (PortfolioHeader.get_totalIm_ok_iff (b.dataPtr 1)) h
  obtain ⟨_, h⟩ := SvmPeel.bind_require_ok h
  obtain ⟨_, sCap, hset, h⟩ := (bind_ok_iff ..).mp h
  have hpRun := PortfolioHeader.read_after_set_capital _ _ _ sCap a.span hset
  have fp : MemStackOr fresh sCap (TxCommitFrame.dirtyData b [1]) :=
    b.dirty_of_fieldWrite (nd 1) (by decide) a.span a.fits (by decide) hpRun.2
  have signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges sCap := (storeU64_ok_iff ..).mp hset ▸ signer
  obtain ⟨_, _, fd, w1, h⟩ :=
    fieldStep (nd 0) d h (fun v t => Dex.read_after_sub_totalCapital (b.dataPtr 0) _ _ v _ t d.span)
  obtain ⟨_, s4, fv, w2, h⟩ :=
    fieldStep (nd 0) d h (fun v t => Dex.read_after_sub_vaultBalance (b.dataPtr 0) _ _ v _ t d.span)
  svm_peel_body h
  have fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]) := fun x hnot =>
    (writes_join fp (fd.trans_same fv) x hnot).trans
      (prep x fun hOr => hOr.elim (hnot ∘ Or.inl) fun ⟨_, hi, _⟩ => by simp at hi)
  have pre : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [0, 1]) :=
    fw.weaken fun _ ⟨i, hi, hn, hx⟩ => ⟨i, by simpa [or_comm] using hi, hn, hx⟩
  exact ⟨b, nd, fun inputs => signed_exact hp ne b nd inputs (by decide) (by decide) ((signer.sub w1).sub w2) pre h⟩

/-- The checked word equations imply exact natural subtraction and addition in the committed database. -/
theorem CollateralPostGen.naturalAccounting {b : Slots c metas signers ix pid}
    {src dst mint : Fin 7} {amount : UInt64} {post : SvmState}
    (h : CollateralPostGen splToken2022ProgId b src dst mint amount post) :
    (∃ a, (commitTx c metas signers post).accts (b.key src) = some a ∧
      a.splAmount.toNat = (b.acct src).splAmount.toNat - amount.toNat) ∧
    (∃ a, (commitTx c metas signers post).accts (b.key dst) = some a ∧
      a.splAmount.toNat = (b.acct dst).splAmount.toNat + amount.toNat) := by
  obtain ⟨a, ha, _, _, _, _, _, _, funded, debit, _⟩ := h.srcCommit
  obtain ⟨d, hd, _, _, _, _, _, _, room, credit, _⟩ := h.dstCommit
  exact ⟨⟨a, ha, debit ▸ u64_sub_toNat_noWrap funded⟩, ⟨d, hd, credit ▸ u64_add_toNat_noWrap room⟩⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultOps."
end Percolator.Verify.AbstractToken2022VaultOps
