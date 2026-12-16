/-
  Percolator.Verify.AbstractOpenOwnerVaultOps — Per-operation non-2022 slot preservation
  lemmas for all seven Core vault operations (deposits, withdrawals, and reward claims).
-/
import Percolator.Verify.AbstractOpenOwnerVaultKeep
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerVaultOps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs Core.VaultOps AbstractCoreExactRules AbstractVaultSpecs
open AbstractOpenOwnerBase AbstractOpenOwnerVaultKeep

private def open_run_input {α : Type} {f : SolanaM α} {s t : SvmState} {a : α}
    (_run : f s = .ok a t) : SvmState := s

private theorem open_withdraw_fresh {c metas signers ix pid hCpi} {post : SvmState}
    (b : TxSlotBundle c metas signers ix pid 7) {tail : SolanaM Unit} {start count : Ptr}
    (vp : SpanValid (b.dataPtr 1) portfolioLayout.totalSize)
    (run : (do
      let slot ← Percolator.Core.Kernels.getClockSlot
      let ctx ← stackAlloc FreshCtx.size
      FreshCtx.set_progId ctx b.progIdPtr
      FreshCtx.set_mktArr ctx 0
      FreshCtx.set_nArr ctx 0
      FreshCtx.set_trailStart ctx start
      FreshCtx.set_trailCnt ctx count
      checkAllLegsFreshLoop (b.dataPtr 1) ctx slot 0 true
      tail) (b.sPreCpi hCpi) = .ok () post) :
    ∃ fresh, MemStackOr b.sPre fresh (fun _ => False) ∧ fresh.cpiHandler = hCpi ∧
      StackRoom fresh 449 ∧ tail fresh = .ok () post := by
  obtain ⟨slot, clk, clock, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, clockSp, clockHand, _, _⟩ := getClockSlot_full rfl ((kernel_getClock_iff ..).mp clock)
  subst slot
  obtain ⟨ctx, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨ctxEq, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain rfl : ctx = STACK_MEM_HI - 80 := by
    rw [ctxEq, clockSp]
    rfl
  iterate 5 svm_peel run
  obtain ⟨_, fresh, loop, next⟩ := (bind_ok_iff ..).mp run
  let input := open_run_input loop
  have room : StackRoom input 769 := by
    change 769 ≤ (STACK_MEM_HI - 80).toNat ∧ (STACK_MEM_HI - 80).toNat ≤ STACK_MEM_HI.toNat
    exact ⟨by decide, by decide⟩
  have frame := (AbstractTradeAndLiqSpecs.freshLoop_frame (portfolioLayout.frame_of_spanValid vp)
    _ _ 0 true (room.mono (by decide)) loop).1
  have setup : MemStackOr clk input (fun _ => False) := fun x outside => by
    have above : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt fun bad => outside (.inl bad)
    have keep (st : SvmState) (off v : Ptr) (bound : (STACK_MEM_HI - 80 + off).toNat + 8 ≤ STACK_MEM_HI.toNat) :=
      WireAuto.CpiBufAuto.stackOnly_preserves_accMem
        (WireAuto.CpiBufAuto.stackOnly_writeU64 (s := st) v bound) above
    dsimp only [input, open_run_input]
    simp (disch := decide) only [keep]
  have initial := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (k := 41) (by decide)
  exact ⟨fresh, ((AbstractTradeWire1.o13_clock initial clock).1.trans_same setup).trans_same
    (frame.toSymFrame.to_memStackOr room.2),
    ((TypedLiqMeta.mp_cafl (b.dataPtr 1) (STACK_MEM_HI - 80) (b.sPreCpi hCpi).slot true _ 0 rfl).cpiHandler loop).trans
      clockHand, frame.stack.room_after (need := 449) room, next⟩

set_option hygiene false in
local macro "open_deposit_keep_proof" i1:term "," i2:term "," i3:term "," o1:term "," o2:term "," o3:term : tactic =>
  `(tactic| (
    simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
    obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
    refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
    dsimp only at run
    svm_peel_body run
    obtain ⟨_, _, checked, run⟩ := (bind_ok_iff ..).mp run
    rw [open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) _ _ _ checked] at run
    svm_peel_body run
    exact open_deposit_add3_keep b nd $i1 $i2 $i3 (by decide) (by decide) (by decide) $o1 $o2 $o3
      (by decide) (by decide) (by decide) guard token run))

theorem open_depositInsurance_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b0.key 6 = splToken2022ProgId)
    (run : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleDepositInsurance at run
  open_deposit_keep_proof 1, 0, 0, Market.insuranceOff, Dex.totalInsuranceOff, Dex.vaultBalanceOff

theorem open_depositBuffer_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b0.key 6 = splToken2022ProgId)
    (run : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleDepositBuffer at run
  open_deposit_keep_proof 1, 0, 0, Market.bufferOff, Dex.totalBufferOff, Dex.vaultBalanceOff

theorem open_depositCollateral_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b0.key 6 = splToken2022ProgId)
    (run : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleDepositCollateral at run
  open_deposit_keep_proof 0, 0, 1, Dex.vaultBalanceOff, Dex.totalCapitalOff, PflOff.capital

set_option hygiene false in
local macro "open_mkt_withdraw_keep" o1:term "," o0:term : tactic => `(tactic| (
  simp only [VaultTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, _, zeroCheck, run⟩ := (bind_ok_iff ..).mp run
  rw [open_pubkeyIsZero_pure _ _ _ _ zeroCheck] at run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  obtain ⟨_, _, checked, run⟩ := (bind_ok_iff ..).mp run
  rw [open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) _ _ _ checked] at run
  svm_symexec run 5
  exact open_signed_sub3_keep b nd $o1 $o0 (by decide) (by decide) 5 4 3 5 guard token run))

theorem open_withdrawInsurance_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b0.key 6 = splToken2022ProgId)
    (run : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleWithdrawInsurance at run
  open_mkt_withdraw_keep Market.insuranceOff, Dex.totalInsuranceOff

theorem open_withdrawBuffer_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b0.key 6 = splToken2022ProgId)
    (run : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleWithdrawBuffer at run
  open_mkt_withdraw_keep Market.bufferOff, Dex.totalBufferOff

theorem open_claimReward_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b0.key 6 = splToken2022ProgId)
    (run : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleClaimReward at run
  simp only [RewardTransferAccs.unpack, unpack7, bind_assoc, pure_bind] at run
  obtain ⟨b, nd, run⟩ := open_vault_prefix b0.hB run
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, _, checked, run⟩ := (bind_ok_iff ..).mp run
  rw [open_vault_check_pure (b.dataPtr 0) (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 6) _ _ _ checked] at run
  svm_peel_body run
  obtain ⟨_, _, zeroCheck, run⟩ := (bind_ok_iff ..).mp run
  rw [open_pubkeyIsZero_pure _ _ _ _ zeroCheck] at run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_requireKeyEq_ok run
  svm_symexec run 3
  exact open_signed_sub3_keep b nd Market.rewardAccruedOff Dex.totalRewardsOff (by decide) (by decide)
    4 3 5 4 guard token run

theorem open_withdrawCollateral_keep {c metas signers ix pid hCpi t}
    (b0 : TxSlotBundle c metas signers ix pid 7)
    (pre : PreGen (svm_codec PortfolioHeader) b0 portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (guard : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi) (token : b0.key 6 = splToken2022ProgId)
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () t) :
    OpenVaultSlotKeep b0 t := by
  unfold handleWithdrawCollateral at run
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _⟩, _, parse, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, b, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, rfl, rfl⟩ :=
    parseStrict7Trail_bundle (s := serializeTxWithCpi c metas signers ix pid hCpi) (progId := pid) b0.hB rfl parse
  refine ⟨fun i => b.hNonDup i (nd i), ?_⟩
  dsimp only at run
  svm_peel_body run
  obtain ⟨_, _, checked, run⟩ := (bind_ok_iff ..).mp run
  rw [open_vault_check_pure (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) _ _ _ checked] at run
  svm_peel_body run
  have vp : SpanValid (b.dataPtr 1) portfolioLayout.totalSize := by
    have span := (b.slot_spanValid (nd 1)).1
    have size : (b.acct 1).data.size = portfolioLayout.totalSize.toNat := pre.stSize
    rwa [size] at span
  obtain ⟨fresh, prep, hand, room, run⟩ := open_withdraw_fresh b vp run
  svm_peel_body run
  have writes : MemStackOr fresh st_2 (TxCommitFrame.dirtyData b [0, 1]) :=
    hmem.weaken fun _ hit => hit.elim
      (fun h => h.elim
        (open_vault_dirty_wspan b (nd 1) (by simp) PortfolioHeader.capitalOff (by decide))
        (open_vault_dirty_wspan b (nd 0) (by simp) Dex.totalCapitalOff (by decide)))
      (open_vault_dirty_wspan b (nd 0) (by simp) Dex.vaultBalanceOff (by decide))
  have afterHand : st_2.cpiHandler = hCpi := by
    rw [hsub_5, hsub_3, hst]
    exact hand
  exact open_vault_signed_finish b nd (src := 5) (mint := 4) (dst := 3) (auth := 5)
    guard token ((prep.weaken fun _ bad => bad.elim).trans_same writes) afterHand hroom run

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerVaultOps."
end Percolator.Verify.AbstractOpenOwnerVaultOps
