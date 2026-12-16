import Percolator.Verify.AbstractIncStepCfgTail

/-! # Incentives Safety Step for Op `8` (`VetoPendingActivation`) -/

namespace Percolator.Verify.AbstractIncStepOp8

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.AbstractIncentivesSpecs Percolator.Verify.AbstractGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.AbstractGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame
open Percolator.Verify.TypedIncCfgPrefix Percolator.Verify.AbstractIncStepCfgTail

private theorem slot_nonDup_size_of_false_frame {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {s1 : SvmState} {k : Nat}
    (hB : AgaveTxBounds c metas sg ix) (hk : k < metas.length)
    (hF : SymExec.SymFrame (fun _ => False) (serializeTx c metas sg ix pid) s1)
    (hMk : s1.readU8 (slotOf c metas sg k) = ABI.nonDupMarker)
    (hLen : s1.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) = IncentiveTarget.size) :
    ((txAccSpecs c metas sg)[k]'((txAccSpecs_length c metas sg).symm ▸ hk)).isDup = false ∧
    (c.acctOrEmpty (metas[k]'hk).key).data.size = 144 := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSp0 : (serializeTx c metas sg ix pid).stackSp = STACK_MEM_HI := rfl
  have hv := serializeTx_valid_input_of_bounds c metas sg ix pid hB
  have hkle : k ≤ (txAccSpecs c metas sg).length := by
    rw [txAccSpecs_length]
    omega
  have hLoK : ACC_MEM_LO.toNat ≤ (slotOf c metas sg k).toNat := by
    rw [hv.accPtr_toNat hkle]
    omega
  have hMkEq := hF.mem (slotOf c metas sg k) fun hb => hb.elim (by
    rw [hSp0]
    omega) False.elim
  have hndk := nonDup_of_mem_marker (pid := pid) hB hk (hMkEq.symm.trans hMk)
  have hInfoK := serializeTx_slot_info c metas sg ix pid hB hk hndk
  have hHiK : (slotOf c metas sg k).toNat + 88 + (c.acctOrEmpty (metas[k]'hk).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfoK.2.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hLK : (slotOf c metas sg k + ABI.accDataLenOffset).toNat = (slotOf c metas sg k).toNat + 80 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
  have hLenEq : s1.readU64 (slotOf c metas sg k + ABI.accDataLenOffset) =
      (serializeTx c metas sg ix pid).readU64 (slotOf c metas sg k + ABI.accDataLenOffset) :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hF.mem x fun hb => hb.elim (by
      unfold inSpan at hx
      rw [hSp0]
      omega) False.elim
  exact ⟨hndk, slot_size_of_read hB hk hndk (hLenEq.symm.trans hLen)⟩

theorem op8_vetoPending_safety_step {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hC : IncCfgLive cfg c) (hPS : IncPoolsSafe cfg c) (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleVetoPendingActivation ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    let c' := commitTx c metas sg sPost
    IncCfgLive cfg c' ∧
    splMintSupply c' cfg.mintKey = splMintSupply c cfg.mintKey ∧
    IncPoolsSafe cfg c' ∧
    (∀ k, livePoolMinted cfg c' k = livePoolMinted cfg c k) ∧
    (∀ k, (c.acctOrEmpty k).data.size = 160 ∨ (c'.acctOrEmpty k).data.size = 160 →
      (c'.acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
      (c'.acctOrEmpty k).data = (c.acctOrEmpty k).data) ∧
    IncPoolFrozen cfg c c' := by
  have hLo : 200 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 200 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleVetoPendingActivation checkRec checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  · rcases v with ⟨n0, a0, ix0, pid0⟩
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
    have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
    have h0lt : 0 < metas.length := by omega
    subst ha0
    have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
    have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + IncentiveConfig.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
    refine finish_cfg_tail_frame hC hPS hB h0lt hnd0 hSz0 hframe fun x hw => ?_
    rcases hw with (w | w) | w
    all_goals exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
  · rcases v with ⟨n0, a0, ix0, pid0⟩
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
    have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    subst ha0
    have ha1 : origProp = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
    subst ha1
    have ha2 : target = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
    subst ha2
    have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
    have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
    obtain ⟨hnd2, hSz2⟩ := slot_nonDup_size_of_false_frame hB h2lt hF₁ hreq_13 hreq_15
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
    have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + IncentiveConfig.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + IncentiveTarget.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have h' : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
      have : IncentiveTarget.size.toNat = 144 := rfl
      omega
    refine finish_cfg_tail_frame hC hPS hB h0lt hnd0 hSz0 hframe fun x hw => ?_
    have h144 : UInt64.ofNat (c.acctOrEmpty (metas[2]'h2lt).key).data.size = IncentiveTarget.size := by
      rw [hSz2]
      rfl
    rcases hw with (((((w | w) | w) | w) | w) | w)
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inr hSz2, h144.symm ▸ field_wspan_in_data hHi2 (by decide) w⟩
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inr hSz2, h144.symm ▸ field_wspan_in_data hHi2 (by decide) w⟩
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inr hSz2, h144.symm ▸ field_wspan_in_data hHi2 (by decide) w⟩
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inr hSz2, h144.symm ▸ field_wspan_in_data hHi2 (by decide) w⟩
    · exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
    · exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
  · rcases v with ⟨n0, a0, ix0, pid0⟩
    obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
    have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq (by decide)
    have h0lt : 0 < metas.length := by omega
    have h1lt : 1 < metas.length := by omega
    have h2lt : 2 < metas.length := by omega
    subst ha0
    have ha1 : origProp = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
    subst ha1
    have ha2 : target = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
    subst ha2
    have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
    have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
    obtain ⟨hnd2, hSz2⟩ := slot_nonDup_size_of_false_frame hB h2lt hF₁ hreq_13 hreq_15
    have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
    have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + IncentiveConfig.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hSz0 ▸ hInfo0.2.1
    have hHi2 : (slotOf c metas sg 2).toNat + 88 + IncentiveTarget.size.toNat +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
      have h' : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
          ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
      have : IncentiveTarget.size.toNat = 144 := rfl
      omega
    refine finish_cfg_tail_frame hC hPS hB h0lt hnd0 hSz0 hframe fun x hw => ?_
    have h144 : UInt64.ofNat (c.acctOrEmpty (metas[2]'h2lt).key).data.size = IncentiveTarget.size := by
      rw [hSz2]
      rfl
    rcases hw with (((w | w) | w) | w)
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inr hSz2, h144.symm ▸ field_wspan_in_data hHi2 (by decide) w⟩
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inr hSz2, h144.symm ▸ field_wspan_in_data hHi2 (by decide) w⟩
    · exact Or.inr ⟨2, h2lt, hnd2, Or.inr hSz2, h144.symm ▸ field_wspan_in_data hHi2 (by decide) w⟩
    · exact Or.inl (cfg_wspan_tail hHi0 (by decide) (by decide) w)
  · cases hOk

end Percolator.Verify.AbstractIncStepOp8

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncStepOp8."
