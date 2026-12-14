import Percolator.Verify.TypedIncClaimCfgFrame

/-!
# Invariant Preservation for Op 4 (`ApplyGovProposal`)

Proves `op4_applyGov_preserves_inv`: any successful compiled execution of
`handleApplyGovProposal` writes only `cfg` offsets `≥ 160` (208B), `applied` (80B), and
(for `actionKind ∈ {0, 1}`) `target` (144B), preserving `IncPoolLedgerInv cfg keys cs`.
-/

namespace Percolator.Verify.TypedIncClaimOp4Pres

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame

private theorem applyAddTarget_frame {cfg tgt : AccountView} {progId pData : Ptr}
    {cnt maxT nv actE propId : UInt64} {tk : UInt8} {sA sPost : SvmState}
    (hSpA : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : applyAddTarget cfg tgt progId pData cnt maxT nv actE propId tk sA = .ok () sPost) :
    sA.mem tgt = ABI.nonDupMarker ∧ sA.readU64 (tgt + ABI.accDataLenOffset) = IncentiveTarget.size ∧
    ∀ (_hCfgHi : (AccountView.dataPtr cfg).toNat + 208 < 2 ^ 64)
      (_hTgtHi : (AccountView.dataPtr tgt).toNat + 144 < 2 ^ 64) (x : Ptr),
      ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((AccountView.dataPtr cfg).toNat + 160 ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr cfg).toNat + 208) →
      ¬ ((AccountView.dataPtr tgt).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr tgt).toNat + 144) →
      sPost.mem x = sA.mem x := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold applyAddTarget GovernanceModule.checkSized AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  refine ⟨hreq, hreq_3, fun hCfgHi hTgtHi x hx hNC hNT => hframe.mem x fun bad => ?_⟩
  rcases bad with low | (((((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w) | w) | w)
  · omega
  iterate 10 exact wspan_sub0 hTgtHi (by decide) hNT w
  all_goals exact wspan_sub hCfgHi (by decide) (by decide) (by decide) hNC w

private theorem applySetWeight_frame {cfg tgt : AccountView} {progId pData : Ptr}
    {nv curE actE propId : UInt64} {gO : Bool} {sA sPost : SvmState}
    (hSpA : sA.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : applySetWeight cfg tgt progId pData nv curE actE propId gO sA = .ok () sPost) :
    sA.mem tgt = ABI.nonDupMarker ∧ sA.readU64 (tgt + ABI.accDataLenOffset) = IncentiveTarget.size ∧
    ∀ (_hCfgHi : (AccountView.dataPtr cfg).toNat + 208 < 2 ^ 64)
      (_hTgtHi : (AccountView.dataPtr tgt).toNat + 144 < 2 ^ 64) (x : Ptr),
      ACC_MEM_LO.toNat ≤ x.toNat →
      ¬ ((AccountView.dataPtr cfg).toNat + 160 ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr cfg).toNat + 208) →
      ¬ ((AccountView.dataPtr tgt).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr tgt).toNat + 144) →
      sPost.mem x = sA.mem x := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold applySetWeight promotable GovernanceModule.checkRec AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  refine ⟨hreq, hreq_2, fun hCfgHi hTgtHi x hx hNC hNT => hframe.mem x fun bad => ?_⟩
  rcases bad with low | ((((w | w) | w) | w) | w)
  · omega
  iterate 4 exact wspan_sub0 hTgtHi (by decide) hNT w
  exact wspan_sub hCfgHi (by decide) (by decide) (by decide) hNC w

private theorem applyGov_write_frame {s sPost : SvmState}
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleApplyGovProposal ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr propA appA tgtA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok propA s ∧
      AccountView.nextCursor propA s = .ok appA s ∧
      AccountView.nextCursor appA s = .ok tgtA s ∧
      n ≥ 4 ∧ s.mem cfgA = ABI.nonDupMarker ∧ s.mem appA = ABI.nonDupMarker ∧
      s.readU64 (cfgA + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (appA + ABI.accDataLenOffset) = AppliedProposal.size ∧
      (∀ (_hCfgHi : (AccountView.dataPtr cfgA).toNat + 208 < 2 ^ 64)
         (_hAppHi : (AccountView.dataPtr appA).toNat + 80 < 2 ^ 64),
        (∃ sA : SvmState,
          (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ ((AccountView.dataPtr appA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr appA).toNat + 80) →
            sA.mem x = s.mem x) ∧
          sA.mem tgtA = ABI.nonDupMarker ∧
          sA.readU64 (tgtA + ABI.accDataLenOffset) = IncentiveTarget.size ∧
          ∀ (_hTgtHi : (AccountView.dataPtr tgtA).toNat + 144 < 2 ^ 64) (x : Ptr),
            ACC_MEM_LO.toNat ≤ x.toNat →
            ¬ ((AccountView.dataPtr cfgA).toNat + 160 ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr cfgA).toNat + 208) →
            ¬ ((AccountView.dataPtr appA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr appA).toNat + 80) →
            ¬ ((AccountView.dataPtr tgtA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr tgtA).toNat + 144) →
            sPost.mem x = s.mem x) ∨
        (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
           ¬ ((AccountView.dataPtr cfgA).toNat + 160 ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr cfgA).toNat + 208) →
           ¬ ((AccountView.dataPtr appA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr appA).toNat + 80) →
           sPost.mem x = s.mem x)) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleApplyGovProposal applyDeadlineSlot promotable
    GovernanceModule.checkRec GovernanceModule.checkSized GovernanceModule.checkPdaKey
    AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  rotate_left 3
  cases hOk
  · obtain ⟨hMkT, hLT, hStep⟩ := applyAddTarget_frame (Nat.le_trans hstack.2 hHi) hOk
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      hreq, hreq_1, hreq_7, hreq_3, hreq_10, fun hCfgHi hAppHi => Or.inl ⟨_, ?_, hMkT, hLT, ?_⟩⟩
    · intro x hx hNA
      refine hframe.mem x fun bad => ?_
      rcases bad with low | ((((w | w) | w) | w) | w)
      · omega
      all_goals exact wspan_sub0 hAppHi (by decide) hNA w
    · intro hTgtHi x hx hNC hNA hNT
      refine (hStep hCfgHi hTgtHi x hx hNC hNT).trans (hframe.mem x fun bad => ?_)
      rcases bad with low | ((((w | w) | w) | w) | w)
      · omega
      all_goals exact wspan_sub0 hAppHi (by decide) hNA w
  · obtain ⟨hMkT, hLT, hStep⟩ := applySetWeight_frame (Nat.le_trans hstack.2 hHi) hOk
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      hreq, hreq_1, hreq_7, hreq_3, hreq_10, fun hCfgHi hAppHi => Or.inl ⟨_, ?_, hMkT, hLT, ?_⟩⟩
    · intro x hx hNA
      refine hframe.mem x fun bad => ?_
      rcases bad with low | ((((w | w) | w) | w) | w)
      · omega
      all_goals exact wspan_sub0 hAppHi (by decide) hNA w
    · intro hTgtHi x hx hNC hNA hNT
      refine (hStep hCfgHi hTgtHi x hx hNC hNT).trans (hframe.mem x fun bad => ?_)
      rcases bad with low | ((((w | w) | w) | w) | w)
      · omega
      all_goals exact wspan_sub0 hAppHi (by decide) hNA w
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2,
      hreq, hreq_1, hreq_7, hreq_3, hreq_10, fun hCfgHi hAppHi => Or.inr fun x hx hNC hNA => ?_⟩
    refine hframe.mem x fun bad => ?_
    rcases bad with low | ((((((((w | w) | w) | w) | w) | w) | w) | w) | w)
    · omega
    iterate 5 exact wspan_sub0 hAppHi (by decide) hNA w
    all_goals exact wspan_sub hCfgHi (by decide) (by decide) (by decide) hNC w

theorem op4_applyGov_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleApplyGovProposal ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 249 ≤ s0.stackSp.toNat := show 249 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨n, cfgA, ixS, pidPtr, propA, appA, tgtA, hp, hC1, hC2, hC3, hnGe, hMk0, hMk2, hL0, hL2, hBranch⟩ :=
    applyGov_write_frame hLo hHi hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
  have hLen4 : 4 ≤ metas.length := by
    have h4 := UInt64.le_iff_toNat_le.mp hnGe
    rw [hn, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h4
    exact h4
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have h3lt : 3 < metas.length := by omega
  have ha0' : cfgA = incSlotOf c metas sg 0 := ha0
  subst ha0'
  have ha1 : propA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hC1
  subst ha1
  have ha2 : appA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hC2
  subst ha2
  have ha3 : tgtA = incSlotOf c metas sg 3 := nextCursor_eq_slot hB h2lt hC3
  subst ha3
  have hnd0 := nonDup_of_mem_marker hB h0lt hMk0
  have hnd2 := nonDup_of_mem_marker hB h2lt hMk2
  have hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h0lt hnd0 hL0
  have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 80 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h2lt hnd2 hL2
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hHi0 : (incSlotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
  have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hPD0 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 0) (by omega)
  have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
  rcases hBranch (by omega) (by omega) with ⟨sA, hAFr, hMk3A, hL3A, hFr3⟩ | hFr2
  · have h3Ge : (AccountView.dataPtr (incSlotOf c metas sg 2)).toNat + 80 ≤ (incSlotOf c metas sg 3).toNat := by
      unfold AccountView.nextCursor at hC3
      simp only [bind, SolanaM.bind, pure, SolanaM.pure, rawLoadU8, rawLoadU64, SvmState.readU8,
        hMk2, beq_self_eq_true, ↓reduceIte, hL2, SvmStep.ok.injEq] at hC3
      have hStride : ((AppliedProposal.size + ABI.accStrideRoundAdd) &&& ABI.align8Mask).toNat = 10416 := by decide
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
      have hL := txAccSpecs_length c metas sg
      have hB2 := hv.accPtr_toNat (k := 2) (by omega)
      have hB3 := hv.accPtr_toNat (k := 3) (by omega)
      have hMo := accOffsetNat_mono (accs := txAccSpecs c metas sg) (i := 2) (j := 3) (by omega) (by omega)
      have hLe : (incSlotOf c metas sg 2).toNat ≤ (incSlotOf c metas sg 3).toNat := by
        unfold incSlotOf
        rw [hB2, hB3]
        omega
      have hEq3 := congrArg UInt64.toNat hC3.1.symm
      rw [UInt64.toNat_add, hStride] at hEq3
      omega
    have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := hInfo2.1
    have hMk3 : s0.mem (incSlotOf c metas sg 3) = ABI.nonDupMarker :=
      (hAFr (incSlotOf c metas sg 3) (by omega) (by omega)).symm.trans hMk3A
    have hnd3 := nonDup_of_mem_marker hB h3lt hMk3
    have hInfo3 := serializeTx_slot_info c metas sg ix cfg.incProg hB h3lt hnd3
    have hHi3 : (incSlotOf c metas sg 3).toNat + 88 + (c.acctOrEmpty (metas[3]'h3lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo3.2.1
    have hLA3 : (incSlotOf c metas sg 3 + ABI.accDataLenOffset).toNat = (incSlotOf c metas sg 3).toNat + 80 :=
      u64_add_toNat_noWrap (by
        have : ABI.accDataLenOffset.toNat = 80 := rfl
        omega)
    have hL3 : s0.readU64 (incSlotOf c metas sg 3 + ABI.accDataLenOffset) = IncentiveTarget.size := by
      have hEq := readU64_eq_of_memEqRange (a := incSlotOf c metas sg 3 + ABI.accDataLenOffset) (by omega)
        fun x ⟨hx1, hx2⟩ => hAFr x (by omega) (by omega)
      exact hEq.symm.trans hL3A
    have hSz3 : (c.acctOrEmpty (metas[3]'h3lt).key).data.size = 144 :=
      slot_sz_of_dataLen (pid := cfg.incProg) hB h3lt hnd3 hL3
    have hPD3 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 3) (by omega)
    refine inv_of_cfg160_and_dirty_slots hB inv h0lt hnd0 hSz0 (fun m => m = 2 ∨ m = 3)
      (fun m hm => by
        rcases hm with rfl | rfl
        · exact ⟨h2lt, hnd2, by omega, by omega, by omega⟩
        · exact ⟨h3lt, hnd3, by omega, by omega, by omega⟩)
      (fun x hx hNC hND => hFr3 (by omega) x hx hNC
        (fun h => hND 2 h2lt (Or.inl rfl) (hSz2.symm ▸ h))
        (fun h => hND 3 h3lt (Or.inr rfl) (hSz3.symm ▸ h)))
  · refine inv_of_cfg160_and_dirty_slots hB inv h0lt hnd0 hSz0 (fun m => m = 2)
      (fun m hm => by
        subst hm
        exact ⟨h2lt, hnd2, by omega, by omega, by omega⟩)
      (fun x hx hNC hND => hFr2 x hx hNC (fun h => hND 2 h2lt rfl (hSz2.symm ▸ h)))

end Percolator.Verify.TypedIncClaimOp4Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp4Pres."
