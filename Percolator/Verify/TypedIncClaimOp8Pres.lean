import Percolator.Verify.TypedIncClaimCfgFrame

/-!
# Invariant Preservation for Op 8 (`VetoPendingActivation`)

Proves `op8_vetoPending_preserves_inv`: any successful compiled execution of
`handleVetoPendingActivation` writes only `cfg` offsets `≥ 160` (208B) and
(for `actionKind ∈ {0, 1}`) `target` (144B), preserving `IncPoolLedgerInv`.
-/

namespace Percolator.Verify.TypedIncClaimOp8Pres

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

private theorem veto_write_frame {s sPost : SvmState}
    (hLo : 145 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleVetoPendingActivation ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr propA tgtA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok propA s ∧
      AccountView.nextCursor propA s = .ok tgtA s ∧
      n ≥ 3 ∧ s.mem cfgA = ABI.nonDupMarker ∧
      s.readU64 (cfgA + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      (∀ (_hCfgHi : (AccountView.dataPtr cfgA).toNat + 208 < 2 ^ 64),
        (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ ((AccountView.dataPtr cfgA).toNat + 160 ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr cfgA).toNat + 208) →
          sPost.mem x = s.mem x) ∨
        ((ACC_MEM_LO.toNat ≤ tgtA.toNat → s.mem tgtA = ABI.nonDupMarker) ∧
         (ACC_MEM_LO.toNat ≤ tgtA.toNat → tgtA.toNat + 88 < 2 ^ 64 →
          s.readU64 (tgtA + ABI.accDataLenOffset) = IncentiveTarget.size) ∧
         ∀ (_hTgtHi : (AccountView.dataPtr tgtA).toNat + 144 < 2 ^ 64) (x : Ptr),
          ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ ((AccountView.dataPtr cfgA).toNat + 160 ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr cfgA).toNat + 208) →
          ¬ ((AccountView.dataPtr tgtA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr tgtA).toNat + 144) →
          sPost.mem x = s.mem x)) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleVetoPendingActivation GovernanceModule.checkRec
    GovernanceModule.checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec +split hOk
  rotate_left 3
  cases hOk
  · refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
      hreq, hreq_1, hreq_3, fun hCfgHi => Or.inl fun x hx hNC => hframe.mem x fun bad => ?_⟩
    rcases bad with low | ((w | w) | w)
    · omega
    all_goals exact wspan_sub hCfgHi (by decide) (by decide) (by decide) hNC w
  · have hS1 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s₁.mem x = s.mem x :=
      fun x hx => hF₁.mem x fun bad => bad.elim (by omega) False.elim
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
      hreq, hreq_1, hreq_3, fun hCfgHi => Or.inr ⟨fun hLoT => (hS1 target hLoT).symm.trans hreq_13,
      fun hLoT hHiT => ?_, fun hTgtHi x hx hNC hNT => hframe.mem x fun bad => ?_⟩⟩
    · have hLA : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 :=
        u64_add_toNat_noWrap (by
          have : ABI.accDataLenOffset.toNat = 80 := rfl
          omega)
      exact (readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hS1 x (by omega)).symm.trans hreq_15
    · rcases bad with low | (((((w | w) | w) | w) | w) | w)
      · omega
      iterate 4 exact wspan_sub0 hTgtHi (by decide) hNT w
      all_goals exact wspan_sub hCfgHi (by decide) (by decide) (by decide) hNC w
  · have hS1 : ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → s₁.mem x = s.mem x :=
      fun x hx => hF₁.mem x fun bad => bad.elim (by omega) False.elim
    refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, origProp, target, hparse, hcursor, hcursor_1,
      hreq, hreq_1, hreq_3, fun hCfgHi => Or.inr ⟨fun hLoT => (hS1 target hLoT).symm.trans hreq_13,
      fun hLoT hHiT => ?_, fun hTgtHi x hx hNC hNT => hframe.mem x fun bad => ?_⟩⟩
    · have hLA : (target + ABI.accDataLenOffset).toNat = target.toNat + 80 :=
        u64_add_toNat_noWrap (by
          have : ABI.accDataLenOffset.toNat = 80 := rfl
          omega)
      exact (readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hS1 x (by omega)).symm.trans hreq_15
    · rcases bad with low | (((w | w) | w) | w)
      · omega
      iterate 3 exact wspan_sub0 hTgtHi (by decide) hNT w
      exact wspan_sub hCfgHi (by decide) (by decide) (by decide) hNC w

theorem op8_vetoPending_preserves_inv {cfg : IncPoolCfg} {keys : List Pubkey} {cs : List Nat}
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix) (inv : IncPoolLedgerInv cfg keys cs c)
    (hOk : handleVetoPendingActivation ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    IncPoolLedgerInv cfg keys cs (commitTx c metas sg sPost) := by
  let s0 := serializeTx c metas sg ix cfg.incProg
  have hLo : 145 ≤ s0.stackSp.toNat := show 145 ≤ STACK_MEM_HI.toNat by decide
  have hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  obtain ⟨n, cfgA, ixS, pidPtr, propA, tgtA, hp, hC1, hC2, hnGe, hMk0, hL0, hBranch⟩ :=
    veto_write_frame hLo hHi hOk
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hp
  have hLen3 : 3 ≤ metas.length := by
    have h3 := UInt64.le_iff_toNat_le.mp hnGe
    rw [hn, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt hB.1 (by decide))] at h3
    exact h3
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  have ha0' : cfgA = incSlotOf c metas sg 0 := ha0
  subst ha0'
  have ha1 : propA = incSlotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hC1
  subst ha1
  have ha2 : tgtA = incSlotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hC2
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hMk0
  have hSz0 : (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 :=
    slot_sz_of_dataLen (pid := cfg.incProg) hB h0lt hnd0 hL0
  have hHi0 : (incSlotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 :=
    (serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0).2.1
  have hPD0 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 0) (by omega)
  rcases hBranch (by omega) with hFr0 | ⟨hMk2, hL2, hFr2⟩
  · refine inv_of_cfg160_and_dirty_slots hB inv h0lt hnd0 hSz0 (fun _ => False)
      (fun _ h => False.elim h) (fun x hx hNC _ => hFr0 x hx hNC)
  · have hLo2 : ACC_MEM_LO.toNat ≤ (incSlotOf c metas sg 2).toNat := by
      have hv := serializeTx_valid_input_of_bounds c metas sg ix cfg.incProg hB
      have hL := txAccSpecs_length c metas sg
      have hB2 := hv.accPtr_toNat (k := 2) (by omega)
      unfold incSlotOf
      rw [hB2]
      omega
    have hnd2 := nonDup_of_mem_marker hB h2lt (hMk2 hLo2)
    have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
    have hHi2 : (incSlotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
    have hSz2 : (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 144 :=
      slot_sz_of_dataLen (pid := cfg.incProg) hB h2lt hnd2 (hL2 hLo2 (by omega))
    have hPD2 := dataPtr_toNat_of_lt (a := incSlotOf c metas sg 2) (by omega)
    refine inv_of_cfg160_and_dirty_slots hB inv h0lt hnd0 hSz0 (fun m => m = 2)
      (fun m hm => by
        subst hm
        exact ⟨h2lt, hnd2, by omega, by omega, by omega⟩)
      (fun x hx hNC hND => hFr2 (by omega) x hx hNC (fun h => hND 2 h2lt rfl (hSz2.symm ▸ h)))

end Percolator.Verify.TypedIncClaimOp8Pres

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp8Pres."
