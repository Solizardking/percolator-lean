import Percolator.Verify.TypedIncClaimOp2Bridge

/-!
# Symbolic Write Frame for Op 2 (`SubmitReceipt`)

Provides `submitReceipt_write_frame`: exact write footprint and post-state
`EpochPool` / `ReceiptCheckpoint` updates for compiled `handleSubmitReceipt`.
-/

namespace Percolator.Verify.TypedIncClaimOp2Aux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimLayout Percolator.Verify.TypedIncClaimFrame
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedIncClaimOp5Pres
open Percolator.Verify.TypedIncClaimOp4Aux Percolator.Verify.TypedIncClaimCfgFrame
open Percolator.Verify.TypedIncClaimOp2Bridge

private theorem nonDup_of_req {a : AccountView} {err : UInt64} {s : SvmState}
    (h : AccountView.requireNonDup a err s = .ok () s) : s.mem a = ABI.nonDupMarker := by
  unfold AccountView.requireNonDup at h
  svm_symexec h
  exact hreq

theorem submitReceipt_write_frame {s sPost : SvmState}
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : handleSubmitReceipt ACC_MEM_LO s = .ok () sPost) :
    ∃ n cfgA ixS pidPtr tgtA poolA chkA recA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok tgtA s ∧
      AccountView.nextCursor tgtA s = .ok poolA s ∧
      AccountView.nextCursor poolA s = .ok chkA s ∧
      AccountView.nextCursor chkA s = .ok recA s ∧
      n ≥ 6 ∧
      s.mem cfgA = ABI.nonDupMarker ∧ s.mem tgtA = ABI.nonDupMarker ∧
      s.mem poolA = ABI.nonDupMarker ∧ s.mem chkA = ABI.nonDupMarker ∧
      s.readU8 (poolA + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (chkA + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr poolA) = readPubkey s pidPtr ∧
      readPubkey s (AccountView.ownerPtr chkA) = readPubkey s pidPtr ∧
      s.readU64 (cfgA + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (tgtA + ABI.accDataLenOffset) = IncentiveTarget.size ∧
      s.readU64 (poolA + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU64 (chkA + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).magic = INC_POOL_MAGIC ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).cfg = readPubkey s (AccountView.keyPtr cfgA) ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).target = readPubkey s (AccountView.keyPtr tgtA) ∧
      s.slot.toNat < claimOpenSlotNat
        (IncentiveConfig.read s (AccountView.dataPtr cfgA)).genesisSlot.toNat
        (IncentiveConfig.read s (AccountView.dataPtr cfgA)).epochLenSlots.toNat
        (EpochPool.read s (AccountView.dataPtr poolA)).epoch.toNat ∧
      ((ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).magic ≠ 0 →
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).magic = INC_CHK_MAGIC ∧
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).cfg = readPubkey s (AccountView.keyPtr cfgA) ∧
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).target = readPubkey s (AccountView.keyPtr tgtA) ∧
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).lastEpoch.toNat ≤
          (EpochPool.read s (AccountView.dataPtr poolA)).epoch.toNat ∧
        ((ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).lastEpoch =
          (EpochPool.read s (AccountView.dataPtr poolA)).epoch →
          (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).hasClaimed = 0)) ∧
      ∀ (_hPoolHi : (AccountView.dataPtr poolA).toNat + 104 < 2 ^ 64)
        (_hChkHi : (AccountView.dataPtr chkA).toNat + 160 < 2 ^ 64),
        (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
          ¬ ((AccountView.dataPtr chkA).toNat ≤ x.toNat ∧ x.toNat < (AccountView.dataPtr chkA).toNat + 160) →
          ¬ ((AccountView.dataPtr poolA).toNat + EpochPool.totalScoreOff.toNat ≤ x.toNat ∧
              x.toNat < (AccountView.dataPtr poolA).toNat + EpochPool.totalScoreOff.toNat + 8) →
          sPost.mem x = s.mem x) ∧
        (SpanValid (AccountView.dataPtr poolA) EpochPool.size →
         SpanValid (AccountView.dataPtr chkA) ReceiptCheckpoint.size →
         spansDisjoint (AccountView.dataPtr chkA) ReceiptCheckpoint.size (AccountView.dataPtr poolA) EpochPool.size →
         AboveStack (AccountView.keyPtr cfgA) 32 →
         spansDisjoint (AccountView.dataPtr chkA) ReceiptCheckpoint.size (AccountView.keyPtr cfgA) 32 →
         AboveStack (AccountView.keyPtr tgtA) 32 →
         spansDisjoint (AccountView.dataPtr chkA) ReceiptCheckpoint.size (AccountView.keyPtr tgtA) 32 →
          (EpochPool.read s (AccountView.dataPtr poolA)).totalScore.toNat ≤
            (EpochPool.read sPost (AccountView.dataPtr poolA)).totalScore.toNat ∧
          (ReceiptCheckpoint.read sPost (AccountView.dataPtr chkA)).magic = INC_CHK_MAGIC ∧
          (ReceiptCheckpoint.read sPost (AccountView.dataPtr chkA)).hasClaimed = 0 ∧
          (ReceiptCheckpoint.read sPost (AccountView.dataPtr chkA)).cfg = readPubkey s (AccountView.keyPtr cfgA) ∧
          (ReceiptCheckpoint.read sPost (AccountView.dataPtr chkA)).target = readPubkey s (AccountView.keyPtr tgtA) ∧
          (ReceiptCheckpoint.read sPost (AccountView.dataPtr chkA)).lastEpoch =
            (EpochPool.read s (AccountView.dataPtr poolA)).epoch ∧
          (ReceiptCheckpoint.read sPost (AccountView.dataPtr chkA)).epochScore.toNat =
            (if (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).magic = 0 ∨
                (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).lastEpoch <
                  (EpochPool.read s (AccountView.dataPtr poolA)).epoch
             then 0 else (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).epochScore.toNat) +
            ((EpochPool.read sPost (AccountView.dataPtr poolA)).totalScore.toNat -
              (EpochPool.read s (AccountView.dataPtr poolA)).totalScore.toNat)) := by
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold handleSubmitReceipt claimOpenSlot GovernanceModule.checkRec GovernanceModule.checkSized
    GovernanceModule.checkPdaKey at hOk
  simp only [bind_assoc, pure_bind] at hOk
  svm_symexec hOk
  simp only [hF₂.slotEq, hF₁.slotEq] at *
  have hEarly := UInt64.lt_iff_toNat_lt.mp hreq_26
  rw [MathAuto.toNat_add_eq hadd_2, MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_add_eq hadd,
    MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat] at hEarly
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hreq_20,
    nonDup_of_req hrequireNonDup, nonDup_of_req hrequireNonDup_1,
    nonDup_of_req hrequireNonDup_2, nonDup_of_req hrequireNonDup_3,
    hreq_13, hreq_10, hreq_7, hreq_11, hreq_2, hreq_5, hreq_8, hreq_12,
    hreq_9, hkey_1, hkey_2, hEarly, fun hNz => ?_, fun hPoolHi hChkHi => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨hSC, -⟩, hST⟩ := hreq_19.resolve_left hNz
    obtain ⟨hMag, hLe⟩ := hreq_27.resolve_left hNz
    refine ⟨hMag, hSC, hST, UInt64.le_iff_toNat_le.mp hLe, fun hEq => ?_⟩
    rcases hreq_29 with (h0 | hLt) | hCl
    · exact absurd h0 hNz
    · exact absurd (congrArg UInt64.toNat hEq) (Nat.ne_of_lt (UInt64.lt_iff_toNat_lt.mp hLt))
    · exact hCl
  · intro x hx hNC hNP
    refine hframe.mem x fun bad => ?_
    rcases bad with low | (((((((((w | w) | w) | w) | w) | w) | w) | w) | w) | w)
    · omega
    iterate 9 exact wspan_sub0 hChkHi (by decide) hNC w
    exact wspan_sub (lo := EpochPool.totalScoreOff.toNat) (hi := EpochPool.totalScoreOff.toNat + 8)
      hPoolHi (Nat.le_refl _) (Nat.le_refl _) (by decide) hNP w
  · intro validPool validChk disjChkPool aboveCfg disjCfg aboveTgt disjTgt
    have hNewTotW : (EpochPool.read sPost (AccountView.dataPtr pool)).totalScore =
        (EpochPool.read s (AccountView.dataPtr pool)).totalScore + delta := by
      svm_struct_update
    have hNewTot : (EpochPool.read sPost (AccountView.dataPtr pool)).totalScore.toNat =
        (EpochPool.read s (AccountView.dataPtr pool)).totalScore.toNat + delta.toNat := by
      rw [hNewTotW]
      exact MathAuto.toNat_add_eq hadd_4
    have hMagP : (ReceiptCheckpoint.read sPost (AccountView.dataPtr chk)).magic = INC_CHK_MAGIC := by
      svm_struct_update
    have hClP : (ReceiptCheckpoint.read sPost (AccountView.dataPtr chk)).hasClaimed = 0 := by
      svm_struct_update
    have hEpP : (ReceiptCheckpoint.read sPost (AccountView.dataPtr chk)).lastEpoch =
        (EpochPool.read s (AccountView.dataPtr pool)).epoch := by
      svm_struct_update
    have hScP : (ReceiptCheckpoint.read sPost (AccountView.dataPtr chk)).epochScore.toNat =
        (if (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).magic = 0 ∨
            (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).lastEpoch <
              (EpochPool.read s (AccountView.dataPtr pool)).epoch
         then 0 else (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).epochScore.toNat) +
        ((EpochPool.read sPost (AccountView.dataPtr pool)).totalScore.toNat -
          (EpochPool.read s (AccountView.dataPtr pool)).totalScore.toNat) := by
      have hW : (ReceiptCheckpoint.read sPost (AccountView.dataPtr chk)).epochScore =
          (if ((ReceiptCheckpoint.read s (AccountView.dataPtr chk)).magic == 0 ||
              decide ((ReceiptCheckpoint.read s (AccountView.dataPtr chk)).lastEpoch <
                (EpochPool.read s (AccountView.dataPtr pool)).epoch)) = true
           then 0 else (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).epochScore) + delta := by
        svm_struct_update
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hW
      have hAdd : ((if (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).magic = 0 ∨
            (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).lastEpoch <
              (EpochPool.read s (AccountView.dataPtr pool)).epoch
          then 0 else (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).epochScore) + delta).toNat =
          (if (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).magic = 0 ∨
            (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).lastEpoch <
              (EpochPool.read s (AccountView.dataPtr pool)).epoch
          then 0 else (ReceiptCheckpoint.read s (AccountView.dataPtr chk)).epochScore).toNat + delta.toNat :=
        MathAuto.toNat_add_eq hadd_3
      rw [hW, hAdd, hNewTot, Nat.add_sub_cancel_left]
      split
      · rfl
      · rfl
    have hSp4 : s₄.stackSp.toNat ≤ STACK_MEM_HI.toNat :=
      Nat.le_trans hF₄.spLe (Nat.le_trans hF₃.spLe (Nat.le_trans hF₂.spLe (Nat.le_trans hF₁.spLe hHi)))
    have hSp6 : s₆.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [hs₆, hs₅]
      exact hSp4
    have hSp7 := Nat.le_trans hF₇.spLe hSp6
    have hSp8 := Nat.le_trans hF₈.spLe hSp7
    have hSp9 := Nat.le_trans hF₉.spLe hSp8
    have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
    have h104 : EpochPool.size.toNat = 104 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hMissAfter : ∀ (off : UInt64) (hFit : off.toNat + 32 ≤ 72) (x : Ptr),
        inSpan (AccountView.dataPtr chk + off) 32 x → sPost.mem x = s₈.mem x := fun off hFit x hx => by
      have hA := (validChk.field_noWrap (off := off) (w := 32) (by omega)).1
      have hMissF : ∀ (fo w : UInt64), 72 ≤ fo.toNat → fo.toNat + w.toNat ≤ 160 →
          ¬ inSpan (AccountView.dataPtr chk + fo) w x := fun fo w h1 h2 hIn => by
        have hF := (validChk.field_noWrap (off := fo) (w := w.toNat) (by omega)).1
        unfold inSpan at hx hIn
        omega
      have hMissP : ¬ inSpan (AccountView.dataPtr pool + EpochPool.totalScoreOff) 8 x := fun hIn => by
        have hF := (validPool.field_noWrap (off := EpochPool.totalScoreOff) (w := 8) (by decide)).1
        have : EpochPool.totalScoreOff.toNat = 56 := rfl
        unfold inSpan at hx hIn
        unfold spansDisjoint at disjChkPool
        omega
      rw [hs₁₄, mem_writeU64_outside_span _ _ x _ (field_fits validPool (by decide)) hMissP,
        hs₁₃, mem_writeU64_outside_span _ _ x _ (field_fits validChk (by decide))
          (hMissF ReceiptCheckpoint.epochScoreOff 8 (by decide) (by decide)),
        hs₁₂, mem_writeU64_outside_span _ _ x _ (field_fits validChk (by decide))
          (hMissF ReceiptCheckpoint.lastCountedSlotOff 8 (by decide) (by decide)),
        hs₁₁, mem_writeU64_outside_span _ _ x _ (field_fits validChk (by decide))
          (hMissF ReceiptCheckpoint.lastEpochOff 8 (by decide) (by decide))]
      exact (hF₁₀.mem x fun bad => by
        rcases bad with low | w
        · unfold inSpan at hx
          have := validChk.1
          omega
        · exact wspan_field_miss hChkHi (by decide) (by
            unfold inSpan at hx
            have : ReceiptCheckpoint.ownerOff.toNat = 104 := rfl
            omega) w).trans
        (hF₉.mem x fun bad => by
          rcases bad with low | w
          · unfold inSpan at hx
            have := validChk.1
            omega
          · exact wspan_field_miss hChkHi (by decide) (by
              unfold inSpan at hx
              have : ReceiptCheckpoint.receiptKeyOff.toNat = 72 := rfl
              omega) w)
    have hPre6 : ∀ (src : Ptr), AboveStack src 32 →
        spansDisjoint (AccountView.dataPtr chk) ReceiptCheckpoint.size src 32 →
        ∀ x : Ptr, inSpan src 32 x → s₆.mem x = s.mem x := fun src hAb hDj x hx => by
      have hMiss : ∀ (fo w : UInt64), fo.toNat + w.toNat ≤ 160 →
          ¬ inSpan (AccountView.dataPtr chk + fo) w x := fun fo w h2 hIn => by
        have hF := (validChk.field_noWrap (off := fo) (w := w.toNat) (by omega)).1
        unfold inSpan at hx hIn
        unfold spansDisjoint at hDj
        omega
      have hStMiss : ∀ {sp : Nat}, sp ≤ STACK_MEM_HI.toNat → ¬ (x.toNat < sp ∨ False) := fun hsp hbad =>
        hbad.elim (fun hlt => by
          unfold inSpan at hx
          have := hAb.1
          omega) id
      have hNe4 : x ≠ AccountView.dataPtr chk + ReceiptCheckpoint.hasClaimedOff := fun hEq =>
        hMiss ReceiptCheckpoint.hasClaimedOff 1 (by decide) (by
          rw [hEq]
          unfold inSpan
          have : (1 : UInt64).toNat = 1 := rfl
          omega)
      rw [hs₆]
      simp only [SvmState.writeU8, beq_iff_eq, hNe4, ↓reduceIte]
      rw [hs₅, mem_writeU32_outside _ _ x _ (field_fits validChk (by decide))
        (hMiss ReceiptCheckpoint.magicOff 4 (by decide))]
      exact (hF₄.mem x (hStMiss (Nat.le_trans hF₃.spLe (Nat.le_trans hF₂.spLe (Nat.le_trans hF₁.spLe hHi))))).trans
        ((hF₃.mem x (hStMiss (Nat.le_trans hF₂.spLe (Nat.le_trans hF₁.spLe hHi)))).trans
          ((hF₂.mem x (hStMiss (Nat.le_trans hF₁.spLe hHi))).trans (hF₁.mem x (hStMiss hHi))))
    have hCfgP : (ReceiptCheckpoint.read sPost (AccountView.dataPtr chk)).cfg =
        readPubkey s (AccountView.keyPtr v.2.1) :=
      copy_kept validChk (by decide) aboveCfg disjCfg hcopy (hPre6 _ aboveCfg disjCfg) fun x hx =>
        (hMissAfter ReceiptCheckpoint.cfgOff (by decide) x hx).trans (hF₈.mem x fun bad => by
          rcases bad with low | w
          · have hA := (validChk.field_noWrap (off := ReceiptCheckpoint.cfgOff) (w := 32) (by decide)).1
            unfold inSpan at hx
            have := validChk.1
            omega
          · exact wspan_field_miss hChkHi (by decide) (by
              have hA := (validChk.field_noWrap (off := ReceiptCheckpoint.cfgOff) (w := 32) (by decide)).1
              have : ReceiptCheckpoint.cfgOff.toNat = 8 := rfl
              have : ReceiptCheckpoint.targetOff.toNat = 40 := rfl
              unfold inSpan at hx
              omega) w)
    have hTgtP : (ReceiptCheckpoint.read sPost (AccountView.dataPtr chk)).target =
        readPubkey s (AccountView.keyPtr target) :=
      copy_kept validChk (by decide) aboveTgt disjTgt hcopy_1 (fun x hx =>
        (hF₇.mem x fun bad => by
          rcases bad with low | w
          · unfold inSpan at hx
            have := aboveTgt.1
            omega
          · exact wspan_field_miss hChkHi (by decide) (by
              have : ReceiptCheckpoint.cfgOff.toNat = 8 := rfl
              unfold inSpan at hx
              unfold spansDisjoint at disjTgt
              omega) w).trans (hPre6 _ aboveTgt disjTgt x hx))
        (hMissAfter ReceiptCheckpoint.targetOff (by decide))
    exact ⟨by omega, hMagP, hClP, hCfgP, hTgtP, hEpP, hScP⟩

end Percolator.Verify.TypedIncClaimOp2Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp2Aux."
