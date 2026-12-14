import Percolator.Verify.TypedIncDrainFrame

/-! # Frame Helper for Incentives Op `1` (`InitEpochPool`) -/

namespace Percolator.Verify.TypedIncStepA1H

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open Percolator Percolator.IncentivesModule Percolator.GovernanceModule
open Percolator.Verify.TypedIncentivesSpecs Percolator.Verify.TypedGovernanceSpecs
open Percolator.Verify.TypedGovSafetyDefs Percolator.Verify.TypedGovOpTailA
open Percolator.Verify.TypedGovEscrowCpiFrame Percolator.Verify.TypedGovSlotFrame
open Percolator.Verify.TypedIncSafetyDefs Percolator.Verify.TypedIncDrainFrame

theorem out_u64 {s : SvmState} {p x : Ptr} {v : UInt64}
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) :
    (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hp fun hIn => by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan at hIn
    omega

theorem out_u32 {s : SvmState} {p x : Ptr} {v : UInt32}
    (hp : p.toNat + 4 ≤ 2 ^ 64) (hOut : x.toNat < p.toNat ∨ p.toNat + 4 ≤ x.toNat) :
    (s.writeU32 p v).mem x = s.mem x := by
  have h1 : (1 : UInt64).toNat = 1 := rfl
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have h3 : (3 : UInt64).toNat = 3 := rfl
  have hp1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by omega)
  have hp2 : (p + 2).toNat = p.toNat + 2 := u64_add_toNat_noWrap (by omega)
  have hp21 : (p + 2 + 1).toNat = p.toNat + 3 := by
    rw [u64_add_toNat_noWrap (by omega), hp2, h1]
  have hne0 : x ≠ p := fun e => by
    subst e
    omega
  have hne1 : x ≠ p + 1 := fun e => by
    have := congrArg UInt64.toNat e
    omega
  have hne2 : x ≠ p + 2 := fun e => by
    have := congrArg UInt64.toNat e
    omega
  have hne3 : x ≠ p + 2 + 1 := fun e => by
    have := congrArg UInt64.toNat e
    omega
  unfold SvmState.writeU32 SvmState.writeU16 SvmState.writeU8
  simp [hne0, hne1, hne2, hne3]

theorem off_toNat {p off : Ptr} {sz : Nat}
    (hHi : p.toNat + 88 + sz + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64)
    (hOff : off.toNat ≤ sz) :
    (AccountView.dataPtr p + off).toNat = p.toNat + 88 + off.toNat := by
  have hPD := dataPtr_toNat_of_lt (a := p) (by omega)
  rw [u64_add_toNat_noWrap (by omega), hPD]

theorem op1_frame {cfg : IncCfg} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {sPost : SvmState}
    (hB : AgaveTxBounds c metas sg ix)
    (hOk : handleInitEpochPool ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) = .ok () sPost) :
    ∃ (n : UInt64) (ix' : LeanSVM.ByteSlice) (pid' : Ptr) (h0lt : 0 < metas.length) (h2lt : 2 < metas.length),
      Input.parseIxOnly ACC_MEM_LO (serializeTx c metas sg ix cfg.incProg) =
        .ok (n, slotOf c metas sg 0, ix', pid') (serializeTx c metas sg ix cfg.incProg) ∧
      ((txAccSpecs c metas sg)[0]'((txAccSpecs_length c metas sg).symm ▸ h0lt)).isDup = false ∧
      ((txAccSpecs c metas sg)[2]'((txAccSpecs_length c metas sg).symm ▸ h2lt)).isDup = false ∧
      (c.acctOrEmpty (metas[0]'h0lt).key).data.size = 208 ∧
      (c.acctOrEmpty (metas[2]'h2lt).key).data.size = 104 ∧
      (incPoolRecord c (metas[2]'h2lt).key).magic = 0 ∧
      sPost.readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) = 104 ∧
      SpanValid (AccountView.dataPtr (slotOf c metas sg 2)) EpochPool.size ∧
      (EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 2))).cfg = (metas[0]'h0lt).key ∧
      (EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 2))).epoch =
        (serializeTx c metas sg ix cfg.incProg).readU64 (ix'.ptr + 1) ∧
      (∀ k, (metas[2]'h2lt).key ≠ k →
        ((commitTx c metas sg sPost).acctOrEmpty k).owner = (c.acctOrEmpty k).owner ∧
        ((commitTx c metas sg sPost).acctOrEmpty k).data = (c.acctOrEmpty k).data) := by
  have hLo : 200 ≤ (serializeTx c metas sg ix cfg.incProg).stackSp.toNat :=
    show 200 ≤ STACK_MEM_HI.toNat by decide
  have hHi : (serializeTx c metas sg ix cfg.incProg).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  unfold handleInitEpochPool checkRec checkSized checkPdaKey AccountView.requireNonDup at hOk
  simp only [bind_assoc] at hOk
  svm_symexec hOk
  rcases v with ⟨n0, a0, ix0, pid0⟩
  clear hmulDiv hmulDiv_1 hmulDiv_2 hmulDiv_3 hmulDiv_1_1 hmulDiv_2_1 hreq_15 hreq_16 hreq_17 hreq_18
  obtain ⟨hn, ha0, -, -⟩ := parseIxOnly_slot0 hB hparse
  have hLen3 : 3 ≤ metas.length := metas_len_ge hB hn hreq.1 (by decide)
  have h0lt : 0 < metas.length := by omega
  have h1lt : 1 < metas.length := by omega
  have h2lt : 2 < metas.length := by omega
  subst ha0
  have ha1 : target = slotOf c metas sg 1 := nextCursor_eq_slot hB h0lt hcursor
  subst ha1
  have ha2 : pool = slotOf c metas sg 2 := nextCursor_eq_slot hB h1lt hcursor_1
  subst ha2
  have hnd0 := nonDup_of_mem_marker hB h0lt hreq_1
  have hnd2 := nonDup_of_mem_marker hB h2lt hreq_9
  have hSz0 := slot_size_of_read hB h0lt hnd0 hreq_3
  have hSz2 := slot_size_of_read hB h2lt hnd2 hreq_12
  have hInfo0 := serializeTx_slot_info c metas sg ix cfg.incProg hB h0lt hnd0
  have hInfo2 := serializeTx_slot_info c metas sg ix cfg.incProg hB h2lt hnd2
  have hHi2' : (slotOf c metas sg 2).toNat + 88 + (c.acctOrEmpty (metas[2]'h2lt).key).data.size +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo2.2.1
  have hHi2 : (slotOf c metas sg 2).toNat + 88 + EpochPool.size.toNat +
      ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := by
    have : EpochPool.size.toNat = 104 := rfl
    omega
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hLo2 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 2).toNat := hInfo2.1
  have hPD2 := dataPtr_toNat_of_lt (a := slotOf c metas sg 2) (by omega)
  have hSp0 : (serializeTx c metas sg ix cfg.incProg).stackSp = STACK_MEM_HI := rfl
  have hLen2P : sPost.readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) = 104 := by
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hL2 : (slotOf c metas sg 2 + ABI.accDataLenOffset).toNat = (slotOf c metas sg 2).toNat + 80 := by
      rw [u64_add_toNat_noWrap (by omega), h80]
    have hR2 : (serializeTx c metas sg ix cfg.incProg).readU64 (slotOf c metas sg 2 + ABI.accDataLenOffset) = 104 :=
      hreq_12
    exact (readU64_eq_of_memEqRange (s1 := sPost) (s2 := serializeTx c metas sg ix cfg.incProg)
      (a := slotOf c metas sg 2 + ABI.accDataLenOffset) (by omega) fun x hx =>
        hframe.mem x fun hBad => hBad.elim (by
          unfold inSpan at hx
          rw [hSp0]
          omega) fun hW => by
          have hNotIn : ¬ inSpan (AccountView.dataPtr (slotOf c metas sg 2)) EpochPool.size x := fun hIn => by
            unfold inSpan at hx hIn
            rw [hPD2] at hIn
            omega
          rcases hW with (((((w | w) | w) | w) | w) | w) | w
          all_goals exact hNotIn (field_wspan_in_data hHi2 (by decide) w)).trans hR2
  have hSp1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h := hF₁.spLe
    rw [hSp0] at h
    exact h
  have hSp2 : s₂.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₂.spLe hSp1
  have hSp3 : s₃.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₃.spLe hSp2
  have hSp4 : s₄.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₄.spLe hSp3
  have hSp5 : s₅.stackSp = s₄.stackSp := by
    rw [hs₅]
    rfl
  have hSp6 : s₆.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h := hF₆.spLe
    rw [hSp5] at h
    exact Nat.le_trans h hSp4
  have hEP : EpochPool.size.toNat = 104 := rfl
  have hTailMem : ∀ x, (slotOf c metas sg 2).toNat + 96 ≤ x.toNat →
      x.toNat < (slotOf c metas sg 2).toNat + 136 → sPost.mem x = s₇.mem x := fun x hx1 hx2 => by
    have hSp10 : s₁₀.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      rw [hs₁₀, hs₉, hs₈, hs₇]
      exact hSp6
    have hF11 : sPost.mem x = s₁₀.mem x := hF₁₁.mem x fun hBad => hBad.elim (by omega) fun hW => by
      have hOff72 := off_toNat hHi2 (off := EpochPool.targetOff) (by decide)
      have h72 : EpochPool.targetOff.toNat = 72 := rfl
      rw [h72] at hOff72
      unfold SymExec.WSpan at hW
      have hXlt := x.toNat_lt
      have hSub := UInt64.toNat_sub x (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.targetOff)
      omega
    have hO48 := off_toNat hHi2 (off := EpochPool.epochMintCapOff) (by decide)
    have hO56 := off_toNat hHi2 (off := EpochPool.totalScoreOff) (by decide)
    have hO64 := off_toNat hHi2 (off := EpochPool.totalMintedOff) (by decide)
    have h48 : EpochPool.epochMintCapOff.toNat = 48 := rfl
    have h56 : EpochPool.totalScoreOff.toNat = 56 := rfl
    have h64 : EpochPool.totalMintedOff.toNat = 64 := rfl
    rw [h48] at hO48
    rw [h56] at hO56
    rw [h64] at hO64
    rw [hF11, hs₁₀, hs₉, hs₈, out_u64 (by omega) (by omega),
      out_u64 (by omega) (by omega), out_u64 (by omega) (by omega)]
  have hO8 := off_toNat hHi2 (off := EpochPool.cfgOff) (by decide)
  have hO40 := off_toNat hHi2 (off := EpochPool.epochOff) (by decide)
  have h8c : EpochPool.cfgOff.toNat = 8 := rfl
  have h40e : EpochPool.epochOff.toNat = 40 := rfl
  rw [h8c] at hO8
  rw [h40e] at hO40
  have hPostCfg2 : (EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 2))).cfg = (metas[0]'h0lt).key := by
    have hP6 : readPubkey sPost (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.cfgOff) =
        readPubkey s₆ (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.cfgOff) :=
      TypedIncMintCpiH.readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 => by
        rw [hTailMem x (by omega) (by omega), hs₇, out_u64 (by omega) (by omega)]
    have hLo0 : ACC_MEM_LO.toNat ≤ (slotOf c metas sg 0).toNat := hInfo0.1
    have hHi0 : (slotOf c metas sg 0).toNat + 88 + (c.acctOrEmpty (metas[0]'h0lt).key).data.size +
        ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 := hInfo0.2.1
    have hK0 : (AccountView.keyPtr (slotOf c metas sg 0)).toNat = (slotOf c metas sg 0).toNat + 8 := by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), this]
    have hD := serializeTx_nonDup_disj_slots c metas sg ix cfg.incProg hB h0lt h2lt (by decide) hnd0 hnd2
    have hDisj02 : spansDisjoint (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.cfgOff) 32
        (AccountView.keyPtr (slotOf c metas sg 0)) 32 := by
      dsimp only [slotOf] at hO8 hK0 ⊢
      unfold spansDisjoint
      have : (32 : UInt64).toNat = 32 := rfl
      rcases hD with hd | hd
      · right
        omega
      · left
        omega
    have hS6Eq := (pubkeyCopy_ok_iff _ _ _ _ hDisj02 (by omega) (by omega)).mp hcopy
    have hS65 : readPubkey s₆ (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.cfgOff) =
        readPubkey s₅ (AccountView.keyPtr (slotOf c metas sg 0)) := by
      rw [hS6Eq]
      exact readPubkey_writePubkey_same s₅ _ _ (by omega)
    have hS50 : readPubkey s₅ (AccountView.keyPtr (slotOf c metas sg 0)) =
        readPubkey (serializeTx c metas sg ix cfg.incProg) (AccountView.keyPtr (slotOf c metas sg 0)) :=
      TypedIncMintCpiH.readPk_eq_of_mem_agree (by omega) fun x hx1 hx2 => by
        have hO0 := off_toNat hHi2 (off := EpochPool.magicOff) (by decide)
        have h0m : EpochPool.magicOff.toNat = 0 := rfl
        rw [h0m] at hO0
        rw [hs₅, out_u32 (by omega) (by
          dsimp only [slotOf] at hO0 hK0 hx1 hx2 ⊢
          rcases hD with hd | hd
          · omega
          · omega)]
        have h1 := hF₄.mem x fun hb => hb.elim (by omega) False.elim
        have h2 := hF₃.mem x fun hb => hb.elim (by omega) False.elim
        have h3 := hF₂.mem x fun hb => hb.elim (by omega) False.elim
        have h4 := hF₁.mem x fun hb => hb.elim (by
          rw [hSp0]
          omega) False.elim
        rw [h1, h2, h3, h4]
    exact (hP6.trans (hS65.trans hS50)).trans hInfo0.2.2.2.1
  have hPostEp2 : (EpochPool.read sPost (AccountView.dataPtr (slotOf c metas sg 2))).epoch =
      (serializeTx c metas sg ix cfg.incProg).readU64 (ix0.ptr + 1) := by
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have hP7 : sPost.readU64 (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.epochOff) =
        s₇.readU64 (AccountView.dataPtr (slotOf c metas sg 2) + EpochPool.epochOff) :=
      readU64_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact hTailMem x (by omega) (by omega)
    rw [EpochPool.read]
    dsimp only
    rw [hP7, hs₇]
    exact SvmState.readU64_writeU64_same s₆ _ _
  have hPre2 := incPool_pre_read_from_slot (pid := cfg.incProg) hB h2lt hnd2 hSz2
  exact ⟨n0, ix0, pid0, h0lt, h2lt, hparse, hnd0, hnd2, hSz0, hSz2, hPre2 ▸ hreq_14, hLen2P,
    ⟨by omega, by omega⟩, hPostCfg2, hPostEp2, fun k h2k =>
    commitTx_owner_data_of_slotBody (pid := cfg.incProg) hB fun j hj hkj hndj =>
      hkj ▸ slotBody_eq_of_frame hB hj hndj hframe fun x hx hW => by
        have hne : 2 ≠ j := fun e => h2k (by simp only [e, hkj])
        rcases hW with (((((w | w) | w) | w) | w) | w) | w
        all_goals exact field_wspan_disj_slotBody (pid := cfg.incProg) hB h2lt hj hne hnd2 hndj hSz2 (by decide) hx w⟩

end Percolator.Verify.TypedIncStepA1H

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncStepA1H."
