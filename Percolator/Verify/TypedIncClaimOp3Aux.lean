import Percolator.Verify.TypedIncClaimOp2Bridge
import Percolator.Verify.TypedIncClaimCpiBack
import Percolator.Verify.TypedGovSplTailHelpers

/-!
# Symbolic Write Frame for Op 3 (`ClaimEpoch`)

Proves `claimPrefix_write_frame`: exact post-state of compiled `claimPrefix`, showing it writes
only `chk.hasClaimed := 1` (1 byte) and `pool.totalMinted := minted + payout` (8 bytes),
preserving `cpiHandler` and `stackSp`. Also proves `op3_samePool_step`.
-/

namespace Percolator.Verify.TypedIncClaimOp3Aux

open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.FrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.IncentivesModule
open Percolator.Verify.TypedGovernanceSpecs Percolator.Verify.TypedIncentivesSpecs
open Percolator.Verify.TypedIncClaimMath Percolator.Verify.TypedIncClaimLayout
open Percolator.Verify.TypedIncClaimFrame Percolator.Verify.TypedGovEscrowCpiFrame
open Percolator.Verify.TypedIncClaimOp5Pres Percolator.Verify.TypedIncClaimOp4Aux
open Percolator.Verify.TypedIncClaimCfgFrame Percolator.Verify.TypedIncClaimOp2Bridge
open Percolator.Verify.TypedIncClaimCpiBack Percolator.Verify.TypedGovSplTailHelpers

private theorem nonDup_of_req3 {a : AccountView} {err : UInt64} {s : SvmState}
    (h : AccountView.requireNonDup a err s = .ok () s) : s.mem a = ABI.nonDupMarker := by
  unfold AccountView.requireNonDup at h
  svm_symexec h
  exact hreq

theorem pool_read_after_claimMid {s : SvmState} {p k : Ptr} {v : UInt64}
    (hValidP : SpanValid p EpochPool.size) (hDisj : spansDisjoint p EpochPool.size k ReceiptCheckpoint.size) :
    let sMid := (s.writeU8 (k + ReceiptCheckpoint.hasClaimedOff) 1).writeU64 (p + EpochPool.totalMintedOff) v
    EpochPool.read sMid p = { EpochPool.read s p with totalMinted := v } := by
  intro sMid
  have h104 : EpochPool.size.toNat = 104 := rfl
  have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h64 : EpochPool.totalMintedOff.toNat = 64 := rfl
  have hHiP := hValidP.2
  have hNE : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 104 →
      x ≠ k + ReceiptCheckpoint.hasClaimedOff := fun x h1 h2 hEq => by
    unfold spansDisjoint at hDisj
    have h4o : ReceiptCheckpoint.hasClaimedOff.toNat = 4 := rfl
    have hK4 : (k + ReceiptCheckpoint.hasClaimedOff).toNat = (k.toNat + 4) % 2 ^ 64 := by
      rw [UInt64.toNat_add, h4o]
    by_cases hWrap : k.toNat + 4 < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hWrap] at hK4
      have := congrArg UInt64.toNat hEq
      omega
    · have : k.toNat < 2 ^ 64 := k.toNat_lt
      have : p.toNat ≥ STACK_MEM_HI.toNat := hValidP.1
      have : STACK_MEM_HI.toNat > 4 := by decide
      have : (k.toNat + 4) % 2 ^ 64 < 4 := by omega
      have := congrArg UInt64.toNat hEq
      omega
  have hAgree : ∀ x : Ptr, p.toNat ≤ x.toNat → x.toNat < p.toNat + 104 →
      ¬ (p.toNat + 64 ≤ x.toNat ∧ x.toNat < p.toNat + 72) → sMid.mem x = s.mem x := fun x h1 h2 hNot => by
    have hOut : ¬ inSpan (p + EpochPool.totalMintedOff) 8 x := fun hIn => by
      have hA := (hValidP.field_noWrap (off := EpochPool.totalMintedOff) (w := 8) (by decide)).1
      unfold inSpan at hIn
      omega
    dsimp only [sMid]
    rw [mem_writeU64_outside_span _ _ x _ (field_fits hValidP (by decide)) hOut]
    have hNe := hNE x h1 h2
    simp only [SvmState.writeU8, beq_iff_eq, hNe, ↓reduceIte]
  have hTM : sMid.readU64 (p + EpochPool.totalMintedOff) = v :=
    SvmState.readU64_writeU64_same _ _ _
  have hU32 : ∀ off : UInt64, off.toNat + 4 ≤ 64 → sMid.readU32 (p + off) = s.readU32 (p + off) := fun off ho => by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hAgree x (by omega) (by omega) (by omega)
  have hU64 : ∀ off : UInt64, off.toNat + 8 ≤ 64 → sMid.readU64 (p + off) = s.readU64 (p + off) := fun off ho => by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hAgree x (by omega) (by omega) (by omega)
  have hPk : ∀ off : UInt64, off.toNat + 32 ≤ 64 ∨ (72 ≤ off.toNat ∧ off.toNat + 32 ≤ 104) →
      readPubkey sMid (p + off) = readPubkey s (p + off) := fun off ho => by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ =>
      hAgree x (by omega) (by omega) (by
        rcases ho with h | h
        all_goals omega)
  cases hP : EpochPool.read s p
  unfold EpochPool.read at hP ⊢
  simp only [EpochPool.mk.injEq] at hP ⊢
  exact ⟨(hU32 EpochPool.magicOff (by decide)).trans hP.1,
    (hPk EpochPool.cfgOff (Or.inl (by decide))).trans hP.2.1,
    (hU64 EpochPool.epochOff (by decide)).trans hP.2.2.1,
    (hU64 EpochPool.epochMintCapOff (by decide)).trans hP.2.2.2.1,
    (hU64 EpochPool.totalScoreOff (by decide)).trans hP.2.2.2.2.1,
    hTM,
    (hPk EpochPool.targetOff (Or.inr ⟨by decide, by decide⟩)).trans hP.2.2.2.2.2.2⟩

theorem chk_read_after_claimMid {s : SvmState} {p k : Ptr} {v : UInt64}
    (hValidP : SpanValid p EpochPool.size) (hValidK : SpanValid k ReceiptCheckpoint.size)
    (hDisj : spansDisjoint p EpochPool.size k ReceiptCheckpoint.size) :
    let sMid := (s.writeU8 (k + ReceiptCheckpoint.hasClaimedOff) 1).writeU64 (p + EpochPool.totalMintedOff) v
    ReceiptCheckpoint.read sMid k = { ReceiptCheckpoint.read s k with hasClaimed := 1 } := by
  intro sMid
  have h104 : EpochPool.size.toNat = 104 := rfl
  have h160 : ReceiptCheckpoint.size.toNat = 160 := rfl
  have h4 : (4 : UInt64).toNat = 4 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hHiK := hValidK.2
  have h64 : EpochPool.totalMintedOff.toNat = 64 := rfl
  have h4o : ReceiptCheckpoint.hasClaimedOff.toNat = 4 := rfl
  have hAgree : ∀ x : Ptr, k.toNat ≤ x.toNat → x.toNat < k.toNat + 160 →
      x.toNat ≠ k.toNat + 4 → sMid.mem x = s.mem x := fun x h1 h2 hNe4 => by
    have hOut : ¬ inSpan (p + EpochPool.totalMintedOff) 8 x := fun hIn => by
      have hA := (hValidP.field_noWrap (off := EpochPool.totalMintedOff) (w := 8) (by decide)).1
      unfold inSpan at hIn
      unfold spansDisjoint at hDisj
      omega
    have hNePtr : x ≠ k + ReceiptCheckpoint.hasClaimedOff := fun hEq => by
      have hA := (hValidK.field_noWrap (off := ReceiptCheckpoint.hasClaimedOff) (w := 1) (by decide)).1
      have := congrArg UInt64.toNat hEq
      omega
    dsimp only [sMid]
    rw [mem_writeU64_outside_span _ _ x _ (field_fits hValidP (by decide)) hOut]
    simp only [SvmState.writeU8, beq_iff_eq, hNePtr, ↓reduceIte]
  have hHC : sMid.readU8 (k + ReceiptCheckpoint.hasClaimedOff) = 1 := by
    have hOut : ¬ inSpan (p + EpochPool.totalMintedOff) 8 (k + ReceiptCheckpoint.hasClaimedOff) := fun hIn => by
      have hA := (hValidP.field_noWrap (off := EpochPool.totalMintedOff) (w := 8) (by decide)).1
      have hB := (hValidK.field_noWrap (off := ReceiptCheckpoint.hasClaimedOff) (w := 1) (by decide)).1
      unfold inSpan at hIn
      unfold spansDisjoint at hDisj
      omega
    dsimp only [sMid, SvmState.readU8]
    rw [mem_writeU64_outside_span _ _ _ _ (field_fits hValidP (by decide)) hOut]
    simp only [SvmState.writeU8, beq_self_eq_true, ↓reduceIte]
  have hU32 : ∀ off : UInt64, off.toNat + 4 ≤ 4 → sMid.readU32 (k + off) = s.readU32 (k + off) := fun off ho => by
    have hA : (k + off).toNat = k.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_memEqRange (by omega) fun x ⟨h1, h2⟩ => hAgree x (by omega) (by omega) (by omega)
  have hU64 : ∀ off : UInt64, 5 ≤ off.toNat → off.toNat + 8 ≤ 160 →
      sMid.readU64 (k + off) = s.readU64 (k + off) := fun off h1 h2 => by
    have hA : (k + off).toNat = k.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x ⟨ha, hb⟩ => hAgree x (by omega) (by omega) (by omega)
  have hPk : ∀ off : UInt64, 5 ≤ off.toNat → off.toNat + 32 ≤ 160 →
      readPubkey sMid (k + off) = readPubkey s (k + off) := fun off h1 h2 => by
    have hA : (k + off).toNat = k.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x ⟨ha, hb⟩ => hAgree x (by omega) (by omega) (by omega)
  cases hK : ReceiptCheckpoint.read s k
  unfold ReceiptCheckpoint.read at hK ⊢
  simp only [ReceiptCheckpoint.mk.injEq] at hK ⊢
  exact ⟨(hU32 ReceiptCheckpoint.magicOff (by decide)).trans hK.1,
    hHC,
    (hPk ReceiptCheckpoint.cfgOff (by decide) (by decide)).trans hK.2.2.1,
    (hPk ReceiptCheckpoint.targetOff (by decide) (by decide)).trans hK.2.2.2.1,
    (hPk ReceiptCheckpoint.receiptKeyOff (by decide) (by decide)).trans hK.2.2.2.2.1,
    (hPk ReceiptCheckpoint.ownerOff (by decide) (by decide)).trans hK.2.2.2.2.2.1,
    (hU64 ReceiptCheckpoint.lastEpochOff (by decide) (by decide)).trans hK.2.2.2.2.2.2.1,
    (hU64 ReceiptCheckpoint.lastCountedSlotOff (by decide) (by decide)).trans hK.2.2.2.2.2.2.2.1,
    (hU64 ReceiptCheckpoint.epochScoreOff (by decide) (by decide)).trans hK.2.2.2.2.2.2.2.2⟩
theorem claimPrefix_write_frame {s sMid : SvmState}
    {tokProg mint destTok incAuth : AccountView} {payout : UInt64} {cfgKey : Ptr} {bump : UInt8}
    (hLo : 49 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hOk : claimPrefix ACC_MEM_LO s = .ok (tokProg, mint, destTok, incAuth, payout, cfgKey, bump) sMid) :
    ∃ n cfgA ixS pidPtr poolA chkA ownerA,
      Input.parseIxOnly ACC_MEM_LO s = .ok (n, cfgA, ixS, pidPtr) s ∧
      AccountView.nextCursor cfgA s = .ok poolA s ∧
      AccountView.nextCursor poolA s = .ok chkA s ∧
      AccountView.nextCursor chkA s = .ok ownerA s ∧
      AccountView.nextCursor ownerA s = .ok mint s ∧
      AccountView.nextCursor mint s = .ok destTok s ∧
      AccountView.nextCursor destTok s = .ok incAuth s ∧
      AccountView.nextCursor incAuth s = .ok tokProg s ∧
      n ≥ 8 ∧
      s.mem cfgA = ABI.nonDupMarker ∧ s.mem poolA = ABI.nonDupMarker ∧
      s.mem chkA = ABI.nonDupMarker ∧ s.mem ownerA = ABI.nonDupMarker ∧
      s.mem mint = ABI.nonDupMarker ∧ s.mem destTok = ABI.nonDupMarker ∧
      s.mem incAuth = ABI.nonDupMarker ∧ s.mem tokProg = ABI.nonDupMarker ∧
      s.readU8 (poolA + ABI.accIsWritableOffset) ≠ 0 ∧
      s.readU8 (chkA + ABI.accIsWritableOffset) ≠ 0 ∧
      readPubkey s (AccountView.ownerPtr poolA) = readPubkey s pidPtr ∧
      readPubkey s (AccountView.ownerPtr chkA) = readPubkey s pidPtr ∧
      readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId ∧
      s.readU64 (cfgA + ABI.accDataLenOffset) = IncentiveConfig.size ∧
      s.readU64 (poolA + ABI.accDataLenOffset) = EpochPool.size ∧
      s.readU64 (chkA + ABI.accDataLenOffset) = ReceiptCheckpoint.size ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).magic = INC_POOL_MAGIC ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).cfg = readPubkey s (AccountView.keyPtr cfgA) ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).target =
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).target ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).magic = INC_CHK_MAGIC ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).cfg = readPubkey s (AccountView.keyPtr cfgA) ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).lastEpoch =
        (EpochPool.read s (AccountView.dataPtr poolA)).epoch ∧
      (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).hasClaimed = 0 ∧
      claimOpenSlotNat
        (IncentiveConfig.read s (AccountView.dataPtr cfgA)).genesisSlot.toNat
        (IncentiveConfig.read s (AccountView.dataPtr cfgA)).epochLenSlots.toNat
        (EpochPool.read s (AccountView.dataPtr poolA)).epoch.toNat ≤ s.slot.toNat ∧
      payout.toNat =
        (ReceiptCheckpoint.read s (AccountView.dataPtr chkA)).epochScore.toNat *
          (EpochPool.read s (AccountView.dataPtr poolA)).epochMintCap.toNat /
          (EpochPool.read s (AccountView.dataPtr poolA)).totalScore.toNat ∧
      (EpochPool.read s (AccountView.dataPtr poolA)).totalMinted.toNat + payout.toNat < 2 ^ 64 ∧
      sMid.cpiHandler = s.cpiHandler ∧
      s.stackSp.toNat - 48 ≤ sMid.stackSp.toNat ∧ sMid.stackSp.toNat ≤ s.stackSp.toNat ∧
      ((AccountView.dataPtr poolA).toNat + 104 < 2 ^ 64 →
       (AccountView.dataPtr chkA).toNat + 160 < 2 ^ 64 →
       ∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat →
         ¬ inSpan (AccountView.dataPtr poolA + EpochPool.totalMintedOff) 8 x →
         ¬ inSpan (AccountView.dataPtr chkA + ReceiptCheckpoint.hasClaimedOff) 1 x →
         sMid.mem x = s.mem x) ∧
      (SpanValid (AccountView.dataPtr poolA) EpochPool.size →
       SpanValid (AccountView.dataPtr chkA) ReceiptCheckpoint.size →
       spansDisjoint (AccountView.dataPtr poolA) EpochPool.size (AccountView.dataPtr chkA) ReceiptCheckpoint.size →
       EpochPool.read sMid (AccountView.dataPtr poolA) =
         { EpochPool.read s (AccountView.dataPtr poolA) with
             totalMinted := (EpochPool.read s (AccountView.dataPtr poolA)).totalMinted + payout } ∧
       ReceiptCheckpoint.read sMid (AccountView.dataPtr chkA) =
         { ReceiptCheckpoint.read s (AccountView.dataPtr chkA) with hasClaimed := 1 }) := by
  have hHand : sMid.cpiHandler = s.cpiHandler :=
    cpiHandlerFree_preserves_cpiHandler (incentives_only_cpi_is_capped_mint ACC_MEM_LO).2.2.2.2.1 hOk
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold claimPrefix claimOpenSlot checkTokenProg GovernanceModule.checkRec at hOk
  simp only [bind_assoc, pure_bind] at hOk
  svm_symexec hOk
  cases hret
  have hOpen := UInt64.le_iff_toNat_le.mp hreq_14
  rw [MathAuto.toNat_add_eq hadd_2, MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_add_eq hadd,
    MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat] at hOpen
  have hTok : readPubkey s (AccountView.keyPtr tokProg) = splTokenProgId := by
    have h0 := hreq_13.1.1.1
    rw [u64_add_0] at h0
    unfold readPubkey splTokenProgId
    simp only [h0, hreq_13.1.1.2, hreq_13.1.2, hreq_13.2]
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, owner,
    hparse, hcursor, hcursor_1, hcursor_2, hcursor_3, hcursor_4, hcursor_5, hcursor_6, hreq,
    nonDup_of_req3 hrequireNonDup, nonDup_of_req3 hrequireNonDup_1,
    nonDup_of_req3 hrequireNonDup_2, nonDup_of_req3 hrequireNonDup_3,
    nonDup_of_req3 hrequireNonDup_4, nonDup_of_req3 hrequireNonDup_5,
    nonDup_of_req3 hrequireNonDup_6, nonDup_of_req3 hrequireNonDup_7,
    hreq_11, hreq_12, hreq_4, hreq_7, hTok, hreq_2, hreq_5, hreq_8,
    hreq_6, hkey, hkey_1, hreq_9, hkey_2, hreq_15.1, hreq_15.2, hOpen, hmulDiv_2, hadd_3,
    hHand, hstack.1, hstack.2, ?_, ?_⟩
  · intro hPHi hKHi x hx hNP hNK
    refine hframe.mem x fun bad => ?_
    rcases bad with low | (wK | wP)
    · omega
    · exact wspan_field_miss hKHi (by decide) (fun ⟨h1, h2⟩ => hNK (by
        have hA : (AccountView.dataPtr chk + ReceiptCheckpoint.hasClaimedOff).toNat =
            (AccountView.dataPtr chk).toNat + ReceiptCheckpoint.hasClaimedOff.toNat :=
          u64_add_toNat_noWrap (by
            have : ReceiptCheckpoint.hasClaimedOff.toNat = 4 := rfl
            omega)
        have : (1 : UInt64).toNat = 1 := rfl
        unfold inSpan
        omega)) wK
    · exact wspan_field_miss hPHi (by decide) (fun ⟨h1, h2⟩ => hNP (by
        have hA : (AccountView.dataPtr pool + EpochPool.totalMintedOff).toNat =
            (AccountView.dataPtr pool).toNat + EpochPool.totalMintedOff.toNat :=
          u64_add_toNat_noWrap (by
            have : EpochPool.totalMintedOff.toNat = 64 := rfl
            omega)
        have : (8 : UInt64).toNat = 8 := rfl
        unfold inSpan
        omega)) wP
  · intro hVP hVK hDisj
    have hSp1 : s₁.stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_trans hF₁.spLe hHi
    have hS2Mem : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s₂.mem x = s.mem x := fun x hx =>
      (hF₂.mem x fun bad => bad.elim (fun h => by omega) id).trans
        (hF₁.mem x fun bad => bad.elim (fun h => by omega) id)
    have hP2 : EpochPool.read s₂ (AccountView.dataPtr pool) = EpochPool.read s (AccountView.dataPtr pool) :=
      EpochPool.read_eq_of_mem_agree hVP fun x hx => (hS2Mem x (by
        have := hVP.1
        unfold inSpan at hx
        omega)).symm
    have hK2 : ReceiptCheckpoint.read s₂ (AccountView.dataPtr chk) =
        ReceiptCheckpoint.read s (AccountView.dataPtr chk) :=
      ReceiptCheckpoint.read_eq_of_mem_agree hVK fun x hx => (hS2Mem x (by
        have := hVK.1
        unfold inSpan at hx
        omega)).symm
    rw [hs₄, hs₃]
    let v := (EpochPool.read s (AccountView.dataPtr pool)).totalMinted + payout
    have h1 := pool_read_after_claimMid (s := s₂) (v := v) hVP hDisj
    have h2 := chk_read_after_claimMid (s := s₂) (v := v) hVP hVK hDisj
    rw [hP2] at h1
    rw [hK2] at h2
    exact ⟨h1, h2⟩


end Percolator.Verify.TypedIncClaimOp3Aux

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedIncClaimOp3Aux."
