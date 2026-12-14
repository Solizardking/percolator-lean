import Percolator.Verify.TypedRewardOpenWitnessBidPre

/-!
Step-level helpers and post-transfer write/frame closure (`bid_step_writes`) for
constructive forward execution of `RewardModule.dispatch` Op 2 (`handleSubmitBid`).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessBidPost

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardOpenWitnessBidExec
open Percolator.Verify.TypedRewardOpenWitnessBidPre

theorem ok_u64 {s : SvmState} {p off v : UInt64} (h : s.readU64 (p + off) = v) :
    loadU64 p off s = .ok v s := by
  change SvmStep.ok (s.readU64 (p + off)) s = .ok v s
  rw [h]

theorem ok_u32 {s : SvmState} {p off : UInt64} {v : UInt32} (h : s.readU32 (p + off) = v) :
    loadU32 p off s = .ok v s := by
  change SvmStep.ok (s.readU32 (p + off)) s = .ok v s
  rw [h]

theorem ok_u8 {s : SvmState} {p off : UInt64} {v : UInt8} (h : s.mem (p + off) = v) :
    loadU8 p off s = .ok v s := by
  change SvmStep.ok (s.mem (p + off)) s = .ok v s
  rw [h]

theorem ok_len {s : SvmState} {a : AccountView} {v : UInt64}
    (h : s.readU64 (a + ABI.accDataLenOffset) = v) :
    AccountView.dataLen a s = .ok v s := by
  change SvmStep.ok (s.readU64 (a + ABI.accDataLenOffset)) s = .ok v s
  rw [h]

theorem ok_nd {s : SvmState} {a : AccountView} (h : s.mem a = ABI.nonDupMarker) :
    RewardModule.requireNonDup a s = .ok () s := by
  unfold RewardModule.requireNonDup
  change (SolanaM.require (s.mem a == ABI.nonDupMarker) PErr.aliasedAccounts) s = .ok () s
  rw [h]
  rfl

theorem ok_sig {s : SvmState} {a : AccountView} (h : s.mem (a + ABI.accIsSignerOffset) ≠ 0) :
    AccountView.isSigner a s = .ok true s := by
  unfold AccountView.isSigner
  change SvmStep.ok (s.mem (a + ABI.accIsSignerOffset) != 0) s = .ok true s
  simp [h]

theorem ok_wr {s : SvmState} {a : AccountView} (h : s.mem (a + ABI.accIsWritableOffset) ≠ 0) :
    AccountView.isWritable a s = .ok true s := by
  unfold AccountView.isWritable
  change SvmStep.ok (s.mem (a + ABI.accIsWritableOffset) != 0) s = .ok true s
  simp [h]

theorem ok_pkeq {s : SvmState} {p q : Ptr} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s :=
  (pubkeyEq_ok_iff p q true s s).mpr ⟨by simp [h], rfl⟩

theorem ok_pkne {s : SvmState} {p q : Ptr} (h : readPubkey s p ≠ readPubkey s q) :
    pubkeyEq p q s = .ok false s :=
  (pubkeyEq_ok_iff p q false s s).mpr ⟨by simp [h], rfl⟩

theorem ok_req {s : SvmState} {b : Bool} {e : UInt64} (h : b = true) :
    SolanaM.require b e s = .ok () s := by
  unfold SolanaM.require
  rw [h]
  rfl

theorem ok_add {s : SvmState} {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedAdd64 a b s = .ok (a + b) s := by
  unfold checkedAdd64
  have hGe : decide (a + b ≥ a) = true := by
    simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, u64_add_toNat_noWrap h]
    omega
  change (SolanaM.require (decide (a + b ≥ a)) Err.arithmeticOverflow >>= fun _ => SolanaM.pure (a + b)) s = _
  rw [hGe]
  rfl

theorem ok_sub_add {s : SvmState} {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    checkedSub64 (a + b) a Err.arithmeticOverflow s = .ok b s := by
  unfold checkedSub64
  have hGe : decide (a + b ≥ a) = true := by
    simp only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le, u64_add_toNat_noWrap h]
    omega
  have hSub : a + b - a = b := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
      rw [u64_add_toNat_noWrap h]
      omega)), u64_add_toNat_noWrap h]
    omega
  change (SolanaM.require (decide (a + b ≥ a)) Err.arithmeticOverflow >>= fun _ => SolanaM.pure (a + b - a)) s = _
  rw [hGe, hSub]
  rfl

theorem bid_step_writes {s0 s2 s3 : SvmState} {cfg ep rc bd bTok esc : AccountView} {amount : UInt64}
    (epV : SpanValid ep.dataPtr 112) (rcV : SpanValid rc.dataPtr 120)
    (bTokV : SpanValid bTok.dataPtr 165) (escV : SpanValid esc.dataPtr 165)
    (rcDisjEp : spansDisjoint rc.dataPtr 120 ep.dataPtr 112)
    (epDisjBal : ∀ x, transferBalanceWrites bTok esc x → ¬ inSpan ep.dataPtr 112 x)
    (rcDisjBal : ∀ x, transferBalanceWrites bTok esc x → ¬ inSpan rc.dataPtr 120 x)
    (hFr02 : MemStackOr s0 s2 (inSpan rc.dataPtr 120))
    (hFr23 : MemStackOr s2 s3 (transferBalanceWrites bTok esc))
    (hSrc3 : splBalance s3 bTok = splBalance s0 bTok - amount)
    (hEsc3 : splBalance s3 esc = splBalance s0 esc + amount)
    (hMag2 : s2.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID)
    (hCfg2 : readPubkey s2 (rc.dataPtr + BidOff.cfg) = accKey s0 cfg)
    (hEp2 : readPubkey s2 (rc.dataPtr + BidOff.epochAcc) = accKey s0 ep)
    (hBd2 : readPubkey s2 (rc.dataPtr + BidOff.bidder) = accKey s0 bd)
    (hId2 : s2.readU64 (rc.dataPtr + BidOff.epochId) = s0.readU64 (ep.dataPtr + EpochOff.epochId))
    (hAmt2 : s2.readU64 (rc.dataPtr + BidOff.amount) = 0) :
    let newTot := s0.readU64 (ep.dataPtr + EpochOff.totalBids) + amount
    let s4 := s3.writeU64 (ep.dataPtr + EpochOff.totalBids) newTot
    let s5 := s4.writeU64 (rc.dataPtr + BidOff.amount) amount
    s3.readU64 (ep.dataPtr + EpochOff.totalBids) = s0.readU64 (ep.dataPtr + EpochOff.totalBids) ∧
    s3.readU64 (ep.dataPtr + EpochOff.virtBids) = s0.readU64 (ep.dataPtr + EpochOff.virtBids) ∧
    s3.readU64 (rc.dataPtr + BidOff.amount) = 0 ∧
    MemStackOr s0 s5 (fun x => inSpan rc.dataPtr 120 x ∨
      inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨ transferBalanceWrites bTok esc x) ∧
    splBalance s5 bTok = splBalance s0 bTok - amount ∧
    splBalance s5 esc = splBalance s0 esc + amount ∧
    s5.readU64 (ep.dataPtr + EpochOff.totalBids) = newTot ∧
    s5.readU32 (rc.dataPtr + BidOff.magic) = MAGIC_BID ∧
    readPubkey s5 (rc.dataPtr + BidOff.cfg) = accKey s0 cfg ∧
    readPubkey s5 (rc.dataPtr + BidOff.epochAcc) = accKey s0 ep ∧
    readPubkey s5 (rc.dataPtr + BidOff.bidder) = accKey s0 bd ∧
    s5.readU64 (rc.dataPtr + BidOff.epochId) = s0.readU64 (ep.dataPtr + EpochOff.epochId) ∧
    s5.readU64 (rc.dataPtr + BidOff.amount) = amount := by
  intro newTot s4 s5
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hFTot := epV.field_noWrap (off := EpochOff.totalBids) (w := 8) (by decide)
  have hFAmt := rcV.field_noWrap (off := BidOff.amount) (w := 8) (by decide)
  have hFMag := rcV.field_noWrap (off := BidOff.magic) (w := 4) (by decide)
  have hFCfg := rcV.field_noWrap (off := BidOff.cfg) (w := 32) (by decide)
  have hFEp := rcV.field_noWrap (off := BidOff.epochAcc) (w := 32) (by decide)
  have hFBd := rcV.field_noWrap (off := BidOff.bidder) (w := 32) (by decide)
  have hFId := rcV.field_noWrap (off := BidOff.epochId) (w := 8) (by decide)
  have hFB := bTokV.field_noWrap (off := 64) (w := 8) (by decide)
  have hFE := escV.field_noWrap (off := 64) (w := 8) (by decide)
  have epSub {off : UInt64} {w : Nat} (hw : off.toNat + w ≤ 112) {x : UInt64}
      (hx : inSpanNat (ep.dataPtr + off) w x) : inSpan ep.dataPtr 112 x := by
    have hF := epV.field_noWrap (off := off) (w := w) hw
    unfold inSpanNat at hx
    unfold inSpan
    have : (112 : UInt64).toNat = 112 := rfl
    omega
  have rcSub {off : UInt64} {w : Nat} (hw : off.toNat + w ≤ 120) {x : UInt64}
      (hx : inSpanNat (rc.dataPtr + off) w x) : inSpan rc.dataPtr 120 x := by
    have hF := rcV.field_noWrap (off := off) (w := w) hw
    unfold inSpanNat at hx
    unfold inSpan
    have : (120 : UInt64).toNat = 120 := rfl
    omega
  have hFr03 : MemStackOr s0 s3 (fun x => inSpan rc.dataPtr 120 x ∨ transferBalanceWrites bTok esc x) :=
    (hFr02.weaken fun _ => Or.inl).trans_same (hFr23.weaken fun _ => Or.inr)
  have epEq3 (off : UInt64) (hw : off.toNat + 8 ≤ 112) :
      s3.readU64 (ep.dataPtr + off) = s0.readU64 (ep.dataPtr + off) := by
    have hF := epV.field_noWrap (off := off) (w := 8) hw
    refine readU64_eq_of_mem_agree hF.2.1 fun x hx => hFr03 x fun hor => ?_
    rcases hor with hLo | (hRc | hBal)
    · have := epV.1
      unfold inSpanNat at hx
      omega
    · exact not_inSpan_of_spansDisjoint rcDisjEp (epSub hw hx) hRc
    · exact epDisjBal x hBal (epSub hw hx)
  have rcEq3 {off : UInt64} {w : Nat} (hw : off.toNat + w ≤ 120) {x : UInt64}
      (hx : inSpanNat (rc.dataPtr + off) w x) : s3.mem x = s2.mem x :=
    hFr23 x fun hor => hor.elim (fun hLo => by
      have := rcV.1
      have hF := rcV.field_noWrap (off := off) (w := w) hw
      unfold inSpanNat at hx
      omega) (fun hBal => rcDisjBal x hBal (rcSub hw hx))
  have hAmt3 : s3.readU64 (rc.dataPtr + BidOff.amount) = 0 :=
    (readU64_eq_of_mem_agree hFAmt.2.1 fun _ hx => rcEq3 (by decide) hx).trans hAmt2
  have hFr34 : MemStackOr s3 s4 (inSpan (ep.dataPtr + EpochOff.totalBids) 8) := fun x hx =>
    mem_writeU64_outside_span _ _ _ _ hFTot.2.1 fun hIn => hx (Or.inr hIn)
  have hFr45 : MemStackOr s4 s5 (inSpan rc.dataPtr 120) := fun x hx =>
    mem_writeU64_outside_span _ _ _ _ hFAmt.2.1 fun hIn => hx (Or.inr (by
      unfold inSpan at hIn ⊢
      have : (8 : UInt64).toNat = 8 := rfl
      have : (120 : UInt64).toNat = 120 := rfl
      have : (BidOff.amount : UInt64).toNat = 112 := rfl
      omega))
  have hFr05 : MemStackOr s0 s5 (fun x => inSpan rc.dataPtr 120 x ∨
      inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨ transferBalanceWrites bTok esc x) :=
    ((hFr03.weaken fun _ h => h.elim Or.inl (Or.inr ∘ Or.inr)).trans_same
      (hFr34.weaken fun _ h => Or.inr (Or.inl h))).trans_same (hFr45.weaken fun _ => Or.inl)
  have hFr35 : MemStackOr s3 s5 (fun x => inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨
      inSpan rc.dataPtr 120 x) :=
    (hFr34.weaken fun _ => Or.inl).trans_same (hFr45.weaken fun _ => Or.inr)
  have hNot35Bal {p : Ptr} (hp : ∀ x, inSpanNat p 8 x → transferBalanceWrites bTok esc x)
      {x : UInt64} (hx : inSpanNat p 8 x) :
      ¬ (x.toNat < STACK_MEM_HI.toNat ∨ inSpan (ep.dataPtr + EpochOff.totalBids) 8 x ∨
        inSpan rc.dataPtr 120 x) := by
    have hBal := hp x hx
    rintro (hLo | hEp | hRc)
    · rcases hBal with h | h
      · have := bTokV.1
        unfold inSpan at h
        omega
      · have := escV.1
        unfold inSpan at h
        omega
    · exact epDisjBal x hBal (epSub (off := EpochOff.totalBids) (w := 8) (by decide) (by
        unfold inSpan at hEp
        unfold inSpanNat
        have : (8 : UInt64).toNat = 8 := rfl
        omega))
    · exact rcDisjBal x hBal hRc
  have hBTok5 : splBalance s5 bTok = splBalance s0 bTok - amount :=
    (readU64_eq_of_mem_agree hFB.2.1 fun x hx => hFr35 x (hNot35Bal (fun y hy => Or.inl (by
      unfold inSpanNat at hy
      unfold inSpan
      have : (8 : UInt64).toNat = 8 := rfl
      omega)) hx)).trans hSrc3
  have hEsc5 : splBalance s5 esc = splBalance s0 esc + amount :=
    (readU64_eq_of_mem_agree hFE.2.1 fun x hx => hFr35 x (hNot35Bal (fun y hy => Or.inr (by
      unfold inSpanNat at hy
      unfold inSpan
      have : (8 : UInt64).toNat = 8 := rfl
      omega)) hx)).trans hEsc3
  have hTot5 : s5.readU64 (ep.dataPtr + EpochOff.totalBids) = newTot := by
    have hD : spansDisjoint (rc.dataPtr + BidOff.amount) 8 (ep.dataPtr + EpochOff.totalBids) 8 := by
      unfold spansDisjoint at rcDisjEp ⊢
      have : (120 : UInt64).toNat = 120 := rfl
      have : (112 : UInt64).toNat = 112 := rfl
      have : (8 : UInt64).toNat = 8 := rfl
      have : (BidOff.amount : UInt64).toNat = 112 := rfl
      have : (EpochOff.totalBids : UInt64).toNat = 64 := rfl
      omega
    exact (readU64_writeU64_disjoint_span _ _ _ _ hFAmt.2.1 hFTot.2.1 hD).trans
      (SvmState.readU64_writeU64_same _ _ _)
  have rcKeep {off : UInt64} {w : Nat} (hw : off.toNat + w ≤ 112) {x : UInt64}
      (hx : inSpanNat (rc.dataPtr + off) w x) : s5.mem x = s2.mem x := by
    have h120 : (120 : UInt64).toNat = 120 := rfl
    have hF := rcV.field_noWrap (off := off) (w := w) (by omega)
    have hNotA : ¬ inSpan (rc.dataPtr + BidOff.amount) 8 x := fun hIn => by
      unfold inSpan at hIn
      unfold inSpanNat at hx
      have : (BidOff.amount : UInt64).toNat = 112 := rfl
      omega
    have hNotT : ¬ inSpan (ep.dataPtr + EpochOff.totalBids) 8 x := fun hIn =>
      not_inSpan_of_spansDisjoint rcDisjEp
        (epSub (off := EpochOff.totalBids) (w := 8) (by decide) (by
          unfold inSpan at hIn
          unfold inSpanNat
          have : (8 : UInt64).toNat = 8 := rfl
          omega)) (rcSub (by omega) hx)
    exact (mem_writeU64_outside_span _ _ _ _ hFAmt.2.1 hNotA).trans
      ((mem_writeU64_outside_span _ _ _ _ hFTot.2.1 hNotT).trans (rcEq3 (by omega) hx))
  refine ⟨epEq3 EpochOff.totalBids (by decide), epEq3 EpochOff.virtBids (by decide), hAmt3,
    hFr05, hBTok5, hEsc5, hTot5,
    (readU32_eq_of_mem_agree hFMag.2.1 fun _ hx => rcKeep (by decide) hx).trans hMag2,
    (readPubkey_eq_of_mem_agree hFCfg.2.1 fun _ hx => rcKeep (by decide) hx).trans hCfg2,
    (readPubkey_eq_of_mem_agree hFEp.2.1 fun _ hx => rcKeep (by decide) hx).trans hEp2,
    (readPubkey_eq_of_mem_agree hFBd.2.1 fun _ hx => rcKeep (by decide) hx).trans hBd2,
    (readU64_eq_of_mem_agree hFId.2.1 fun _ hx => rcKeep (by decide) hx).trans hId2,
    SvmState.readU64_writeU64_same _ _ _⟩

end Percolator.Verify.TypedRewardOpenWitnessBidPost

#print axioms Percolator.Verify.TypedRewardOpenWitnessBidPost.bid_step_writes
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessBidPost."
