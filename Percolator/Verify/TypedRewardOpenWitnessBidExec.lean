import Percolator.Verify.TypedRewardDbOp2Tail
import Percolator.Verify.TypedRewardOpenWitnessExec
import LeanSVM.Verify.ConstructiveAuto

/-!
Constructive forward execution of `RewardModule.dispatch` Op 2 (`handleSubmitBid`) for a fresh
`BidReceipt` (`magic == 0`), combining `getSlot`, fresh receipt initialization, owner-signed
SPL `tokenTransferChecked_succeeds`, and exact bid-credit stores + tight memory frame.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessBidExec

open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.TxForward LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.RewardModule
open Percolator.Verify.TypedRewardDbOp2Tail
open Percolator.Verify.TypedRewardOpenWitnessExec

theorem getSlot_top {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) :
    ∃ z, getSlot s = .ok s.slot z ∧
      z.stackSp = STACK_MEM_HI - 40 ∧ z.slot = s.slot ∧ z.txDataAllocated = s.txDataAllocated ∧
      z.cpiHandler = s.cpiHandler ∧ z.callerProgramId = s.callerProgramId ∧
      z.cpiBaselineMem = s.cpiBaselineMem ∧ z.linkedCalleeProgs = s.linkedCalleeProgs ∧
      z.callerSlotPrivileges = s.callerSlotPrivileges ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s.mem x) := by
  let b : Ptr := STACK_MEM_HI - 40
  have hAlloc : stackAlloc 40 s = .ok b { s with stackSp := b } := by
    unfold stackAlloc rawStackAlloc
    rw [hSp]
    rfl
  let z := (((({ s with stackSp := b }.writeU64 b s.slot).writeU64 (b + 8) s.epochStartTimestamp).writeU64
    (b + 16) s.epoch).writeU64 (b + 24) s.leaderScheduleEpoch).writeU64 (b + 32) s.unixTimestamp
  have hClk : sysGetClock b { s with stackSp := b } = .ok 0 z := by
    unfold sysGetClock
    have hNz : (b == 0) = false := by decide
    have hOk : (decide (b.toNat ≥ ACC_MEM_LO.toNat) || b.toNat % 8 != 0) = false := by decide
    simp only [hNz, hOk, Bool.false_eq_true, ↓reduceIte]
    rfl
  have hNW : ∀ k ∈ ([0, 8, 16, 24, 32] : List UInt64), (b + k).toNat + 8 ≤ 2 ^ 64 := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hHi : ∀ k ∈ ([0, 8, 16, 24, 32] : List UInt64),
      (b + k).toNat + (8 : UInt64).toNat ≤ STACK_MEM_HI.toNat := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hDisj (k : UInt64) (hk : k ∈ [8, 16, 24, 32]) : spansDisjoint (b + k) 8 b 8 := by
    unfold spansDisjoint
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    all_goals decide
  have hRead : z.readU64 (b + 0) = s.slot := by
    rw [u64_add_0]
    dsimp only [z]
    rw [readU64_writeU64_disjoint_span _ _ _ _ (hNW 32 (by simp)) (by decide) (hDisj 32 (by simp)),
      readU64_writeU64_disjoint_span _ _ _ _ (hNW 24 (by simp)) (by decide) (hDisj 24 (by simp)),
      readU64_writeU64_disjoint_span _ _ _ _ (hNW 16 (by simp)) (by decide) (hDisj 16 (by simp)),
      readU64_writeU64_disjoint_span _ _ _ _ (hNW 8 (by simp)) (by decide) (hDisj 8 (by simp)),
      SvmState.readU64_writeU64_same]
  have hOut (x : UInt64) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : z.mem x = s.mem x := by
    have hNot (k : UInt64) (hk : k ∈ [0, 8, 16, 24, 32]) : ¬ inSpan (b + k) 8 x := fun hIn => by
      unfold inSpan at hIn
      have := hHi k hk
      omega
    have hNot0 : ¬ inSpan b 8 x := by
      have := hNot 0 (by simp)
      rwa [u64_add_0] at this
    dsimp only [z]
    rw [mem_writeU64_outside_span _ _ _ _ (hNW 32 (by simp)) (hNot 32 (by simp)),
      mem_writeU64_outside_span _ _ _ _ (hNW 24 (by simp)) (hNot 24 (by simp)),
      mem_writeU64_outside_span _ _ _ _ (hNW 16 (by simp)) (hNot 16 (by simp)),
      mem_writeU64_outside_span _ _ _ _ (hNW 8 (by simp)) (hNot 8 (by simp)),
      mem_writeU64_outside_span _ _ _ _ (by decide) hNot0]
  refine ⟨z, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hOut⟩
  unfold getSlot
  exact (bind_ok_iff ..).mpr ⟨b, { s with stackSp := b }, hAlloc,
    (bind_ok_iff ..).mpr ⟨0, z, hClk, (bind_ok_iff ..).mpr ⟨(), z, rfl, by
      change SvmStep.ok (z.readU64 (b + 0)) z = .ok s.slot z
      rw [hRead]⟩⟩⟩

theorem zeroWords_exec (base : Ptr) :
    ∀ (k : Nat) (off nWords : UInt64) (s : SvmState), nWords.toNat = k →
      ∃ s', zeroWords base off nWords s = .ok () s' ∧
        s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.txDataAllocated = s.txDataAllocated ∧
        s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
        s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
        s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  intro k
  induction k with
  | zero =>
    intro off nWords s hk
    have hz : nWords = 0 := UInt64.toNat_inj.mp hk
    subst hz
    refine ⟨s, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold zeroWords
    rfl
  | succ m ih =>
    intro off nWords s hk
    have hNe : (nWords == 0) = false := beq_eq_false_iff_ne.mpr fun h => by
      rw [h] at hk
      exact Nat.noConfusion hk
    have hGe : (1 : UInt64) ≤ nWords := UInt64.le_iff_toNat_le.mpr (by
      change 1 ≤ nWords.toNat
      omega)
    have hSub : (nWords - 1).toNat = m := by
      rw [u64_sub_toNat_noWrap hGe]
      change nWords.toNat - 1 = m
      omega
    obtain ⟨s', h', hM⟩ := ih (off + 8) (nWords - 1) (s.writeU64 (base + off) 0) hSub
    refine ⟨s', ?_, hM⟩
    rw [zeroWords]
    simp only [hNe, Bool.false_eq_true, ↓reduceDIte]
    exact (bind_ok_iff ..).mpr ⟨(), s.writeU64 (base + off) 0, rfl, h'⟩

theorem pubkeyCopy_exec (dst src : Ptr) (s : SvmState) :
    ∃ s', pubkeyCopy dst src s = .ok () s' ∧
      s'.stackSp = s.stackSp ∧ s'.slot = s.slot ∧ s'.txDataAllocated = s.txDataAllocated ∧
      s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.cpiBaselineMem = s.cpiBaselineMem ∧ s'.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold pubkeyCopy
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem xferInputs_transport {s t : SvmState} {tp bTok tm esc bd : AccountView}
    {amt : UInt64} {dec : UInt8}
    (hH : t.cpiHandler = s.cpiHandler) (hTx : t.txDataAllocated = s.txDataAllocated)
    (hBs : t.cpiBaselineMem = none) (hLk : t.linkedCalleeProgs = s.linkedCalleeProgs)
    (hPr : t.callerSlotPrivileges = s.callerSlotPrivileges)
    (hMem : ∀ x, (inSpan tp 88 x ∨ inSpan bTok 253 x ∨ inSpan tm 170 x ∨ inSpan esc 253 x ∨
      inSpan bd 88 x) → t.mem x = s.mem x)
    (X : TransferInputs s tp bTok tm esc bd amt dec) :
    TransferInputs t tp bTok tm esc bd amt dec := by
  have ag {p w : UInt64} (hIn : ∀ x, inSpan p w x → t.mem x = s.mem x)
      {q : Ptr} {n : Nat} (hLo : p.toNat ≤ q.toNat) (hHi : q.toNat + n ≤ p.toNat + w.toNat)
      (hNW : q.toNat + n ≤ 2 ^ 64) : ∀ x, inSpanNat q n x → t.mem x = s.mem x := fun x hx =>
    hIn x (by
      unfold inSpanNat at hx
      unfold inSpan
      omega)
  have r8 {a : AccountView} {w : UInt64} (hIn : ∀ x, inSpan a w x → t.mem x = s.mem x)
      (hm : inAccMem a w.toNat) {off : UInt64} (ho : off.toNat < w.toNat) :
      t.mem (a + off) = s.mem (a + off) := by
    have h1 := hm.2
    have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact hIn (a + off) (by
      unfold inSpan
      omega)
  have r32 {a : AccountView} {w : UInt64} (hIn : ∀ x, inSpan a w x → t.mem x = s.mem x)
      (hm : inAccMem a w.toNat) {off : UInt64} (ho : off.toNat + 4 ≤ w.toNat) :
      t.readU32 (a + off) = s.readU32 (a + off) := by
    have h1 := hm.2
    have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU32_eq_of_mem_agree (by omega) (ag hIn (by omega) (by omega) (by omega))
  have r64 {a : AccountView} {w : UInt64} (hIn : ∀ x, inSpan a w x → t.mem x = s.mem x)
      (hm : inAccMem a w.toNat) {off : UInt64} (ho : off.toNat + 8 ≤ w.toNat) :
      t.readU64 (a + off) = s.readU64 (a + off) := by
    have h1 := hm.2
    have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readU64_eq_of_mem_agree (by omega) (ag hIn (by omega) (by omega) (by omega))
  have rPk {a : AccountView} {w : UInt64} (hIn : ∀ x, inSpan a w x → t.mem x = s.mem x)
      (hm : inAccMem a w.toNat) {off : UInt64} (ho : off.toNat + 32 ≤ w.toNat) :
      readPubkey t (a + off) = readPubkey s (a + off) := by
    have h1 := hm.2
    have hA : (a + off).toNat = a.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact readPubkey_eq_of_mem_agree (by omega) (ag hIn (by omega) (by omega) (by omega))
  have mTp : ∀ x, inSpan tp 88 x → t.mem x = s.mem x := fun x hx => hMem x (Or.inl hx)
  have mSrc : ∀ x, inSpan bTok 253 x → t.mem x = s.mem x := fun x hx => hMem x (Or.inr (Or.inl hx))
  have mTm : ∀ x, inSpan tm 170 x → t.mem x = s.mem x := fun x hx => hMem x (Or.inr (Or.inr (Or.inl hx)))
  have mDst : ∀ x, inSpan esc 253 x → t.mem x = s.mem x :=
    fun x hx => hMem x (Or.inr (Or.inr (Or.inr (Or.inl hx))))
  have mBd : ∀ x, inSpan bd 88 x → t.mem x = s.mem x :=
    fun x hx => hMem x (Or.inr (Or.inr (Or.inr (Or.inr hx))))
  have kSrc : accKey t bTok = accKey s bTok := rPk mSrc X.sourceSpan (off := 8) (by decide)
  have kTm : accKey t tm = accKey s tm := rPk mTm X.mintSpan (off := 8) (by decide)
  have kDst : accKey t esc = accKey s esc := rPk mDst X.destSpan (off := 8) (by decide)
  have kBd : accKey t bd = accKey s bd := rPk mBd X.authoritySpan (off := 8) (by decide)
  have k4 (a : AccountView) (ha : a ∈ [bTok, tm, esc, bd]) : accKey t a = accKey s a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact kSrc
    · exact kTm
    · exact kDst
    · exact kBd
  have dp (a : AccountView) (off : UInt64) : a.dataPtr + off = a + (88 + off) := by
    unfold AccountView.dataPtr
    rw [u64_add_assoc]
  exact
    { handler := hH.trans X.handler
      budget := hTx.symm ▸ X.budget
      tokenSpan := X.tokenSpan
      sourceSpan := X.sourceSpan
      mintSpan := X.mintSpan
      destSpan := X.destSpan
      authoritySpan := X.authoritySpan
      tokenKey := (rPk mTp X.tokenSpan (off := 8) (by decide)).trans X.tokenKey
      sourceOwner := (rPk mSrc X.sourceSpan (off := 40) (by decide)).trans X.sourceOwner
      mintOwner := (rPk mTm X.mintSpan (off := 40) (by decide)).trans X.mintOwner
      destOwner := (rPk mDst X.destSpan (off := 40) (by decide)).trans X.destOwner
      sourceSize := (r64 mSrc X.sourceSpan (off := 80) (by decide)).trans X.sourceSize
      mintSize := (r64 mTm X.mintSpan (off := 80) (by decide)).trans X.mintSize
      destSize := (r64 mDst X.destSpan (off := 80) (by decide)).trans X.destSize
      sourceWritable := by
        unfold SplTokenSpecs.accCallerWritable
        rw [hPr, r8 mSrc X.sourceSpan (off := 2) (by decide)]
        exact X.sourceWritable
      destWritable := by
        unfold SplTokenSpecs.accCallerWritable
        rw [hPr, r8 mDst X.destSpan (off := 2) (by decide)]
        exact X.destWritable
      mintInitialized := by
        rw [dp, r8 mTm X.mintSpan (off := 88 + 45) (by decide), ← dp]
        exact X.mintInitialized
      mintDecimals := by
        rw [dp, r8 mTm X.mintSpan (off := 88 + 44) (by decide), ← dp]
        exact X.mintDecimals
      sourceInitialized := by
        rw [dp, r8 mSrc X.sourceSpan (off := 88 + 108) (by decide), ← dp]
        exact X.sourceInitialized
      destInitialized := by
        rw [dp, r8 mDst X.destSpan (off := 88 + 108) (by decide), ← dp]
        exact X.destInitialized
      sourceMint := by
        rw [kTm]
        exact (rPk mSrc X.sourceSpan (off := 88) (by decide)).trans X.sourceMint
      destMint := by
        rw [kTm]
        exact (rPk mDst X.destSpan (off := 88) (by decide)).trans X.destMint
      sourceNonNative := by
        rw [dp, r32 mSrc X.sourceSpan (off := 88 + 109) (by decide), ← dp]
        exact X.sourceNonNative
      destNonNative := by
        rw [dp, r32 mDst X.destSpan (off := 88 + 109) (by decide), ← dp]
        exact X.destNonNative
      sourceAuthority := by
        rw [dp, rPk mSrc X.sourceSpan (off := 88 + 32) (by decide), ← dp, kBd]
        exact X.sourceAuthority
      noMatchingDelegate := by
        rw [dp bTok 72, r32 mSrc X.sourceSpan (off := 88 + 72) (by decide), ← dp bTok 72,
          dp bTok 76, rPk mSrc X.sourceSpan (off := 88 + 76) (by decide), ← dp bTok 76, kBd]
        exact X.noMatchingDelegate
      distinct := by
        rw [kSrc, kDst]
        exact X.distinct
      canonical := fun a ha b hb h => X.canonical a ha b hb ((k4 a ha).symm.trans (h.trans (k4 b hb)))
      balanceDisjoint := X.balanceDisjoint
      srcDstDisjoint := X.srcDstDisjoint
      debit := by
        unfold splBalance
        rw [dp, r64 mSrc X.sourceSpan (off := 88 + 64) (by decide), ← dp]
        exact X.debit
      credit := by
        unfold splBalance
        rw [dp, r64 mDst X.destSpan (off := 88 + 64) (by decide), ← dp]
        exact X.credit
      baseline := fun h => by
        rw [hBs] at h
        cases h
      directMode := hLk.symm ▸ X.directMode
      callerSlots := fun a ha => by
        have hc := X.callerSlots a ha
        exact ⟨hc.1, hc.2.1, hPr.symm ▸ hc.2.2⟩ }

end Percolator.Verify.TypedRewardOpenWitnessBidExec

#print axioms Percolator.Verify.TypedRewardOpenWitnessBidExec.xferInputs_transport
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessBidExec."
