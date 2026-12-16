import Percolator.Verify.AbstractWindDownZeroPnlResolve

/-!
# General `sweepResolvedDust` Helpers (Issue #146 P1 #2)

Helper primitives (`SweepFits`, `add_ins_pair`, `add_rew_pair`, `sweep_buf_step`) for executing
`Core.Kernels.sweepResolvedDust` across all 8 authority combinations.
-/

namespace Percolator.Verify.TypedResolvedSweepHelpers

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto
open ChainLiveness TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs
open AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit AbstractWindDownComplete
open AbstractWindDownMulti TypedGeneralLiveness AbstractWindDownZeroPnlSweep AbstractWindDownZeroPnlResolve

/-- Unconditional arithmetic headroom for `sweepResolvedDust` across all 8 authority branches,
    derived directly from `GenesisBookInv` (via `ResidualSum`, `PoolBucketSum 0/1`, `MarketSums`,
    and `DexBucketsConserved`). -/
def SweepFits (D : Dex) (M : Market) : Prop :=
  M.realizedPool.toNat ≤ D.totalResidual.toNat ∧
  M.insurance.toNat ≤ D.totalInsurance.toNat ∧
  M.buffer.toNat ≤ D.totalBuffer.toNat ∧
  M.insurance.toNat + M.buffer.toNat + M.rewardAccrued.toNat ≤
    D.totalInsurance.toNat + D.totalBuffer.toNat + D.totalRewards.toNat ∧
  D.totalInsurance.toNat + D.totalBuffer.toNat + D.totalRewards.toNat + D.totalResidual.toNat < 2 ^ 64

theorem u64_add_toNat_lt {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

theorem u64_zero_of_not_pos' {x : UInt64} (h : ¬ x > 0) : x = 0 := by
  apply UInt64.toNat_inj.mp
  have h0 : ¬ 0 < x.toNat := fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt)
  rw [UInt64.toNat_zero]
  omega

theorem dm_frame_m {d m : Ptr} {sa sb : SvmState} {off wd : UInt64}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (fit : off.toNat + wd.toNat ≤ Market.size.toNat)
    (hw : StructMemWrites m [⟨off, wd⟩] sa sb) :
    Dex.read sb d = Dex.read sa d ∧
    MemStackOr sa sb (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
  ⟨Dex.read_eq_of_memStackOr dspan (struct_frame_span mspan fit hw fun _ h => h)
      (fun _ hx hy => disj _ hx hy),
    struct_frame_span mspan fit hw fun _ h => Or.inr h⟩

theorem dm_frame_d {d m : Ptr} {sa sb : SvmState} {off wd : UInt64}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (fit : off.toNat + wd.toNat ≤ Dex.size.toNat)
    (hw : StructMemWrites d [⟨off, wd⟩] sa sb) :
    Market.read sb m = Market.read sa m ∧
    MemStackOr sa sb (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
  ⟨Market.read_eq_of_memStackOr mspan (struct_frame_span dspan fit hw fun _ h => h)
      (fun _ hx hy => disj _ hy hx),
    struct_frame_span dspan fit hw fun _ h => Or.inl h⟩

theorem add_ins_pair {d m : Ptr} {s : SvmState} {D : Dex} {M : Market} {amt : UInt64}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (h1 : M.insurance.toNat + amt.toNat < 2 ^ 64)
    (h2 : D.totalInsurance.toNat + amt.toNat < 2 ^ 64) :
    ∃ s', (∀ (k : Unit → SolanaM Unit) {t}, k () s' = .ok () t →
        (do let _ ← Market.add_insurance m amt
            let _ ← Dex.add_totalInsurance d amt
            k ()) s = .ok () t) ∧
      Dex.read s' d = { D with totalInsurance := D.totalInsurance + amt } ∧
      Market.read s' m = { M with insurance := M.insurance + amt } ∧
      MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  obtain ⟨r1, s1, hk1⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.insuranceOff) (delta := amt) (s := s) (by
      change (Market.read s m).insurance.toNat + amt.toNat < 2 ^ 64
      rw [hM]
      exact h1)
  obtain ⟨rd1, -, -, -, w1⟩ := Market.read_after_add_insurance _ _ _ _ _ mspan hk1
  obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
  obtain ⟨r2, s2, hk2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalInsuranceOff) (delta := amt) (s := s1) (by
      change (Dex.read s1 d).totalInsurance.toNat + amt.toNat < 2 ^ 64
      rw [hD1, hD]
      exact h2)
  obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_add_totalInsurance _ _ _ _ _ dspan hk2
  obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
  exact ⟨s2, fun k _ hk => bind_step hk1 (bind_step hk2 hk), rd2.trans (by rw [hD1, hD]),
    hM2.trans (rd1.trans (hM ▸ rfl)), mf1.trans_same mf2⟩

theorem add_rew_pair {d m : Ptr} {s : SvmState} {D : Dex} {M : Market} {amt : UInt64}
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (h1 : M.rewardAccrued.toNat + amt.toNat < 2 ^ 64)
    (h2 : D.totalRewards.toNat + amt.toNat < 2 ^ 64) :
    ∃ s', (∀ (k : Unit → SolanaM Unit) {t}, k () s' = .ok () t →
        (do let _ ← Market.add_rewardAccrued m amt
            let _ ← Dex.add_totalRewards d amt
            k ()) s = .ok () t) ∧
      Dex.read s' d = { D with totalRewards := D.totalRewards + amt } ∧
      Market.read s' m = { M with rewardAccrued := M.rewardAccrued + amt } ∧
      MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  obtain ⟨r1, s1, hk1⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m)
    (off := Market.rewardAccruedOff) (delta := amt) (s := s) (by
      change (Market.read s m).rewardAccrued.toNat + amt.toNat < 2 ^ 64
      rw [hM]
      exact h1)
  obtain ⟨rd1, -, -, -, w1⟩ := Market.read_after_add_rewardAccrued _ _ _ _ _ mspan hk1
  obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
  obtain ⟨r2, s2, hk2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d)
    (off := Dex.totalRewardsOff) (delta := amt) (s := s1) (by
      change (Dex.read s1 d).totalRewards.toNat + amt.toNat < 2 ^ 64
      rw [hD1, hD]
      exact h2)
  obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_add_totalRewards _ _ _ _ _ dspan hk2
  obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
  exact ⟨s2, fun k _ hk => bind_step hk1 (bind_step hk2 hk), rd2.trans (by rw [hD1, hD]),
    hM2.trans (rd1.trans (hM ▸ rfl)), mf1.trans_same mf2⟩

def sweepBufProg (d m : Ptr) (hasInsAuth hasRewRec : Bool) : SolanaM Unit := do
  let __do_lift ← Core.Kernels.pubkeyIsZero (Market.ptr_bufferAuth m)
  have hasBufAuth : Bool := !__do_lift
  if (!hasBufAuth) = true then do
    let orphanBuf ← Market.get_buffer m
    if orphanBuf > 0 then
      if hasRewRec = true then do
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_rewardAccrued m orphanBuf
        let _ ← Dex.add_totalRewards d orphanBuf
        pure ()
      else if hasInsAuth = true then do
        Market.set_buffer m 0
        let _ ← Dex.sub_totalBuffer d orphanBuf
        let _ ← Market.add_insurance m orphanBuf
        let _ ← Dex.add_totalInsurance d orphanBuf
        pure ()
      else pure ()
    else pure ()
  else pure ()

theorem sweep_buf_step {d m : Ptr} {s : SvmState} {D : Dex} {M : Market}
    (hasInsAuth hasRewRec : Bool)
    (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
    (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (hD : Dex.read s d = D) (hM : Market.read s m = M)
    (hBuf : M.buffer.toNat ≤ D.totalBuffer.toNat)
    (hRew1 : hasRewRec = true → M.rewardAccrued.toNat + M.buffer.toNat < 2 ^ 64)
    (hRew2 : hasRewRec = true → D.totalRewards.toNat + M.buffer.toNat < 2 ^ 64)
    (hIns1 : hasRewRec = false → hasInsAuth = true → M.insurance.toNat + M.buffer.toNat < 2 ^ 64)
    (hIns2 : hasRewRec = false → hasInsAuth = true → D.totalInsurance.toNat + M.buffer.toNat < 2 ^ 64) :
    ∃ s', sweepBufProg d m hasInsAuth hasRewRec s = .ok () s' ∧
      (Dex.read s' d).magic = D.magic ∧
      (Market.read s' m).magic = M.magic ∧ (Market.read s' m).dex = M.dex ∧
      (Market.read s' m).status = M.status ∧ (Market.read s' m).totalPosPnl = M.totalPosPnl ∧
      (Market.read s' m).realizedPool = M.realizedPool ∧ (Market.read s' m).insFronted = M.insFronted ∧
      MemStackOr s s' (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) := by
  by_cases hBA : readPubkey s (Market.ptr_bufferAuth m) = Pubkey.zero
  · by_cases hpos : M.buffer > 0
    · cases hasRewRec
      · cases hasInsAuth
        · refine ⟨s, ?_, by rw [hD], by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM],
            by rw [hM], MemStackOr.refl _ _⟩
          refine bind_step (pubkeyIsZero_eq _ _) ?_
          simp only [hBA, decide_true, Bool.not_true, Bool.not_false, ↓reduceIte]
          refine bind_step (fieldRun Market.buffer hM) ?_
          simp only [hpos, ↓reduceIte, Bool.false_eq_true]
          rfl
        · let s1 := s.writeU64 (m + Market.bufferOff) 0
          obtain ⟨rd1, w1⟩ := Market.read_after_set_buffer m 0 s s1 mspan rfl
          obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
          have hM1 : Market.read s1 m = { M with buffer := 0 } := rd1.trans (hM ▸ rfl)
          obtain ⟨_, s2, hk2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
            (off := Dex.totalBufferOff) (delta := M.buffer) (s := s1) (by
              change M.buffer.toNat ≤ (Dex.read s1 d).totalBuffer.toNat
              rw [hD1, hD]
              exact hBuf)
          obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ dspan hk2
          obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
          have hD2 : Dex.read s2 d = { D with totalBuffer := D.totalBuffer - M.buffer } :=
            rd2.trans (by rw [hD1, hD])
          obtain ⟨s3, hr3, hD3, hM3, mf3⟩ := add_ins_pair dspan mspan disj hD2 (hM2.trans hM1)
            (hIns1 rfl rfl) (hIns2 rfl rfl)
          refine ⟨s3, ?_, by rw [hD3], by rw [hM3], by rw [hM3], by rw [hM3], by rw [hM3], by rw [hM3],
            by rw [hM3], (mf1.trans_same mf2).trans_same mf3⟩
          refine bind_step (pubkeyIsZero_eq _ _) ?_
          simp only [hBA, decide_true, Bool.not_true, Bool.not_false, ↓reduceIte]
          refine bind_step (fieldRun Market.buffer hM) ?_
          simp only [hpos, ↓reduceIte, Bool.false_eq_true]
          exact bind_step rfl (bind_step hk2 (hr3 (fun _ => pure ()) rfl))
      · let s1 := s.writeU64 (m + Market.bufferOff) 0
        obtain ⟨rd1, w1⟩ := Market.read_after_set_buffer m 0 s s1 mspan rfl
        obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
        have hM1 : Market.read s1 m = { M with buffer := 0 } := rd1.trans (hM ▸ rfl)
        obtain ⟨_, s2, hk2⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d)
          (off := Dex.totalBufferOff) (delta := M.buffer) (s := s1) (by
            change M.buffer.toNat ≤ (Dex.read s1 d).totalBuffer.toNat
            rw [hD1, hD]
            exact hBuf)
        obtain ⟨rd2, -, -, -, w2⟩ := Dex.read_after_sub_totalBuffer _ _ _ _ _ _ dspan hk2
        obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
        have hD2 : Dex.read s2 d = { D with totalBuffer := D.totalBuffer - M.buffer } :=
          rd2.trans (by rw [hD1, hD])
        obtain ⟨s3, hr3, hD3, hM3, mf3⟩ := add_rew_pair dspan mspan disj hD2 (hM2.trans hM1)
          (hRew1 rfl) (hRew2 rfl)
        refine ⟨s3, ?_, by rw [hD3], by rw [hM3], by rw [hM3], by rw [hM3], by rw [hM3], by rw [hM3],
          by rw [hM3], (mf1.trans_same mf2).trans_same mf3⟩
        refine bind_step (pubkeyIsZero_eq _ _) ?_
        simp only [hBA, decide_true, Bool.not_true, Bool.not_false, ↓reduceIte]
        refine bind_step (fieldRun Market.buffer hM) ?_
        simp only [hpos, ↓reduceIte]
        exact bind_step rfl (bind_step hk2 (hr3 (fun _ => pure ()) rfl))
    · refine ⟨s, ?_, by rw [hD], by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM],
        by rw [hM], MemStackOr.refl _ _⟩
      refine bind_step (pubkeyIsZero_eq _ _) ?_
      simp only [hBA, decide_true, Bool.not_true, Bool.not_false, ↓reduceIte]
      refine bind_step (fieldRun Market.buffer hM) ?_
      simp only [hpos, ↓reduceIte]
      rfl
  · refine ⟨s, ?_, by rw [hD], by rw [hM], by rw [hM], by rw [hM], by rw [hM], by rw [hM],
      by rw [hM], MemStackOr.refl _ _⟩
    refine bind_step (pubkeyIsZero_eq _ _) ?_
    simp only [hBA, decide_false, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

#print axioms sweep_buf_step

end Percolator.Verify.TypedResolvedSweepHelpers

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedResolvedSweepHelpers."
