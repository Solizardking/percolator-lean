import Percolator.Verify.PureTradeCore
import Percolator.Verify.AbstractCompanionSuite
import LeanSVM.Verify.TxForward
import LeanSVM.Verify.Hygiene

/-! Reduce-only admission (`AmmReducing`, `ammInvOf`, `parse_pure`), clock, math, and monad certificates. -/

namespace Percolator.Verify.AbstractReduceOnlySeq

open Percolator.Verify.PureTradeCore LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.TxForward
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.ExecAuto Percolator Percolator.OracleAmmMatcher
open Percolator.OracleAdapter Percolator.Verify.AbstractCompanionSuite

theorem core_reducing_trade_passes_margin (e : Env) (px : Nat) (w : World)
    (hpx : px = 0 ∨ px = (w.mkts e.j).markPrice) : imAfterClose e px w = some w :=
  hpx.elim (fun h => h ▸ by simp [imAfterClose]) (fun h => h ▸ by simp [imAfterClose])
def AmmReducing (s : SvmState) (portfolio : Ptr) (invSlot : UInt64) (mode takerLong : UInt8) : Prop :=
  let leg := portfolio + PflOff.headerSize + invSlot * PflOff.legStride
  let side := if invSlot < MAX_LEGS then s.readU8 (leg + LegOff.side) else SIDE_FLAT
  let inv := if invSlot < MAX_LEGS then s.readU64 (leg + LegOff.rawBasis) else 0
  let buying := (mode != 1 && takerLong != 0) || (mode == 1 && takerLong == 0)
  ((buying && side == SIDE_LONG && inv > 0) || (!buying && side == SIDE_SHORT && inv > 0)) = true
def ammInvOf (s : SvmState) (portfolio : Ptr) (invSlot : UInt64) : Nat :=
  (if invSlot < MAX_LEGS then s.readU64 (portfolio + PflOff.headerSize + invSlot * PflOff.legStride +
    LegOff.rawBasis) else 0).toNat
private theorem div128_p {hi lo d r : UInt64} {s s' : SvmState} (h : divU128By64 hi lo d s = .ok r s') : s' = s := by
  unfold divU128By64 at h
  svm_symexec +split h
  all_goals exact hpost
private theorem div128C_p {hi lo d r : UInt64} {s s' : SvmState}
    (h : divU128By64Ceil hi lo d s = .ok r s') : s' = s := by
  unfold divU128By64Ceil at h
  svm_symexec +split h using [div128_p]
  all_goals first | exact hpost | exact hs₁
private theorem sc64_p {v n r : UInt64} {s s' : SvmState} (h : scaleU64ToE6 v n s = .ok r s') : s' = s := by
  unfold scaleU64ToE6 at h
  svm_symexec +split h
  all_goals exact hpost
private theorem sc64C_p {v n r : UInt64} {s s' : SvmState} (h : scaleU64ToE6Ceil v n s = .ok r s') : s' = s := by
  unfold scaleU64ToE6Ceil at h
  svm_symexec +split h using [sc64_p]
  all_goals first | exact hpost | exact hs₁
theorem scale128_pure {hi lo n r : UInt64} {s s' : SvmState} (h : scaleU128ToE6 hi lo n s = .ok r s') : s' = s := by
  unfold scaleU128ToE6 at h
  svm_symexec +split h using [sc64_p, div128_p]
  all_goals first | exact hpost | exact hs₁
theorem parse_pure {feed : AccountView} {k o f : Ptr} {ft : UInt8} {pin st : Bool} {ma cs ct : UInt64}
    {r : UInt64 × UInt64} {s s' : SvmState}
    (h : parseOracleFeed feed k o f ft pin st ma cs ct s = .ok r s') : s' = s := by
  unfold parseOracleFeed at h
  svm_symexec +split h using [sc64_p, sc64C_p, scale128_pure, div128_p, div128C_p]
  all_goals first | exact hpost | exact hs₁ | exact (sc64C_p hscaleU64ToE6Ceil).trans hs₁ |
    exact (scale128_pure hscaleU128ToE6).trans hs₁ | exact (div128C_p hdivU128By64Ceil).trans hs₁ | cases h
theorem getClockSlotAndTs_exists (s : SvmState) (room : StackRoom s 41) (align : s.stackSp.toNat % 8 = 0) :
    ∃ t, getClockSlotAndTs s = .ok (s.slot, s.unixTimestamp) t ∧ StackStep s t 40 ∧
      MemStackOr s t (fun _ => False) := by
  have h1 := room.1
  have h2 := room.2
  have hn : (s.stackSp - 40).toNat = s.stackSp.toNat - 40 :=
    UInt64.toNat_sub_of_le s.stackSp 40 (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide) h1))
  have nz : s.stackSp - 40 ≠ 0 := fun h => by
    have hz := congrArg UInt64.toNat h
    change (s.stackSp - 40).toNat = 0 at hz
    omega
  have ha : (s.stackSp - 40).toNat % 8 = 0 := by omega
  have hb : (s.stackSp - 40).toNat + 40 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨r, t, cert, rfl, sp⟩ : TxExecution (fun _ => False) getClockSlotAndTs s
      (fun r t => r = (s.slot, s.unixTimestamp) ∧ t.stackSp = s.stackSp - 40) := by
    unfold getClockSlotAndTs
    svm_fwd
    simp_all only [UInt64.add_zero, show (40 + 7 &&& 18446744073709551608 : UInt64) = 40 from rfl, and_self]
  exact ⟨t, cert.run, by
    rw [StackStep, sp, hn]
    exact ⟨Nat.le_refl _, Nat.sub_le _ _⟩, cert.mem⟩
private theorem word_meta_clock {s t : SvmState} {r : UInt64 × UInt64} (lo : 40 ≤ s.stackSp.toNat)
    (run : getClockSlotAndTs s = .ok r t) : t.slot = s.slot ∧ t.epochStartTimestamp = s.epochStartTimestamp ∧
      t.epoch = s.epoch ∧ t.leaderScheduleEpoch = s.leaderScheduleEpoch ∧ t.unixTimestamp = s.unixTimestamp := by
  unfold getClockSlotAndTs at run
  svm_symexec run
  subst hs₁
  unfold sysGetClock at hclock
  split at hclock
  all_goals try split at hclock
  all_goals cases hclock
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl⟩
open LeanSVM.Math in
theorem fwd_mul (a b d : UInt64) (s : SvmState) (nz : d ≠ 0) (fits : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (lo : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    TxExecution (fun _ => False) (mulDiv64 a b d) s (fun r t => r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧
      s.stackSp.toNat - 8 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat) :=
  let ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz fits ⟨lo, hi⟩
  ⟨r, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ frame) step.2 (mulDiv64_preservesMeta a b d), val, step⟩
open LeanSVM.Math in
theorem fwd_mulCeil (a b d : UInt64) (s : SvmState) (nz : d ≠ 0) (fits : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64)
    (lo : 8 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) :
    TxExecution (fun _ => False) (mulDiv64Ceil a b d) s (fun r t => r.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧
      s.stackSp.toNat - 8 ≤ t.stackSp.toNat ∧ t.stackSp.toNat ≤ s.stackSp.toNat) :=
  let ⟨r, t, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nz fits ⟨lo, hi⟩
  ⟨r, t, TxExecState.of_meta run (MemStackOr.of_stack_writes _ frame) step.2 (mulDiv64Ceil_preservesMeta a b d),
    val, step⟩
theorem seq {α : Type} {m : SolanaM α} {f : α → SolanaM Unit} {s : SvmState} {Q : α → SvmState → Prop}
    {P : SvmState → Prop} (h : ∃ r t, m s = .ok r t ∧ Q r t) (k : ∀ r t, Q r t → ∃ u, f r t = .ok () u ∧ P u) :
    ∃ u, (m >>= f) s = .ok () u ∧ P u :=
  let ⟨_, _, run, q⟩ := h
  let ⟨u, run2, p⟩ := k _ _ q
  ⟨u, (bind_ok_iff ..).mpr ⟨_, _, run, run2⟩, p⟩
theorem clock_cert {s b : SvmState} {cs ct : UInt64} (lo : 41 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (align : s.stackSp.toNat % 8 = 0)
    (run : getClockSlotAndTs s = .ok (cs, ct) b) : cs = s.slot ∧ s.stackSp.toNat - 40 ≤ b.stackSp.toNat ∧
      b.stackSp.toNat ≤ s.stackSp.toNat ∧ TxExecState (fun _ => False) getClockSlotAndTs s (cs, ct) b := by
  obtain ⟨t, run', step, frame⟩ := getClockSlotAndTs_exists s ⟨lo, hi⟩ align
  cases run.symm.trans run'
  have m := word_meta_clock (by omega) run'
  exact ⟨rfl, step.1, step.2, ⟨run', frame, step.2, m.1, m.2.2.2.2, m.2.2.1⟩⟩
theorem mul_cert {a b d q : UInt64} {s t : SvmState} (lo : 8 ≤ s.stackSp.toNat)
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (run : LeanSVM.Math.mulDiv64 a b d s = .ok q t) :
    q.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ s.stackSp.toNat - 8 ≤ t.stackSp.toNat ∧
      t.stackSp.toNat ≤ s.stackSp.toNat ∧ TxExecState (fun _ => False) (LeanSVM.Math.mulDiv64 a b d) s q t := by
  obtain ⟨nz, hq, -⟩ := LeanSVM.Math.mulDiv64_ok_spec a b d q s t lo run
  obtain ⟨r, u, cert, hr, step⟩ := fwd_mul a b d s (fun h => absurd (h ▸ nz) (by decide))
    (by simpa only [floorMulDiv, hq] using q.toNat_lt) lo hi
  cases run.symm.trans cert.run
  exact ⟨hr, step.1, step.2, cert⟩
def FeedWith (s : SvmState) (slot : Ptr) (feed : AccountView) (p c : UInt64) (st : SvmState) : Prop :=
  ∃ b cs ct mc, getClockSlotAndTs s = .ok (cs, ct) b ∧ parseOracleFeed feed (slot + AmmSlotOff.feedAccount)
    (slot + AmmSlotOff.feedOwner) (slot + AmmSlotOff.feedId) (b.readU8 (slot + AmmSlotOff.feedType))
    ((b.readU8 (slot + AmmSlotOff.flags) &&& 1) != 0) false (b.readU64 (slot + AmmSlotOff.maxFeedAge)) cs ct b =
    .ok (p, c) b ∧ LeanSVM.Math.mulDiv64 p (b.readU64 (slot + AmmSlotOff.maxConfBps)) BPS_DEN b = .ok mc st ∧ c ≤ mc
theorem good_have {γ : Type} (F : γ) (body : γ → SolanaM Unit) (s : SvmState) (P : SvmState → Prop)
    (h : ∀ jp, jp = F → ∃ u, body jp s = .ok () u ∧ P u) : ∃ u, (have jp := F
      body jp) s = .ok () u ∧ P u := h F rfl
def Fr (s t : SvmState) (n : Nat) : Prop := StackStep s t n ∧ MemStackOr s t (fun _ => False)
theorem Fr.trans {s t u : SvmState} {n m : Nat} (a : Fr s t n) (b : Fr t u m) : Fr s u (n + m) :=
  ⟨a.1.trans b.1, MemStackOr.trans_same a.2 b.2⟩
theorem Fr.refl (s : SvmState) (n : Nat) : Fr s s n := ⟨StackStep.refl s n, MemStackOr.refl _ _⟩
theorem Fr.mono {s t : SvmState} {n m : Nat} (h : Fr s t n) (le : n ≤ m) :
    Fr s t m := ⟨⟨Nat.le_trans (Nat.sub_le_sub_left le _) h.1.1, h.1.2⟩, h.2⟩
theorem seq_mul {a b d : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit} {P : SvmState → Prop} (nz : d ≠ 0)
    (bound : floorMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8)
    (h : ∀ r t, Fr s t 8 → r.toNat = floorMulDiv a.toNat b.toNat d.toNat → ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (LeanSVM.Math.mulDiv64 a b d >>= K) s = .ok () u ∧ P u :=
  let ⟨_, _, run, val, _, step, frame, _⟩ := mulDiv64_succeeds_full a b d s nz bound room
  seq (Q := fun r t' => r.toNat = floorMulDiv a.toNat b.toNat d.toNat ∧ Fr s t' 8)
    ⟨_, _, run, val, step, fun x hx => frame x fun h => hx (Or.inl h)⟩ fun r t' q => h r t' q.2 q.1
theorem seq_mulCeil {a b d : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit} {P : SvmState → Prop} (nz : d ≠ 0)
    (bound : ceilMulDiv a.toNat b.toNat d.toNat < 2 ^ 64) (room : StackRoom s 8)
    (h : ∀ r t, Fr s t 8 → r.toNat = ceilMulDiv a.toNat b.toNat d.toNat → ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (LeanSVM.Math.mulDiv64Ceil a b d >>= K) s = .ok () u ∧ P u :=
  let ⟨_, _, run, val, _, step, frame, _⟩ := mulDiv64Ceil_succeeds_full a b d s nz bound room
  seq (Q := fun r t' => r.toNat = ceilMulDiv a.toNat b.toNat d.toNat ∧ Fr s t' 8)
    ⟨_, _, run, val, step, fun x hx => frame x fun h => hx (Or.inl h)⟩ fun r t' q => h r t' q.2 q.1
theorem seq_pure {α : Type} {v : α} {K : α → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : ∃ u, K v s = .ok () u ∧ P u) : ∃ u, (pure v >>= K) s = .ok () u ∧ P u := h
theorem seq_req {c : Bool} {e : UInt64} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop} (h : c = true)
    (k : ∃ u, f () s = .ok () u ∧ P u) : ∃ u, (SolanaM.require c e >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s) ⟨(), s, require_succeeds _ _ _ h, rfl⟩ fun _ _ ht => ht ▸ k
theorem seq_add {a b : UInt64} {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : a.toNat + b.toNat < 2 ^ 64) (k : ∃ u, f (a + b) s = .ok () u ∧ P u) :
    ∃ u, (checkedAdd64 a b >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = a + b ∧ t = s) ⟨_, s, checkedAdd64_succeeds a b s h, rfl, rfl⟩ fun _ _ ht => ht.1 ▸ ht.2 ▸ k
theorem seq_if {c : Prop} [Decidable c] {a b : SolanaM Unit} {s : SvmState} {P : SvmState → Prop} (h : c)
    (k : ∃ u, a s = .ok () u ∧ P u) : ∃ u, (if c then a else b) s = .ok () u ∧ P u := (ite_eq_left h) ▸ k
theorem seq_u {m : SolanaM Unit} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop} {Q : SvmState → Prop}
    (h : ∃ t, m s = .ok () t ∧ Q t) (k : ∀ t, Q t → ∃ u, f () t = .ok () u ∧ P u) : ∃ u, (m >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => Q t) (h.elim fun t q => ⟨(), t, q.1, q.2⟩) fun _ t q => k t q
theorem seq_ld {α : Type} {m : SolanaM α} {v : α} {f : α → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (h : m s = .ok v s) (k : ∃ u, f v s = .ok () u ∧ P u) : ∃ u, (m >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun r t => r = v ∧ t = s) ⟨v, s, h, rfl, rfl⟩ fun _ _ h => h.1 ▸ h.2 ▸ k
theorem seq_wr {m : SolanaM Unit} {W : Ptr → Prop} {s0 s t : SvmState} {K : Unit → SolanaM Unit} {P : SvmState → Prop}
    (run : m s = .ok () t) (wr : WritesWithin W m) (m0 : MemStackOr s0 s W)
    (h : MemStackOr s0 t W → ∃ u, K () t = .ok () u ∧ P u) : ∃ u, (m >>= K) s = .ok () u ∧ P u :=
  let ⟨u, run2, p⟩ := h (m0.trans_same (MemStackOr.of_acc_writesWithin wr run))
  ⟨u, (bind_ok_iff ..).mpr ⟨(), t, run, run2⟩, p⟩
theorem rd8 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64} (hv : SpanValid P sz)
    {off : UInt64} (fit : off.toNat + 1 ≤ sz.toNat) : x.readU8 (P + off) = s.readU8 (P + off) :=
  c.readU8_outside hv fit fun h => h
theorem rd16 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64} (hv : SpanValid P sz)
    {off : UInt64} (fit : off.toNat + 2 ≤ sz.toNat) : x.readU16 (P + off) = s.readU16 (P + off) :=
  have ⟨_, hNW, _⟩ := hv.field_noWrap fit
  DoStep.readU16_eq_of_mem_eq_outside hNW c fun _ hy h => h.elim (fun hl => absurd hy.1 (by omega)) id
theorem rd32 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64} (hv : SpanValid P sz)
    {off : UInt64} (fit : off.toNat + 4 ≤ sz.toNat) : x.readU32 (P + off) = s.readU32 (P + off) :=
  c.readU32_outside hv fit fun _ _ h => h
theorem rd64 {s x : SvmState} (c : MemStackOr s x (fun _ => False)) {P : Ptr} {sz : UInt64} (hv : SpanValid P sz)
    {off : UInt64} (fit : off.toNat + 8 ≤ sz.toNat) : x.readU64 (P + off) = s.readU64 (P + off) :=
  c.readU64_outside hv fit fun _ _ h => h
theorem gt_ne {x : UInt64} (h : x > 0) : x ≠ 0 := fun e => absurd (e ▸ h) (by decide)
theorem sub_le_nat {a b : UInt64} (h : b ≤ a) : (a - b).toNat ≤ a.toNat :=
  (UInt64.toNat_sub_of_le a b h) ▸ Nat.sub_le _ _
theorem ceilMulDiv_le_left (a b d : Nat) (h : b ≤ d) : ceilMulDiv a b d ≤ a := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [ceilMulDiv, ceilDiv]
  · have := ceilMulDiv_exact_sandwich a b d hd
    have := Nat.mul_le_mul_left a h
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right (a := d) ((Nat.succ_mul a d).symm ▸ by omega))
theorem ammSlot_in_context (ctx i : UInt64) (hv : SpanValid ctx AmmOff.size) (hi : i < MAX_LEGS) :
    let p := ctx + AmmOff.slotsBase + i * AmmOff.slotStride
    SpanValid p AmmOff.slotStride ∧ ∀ x, inSpan p AmmOff.slotStride x → inSpan ctx AmmOff.size x := by
  have hin : i.toNat < 8 := UInt64.lt_iff_toNat_lt.mp hi
  have hc : ctx.toNat + 1856 < 2 ^ 64 := hv.2
  have hp : (ctx + AmmOff.slotsBase + i * AmmOff.slotStride).toNat = ctx.toNat + 384 + i.toNat * 184 := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, AmmOff.slotsBase, AmmOff.slotStride, UInt64.toNat_ofNat,
      Nat.reducePow, Nat.reduceMod]
    omega
  have h1 := hv.1
  have hBnd : (ctx + AmmOff.slotsBase + i * AmmOff.slotStride).toNat + 184 < 2 ^ 64 := by omega
  refine ⟨⟨by omega, hBnd⟩, fun x hx => ?_⟩
  change _ ≤ x.toNat ∧ x.toNat < _ + 184 at hx
  change ctx.toNat ≤ x.toNat ∧ x.toNat < ctx.toNat + 1856
  omega

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlySeq."

end Percolator.Verify.AbstractReduceOnlySeq
