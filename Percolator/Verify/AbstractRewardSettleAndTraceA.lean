import Percolator.Verify.AbstractRewardClaimTailE
import Percolator.Verify.TypedRewardModuleSpecs
import LeanSVM.Verify.SplTransferAuto
import LeanSVM.Verify.DispatchFrameTactic
/-!
Permissionless compiled `SettleEpoch` existence, exact accounting, and memory framing.
The trace invariant is developed separately. The runtime routes SettleEpoch at opcode 3.
-/
namespace Percolator.Verify.AbstractRewardSettleAndTrace
open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.SvmPeel LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.RewardModule Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractRewardClaimExists
open Percolator.Verify.AbstractRewardClaimTail
/-- `getSlot` succeeds at the current slot under stack room, and is stack confined. -/
theorem getSlot_succeeds (s : SvmState) (hSp : StackRoom s 41)
    (hAlign : s.stackSp.toNat % 8 = 0) :
    ∃ t, getSlot s = .ok s.slot t ∧ Fr s t 40 ∧ TailMeta s t ∧ t.slot = s.slot := by
  obtain ⟨t, hClk, hFr, hSp', -⟩ := SlotFrameAuto.getClockSlot_succeeds s hSp hAlign
  obtain ⟨hs1, hs2⟩ := hSp
  have hFull : getSlot s = .ok s.slot t := by
    unfold getClockSlot getClock at hClk
    rcases (bind_ok_iff ..).mp hClk with ⟨buf, s1, hAlloc, h2⟩
    rcases (bind_ok_iff ..).mp h2 with ⟨rc, s2, hSys, h3⟩
    rcases (bind_ok_iff ..).mp h3 with ⟨_, s3, hReq, hLd⟩
    unfold SolanaM.require at hReq
    by_cases hrc : (rc == 0) = true
    · rw [ite_eq_left hrc] at hReq
      cases hReq
      exact (bind_ok_iff ..).mpr ⟨buf, s1, hAlloc, (bind_ok_iff ..).mpr ⟨rc, s2, hSys,
        (bind_ok_iff ..).mpr ⟨(), s2, by simp [SolanaM.require, hrc, SolanaM.pure],
          by simpa [loadU64, UInt64.add_zero] using hLd⟩⟩⟩
    · simp [hrc] at hReq
  exact ⟨t, hFull, ⟨⟨by omega, by omega⟩, fun x hx => hFr.memEq x (Nat.le_of_not_gt fun h => hx (Or.inl h)) id⟩,
    ⟨hFr.cpiEq, hFr.progEq, hFr.txAllocEq, hFr.privEq, hFr.baseEq, hFr.linkEq⟩, hFr.slotEq⟩
private theorem ite_lt_toNat (a b : UInt64) :
    (if a < b then b else a).toNat = max b.toNat a.toNat := by
  split
  all_goals u64_arith
private theorem ite_gt_toNat (a b : UInt64) :
    (if a > b then b else a).toNat = min b.toNat a.toNat := by
  split
  all_goals u64_arith
private theorem rate_up_toNat (prevRate : UInt64) :
    (if prevRate ≥ (MAX_RATE_E6 >>> 1) then MAX_RATE_E6 else prevRate <<< 1).toNat =
      min 1_000_000_000_000 (prevRate.toNat * 2) := by
  have hSh : (MAX_RATE_E6 >>> 1).toNat = 500_000_000_000 := by decide
  have hMax : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  split
  · u64_arith
  · have hLt : prevRate.toNat * 2 < 2 ^ 64 := by u64_arith
    rw [UInt64ArithAuto.toNat_shiftLeft_exact (x := prevRate) (k := 1) hLt]
    show prevRate.toNat * 2 = _
    u64_arith
private theorem rate_mulDiv_bound {Q B : UInt64} (hQ : 0 < Q.toNat) (hq : ¬ B / Q ≥ 1_000_000) :
    floorMulDiv B.toNat POS_SCALE.toNat Q.toNat < 2 ^ 64 := by
  have hh := mt UInt64.le_iff_toNat_le.mpr hq
  rw [UInt64.toNat_div, show (1_000_000 : UInt64).toNat = 1_000_000 by rfl] at hh
  have hlt : B.toNat < 1_000_000 * Q.toNat := (Nat.div_lt_iff_lt_mul hQ).mp (by omega)
  show B.toNat * 1_000_000 / Q.toNat < 2 ^ 64
  exact Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hQ).mpr (by omega : _ < 1_000_000_000_000 * Q.toNat))
    (by decide)
private theorem rate_qmin_iff (B Bvirt : UInt64) (hBv3 : Bvirt.toNat + 3 < 2 ^ 64) :
    (decide (B > 0) && decide (B ≥ (Bvirt + 3) >>> 2)) = true ↔
      B.toNat > 0 ∧ B.toNat * 4 ≥ Bvirt.toNat := by
  have hQmin : ((Bvirt + 3) >>> (2 : UInt64)).toNat = (Bvirt.toNat + 3) / 4 := by
    rw [UInt64ArithAuto.toNat_shiftRight, u64_add_toNat_noWrap hBv3,
      show (3 : UInt64).toNat = 3 from rfl, show (2 : UInt64).toNat % 64 = 2 from rfl]
  have hdiv4 := Nat.div_add_mod (Bvirt.toNat + 3) 4
  have hmod4 := Nat.mod_lt (Bvirt.toNat + 3) (by decide : 0 < 4)
  simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero,
    ge_iff_le, UInt64.le_iff_toNat_le, hQmin]
  omega
/-- The compiled reserve-rate update succeeds under 8 bytes of stack room and its value is
exactly `nextReserveRateNat`, with a stack-confined frame. -/
theorem nextReserveRate_succeeds (prevRate Q B Bvirt : UInt64) (s : SvmState)
    (hSp : StackRoom s 8) (hBv3 : Bvirt.toNat + 3 < 2 ^ 64) :
    ∃ r t, nextReserveRateU64 prevRate Q B Bvirt s = .ok r t ∧
      r.toNat = nextReserveRateNat prevRate.toNat Q.toNat B.toNat Bvirt.toNat ∧
      Fr s t 8 ∧ TailMeta s t := by
  have hMin : MIN_RATE_E6.toNat = 1_000 := rfl
  have hMax : MAX_RATE_E6.toNat = 1_000_000_000_000 := rfl
  have hPure : Fr s s 8 ∧ TailMeta s s := ⟨Fr.refl s 8, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  have hCond1 : (B ≥ Bvirt && B > 0 && Q > 0) = true ↔ B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0 := by
    simp [Bool.and_eq_true, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, and_assoc]
  unfold nextReserveRateU64
  by_cases hc : (B ≥ Bvirt && B > 0 && Q > 0) = true
  · rw [ite_eq_left hc]
    obtain ⟨hBv, hB, hQ⟩ := hCond1.mp hc
    by_cases hq : B / Q ≥ 1_000_000
    · rw [ite_eq_left hq]
      refine ⟨_, s, rfl, ?_, hPure⟩
      have h1 := (Nat.le_div_iff_mul_le hQ).mp
        (by simpa [UInt64.le_iff_toNat_le, UInt64.toNat_div] using hq : 1_000_000 ≤ B.toNat / Q.toNat)
      have hCleared := (Nat.le_div_iff_mul_le hQ).mpr (by omega : 1_000_000_000_000 * Q.toNat ≤ B.toNat * 1_000_000)
      rw [nextReserveRateNat, ite_eq_left (hCond1.mp hc), rate_up_toNat]
      dsimp only
      omega
    · rw [ite_eq_right hq]
      obtain ⟨cr, t, hcr, hval, -, step, frame, -⟩ :=
        mulDiv64_succeeds_full B POS_SCALE Q s (fun hz => by simp [hz] at hQ) (rate_mulDiv_bound hQ hq) hSp
      refine ⟨_, t, (bind_ok_iff ..).mpr ⟨cr, t, hcr, rfl⟩, ?_,
        ⟨step, fun x hx => frame x (fun h => hx (Or.inl h))⟩, ?_⟩
      · rw [nextReserveRateNat, ite_eq_left (hCond1.mp hc)]
        dsimp only
        rw [ite_gt_toNat, ite_lt_toNat, hMin, rate_up_toNat, hval, show POS_SCALE.toNat = 1_000_000 by rfl]
        rfl
      · rcases mulDiv64_state_eq B POS_SCALE Q cr s t hcr with rfl | rfl
        all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hNot1 : ¬ (B.toNat ≥ Bvirt.toNat ∧ B.toNat > 0 ∧ Q.toNat > 0) := mt hCond1.mpr hc
    have hQ := rate_qmin_iff B Bvirt hBv3
    by_cases hc2 : B.toNat > 0 ∧ B.toNat * 4 ≥ Bvirt.toNat
    · refine ⟨if prevRate < MIN_RATE_E6 then MIN_RATE_E6
        else if prevRate > MAX_RATE_E6 then MAX_RATE_E6 else prevRate, s, ?_, ?_, hPure⟩
      · rw [ite_eq_right hc, ite_eq_left (hQ.mpr hc2)]
        repeat' split
        all_goals simp [Pure.pure, SolanaM.pure]
      · rw [nextReserveRateNat, ite_eq_right hNot1, ite_eq_left hc2]
        repeat' split
        all_goals u64_arith
    · refine ⟨if prevRate >>> 1 < MIN_RATE_E6 then MIN_RATE_E6 else prevRate >>> 1, s, ?_, ?_, hPure⟩
      · rw [ite_eq_right hc, ite_eq_right (mt hQ.mp hc2)]
        split
        all_goals simp [Pure.pure, SolanaM.pure]
      · rw [nextReserveRateNat, ite_eq_right hNot1, ite_eq_right hc2, ite_lt_toNat, hMin,
          UInt64ArithAuto.toNat_shiftRight]
        rfl
/-- `storeU8` sequential composition, mirroring `seq_w64`. -/
theorem seq_w8 {p o : UInt64} {v : UInt8} {f : Unit → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (k : ∃ u, f () (s.writeU8 (p + o) v) = .ok () u ∧ P u) :
    ∃ u, (storeU8 p o v >>= f) s = .ok () u ∧ P u :=
  seq (Q := fun _ t => t = s.writeU8 (p + o) v) ⟨(), _, rfl, rfl⟩ fun _ _ h => h ▸ k
theorem seq_ld64 {p o v : UInt64} {f : UInt64 → SolanaM Unit}
    {s : SvmState} {P : SvmState → Prop} (h : s.readU64 (p + o) = v)
    (k : ∃ u, f v s = .ok () u ∧ P u) : ∃ u, (loadU64 p o >>= f) s = .ok () u ∧ P u :=
  seq_ld (h ▸ (rfl : loadU64 p o s = .ok (s.readU64 (p + o)) s)) k
theorem seq_ld8 {p o : UInt64} {v : UInt8} {f : UInt8 → SolanaM Unit}
    {s : SvmState} {P : SvmState → Prop} (h : s.readU8 (p + o) = v)
    (k : ∃ u, f v s = .ok () u ∧ P u) : ∃ u, (loadU8 p o >>= f) s = .ok () u ∧ P u :=
  seq_ld (h ▸ (rfl : loadU8 p o s = .ok (s.readU8 (p + o)) s)) k
theorem sp_sub_dp {a : AccountView} {off : UInt64} {sz maxSz : Nat}
    (hFit : off.toNat + sz ≤ maxSz) (hnw : a.toNat + 88 + maxSz < 2 ^ 64)
    {x : Ptr} (hx : Sp (a.dataPtr + off) sz x) : Sp a.dataPtr maxSz x := by
  have hd := dp_nat a (by omega)
  have ho := dp_add a off (by omega)
  unfold Sp at hx ⊢
  omega
/-- Sequential composition for `getSlot`: the slot is the entry slot and the frame plus
CPI metadata are kept, with only stack writes. -/
theorem seq_getSlot {f : UInt64 → SolanaM Unit} {s : SvmState} {P : SvmState → Prop}
    (hSp : StackRoom s 41) (hAlign : s.stackSp.toNat % 8 = 0)
    (k : ∀ t, Fr s t 40 → TailMeta s t → t.slot = s.slot →
      ∃ u, f s.slot t = .ok () u ∧ P u) :
    ∃ u, (getSlot >>= f) s = .ok () u ∧ P u := by
  obtain ⟨t, run, fr, mt, hs⟩ := getSlot_succeeds s hSp hAlign
  exact seq (Q := fun r t' => r = s.slot ∧ Fr s t' 40 ∧ TailMeta s t' ∧ t'.slot = s.slot)
    ⟨s.slot, t, run, rfl, fr, mt, hs⟩ fun _ t' q => q.1.symm ▸ k t' q.2.1 q.2.2.1 q.2.2.2
/-- Sequential composition for the pure reserve-rate update, keeping frame and metadata. -/
theorem seq_nextRate {prev Q B Bv : UInt64} {s : SvmState} {K : UInt64 → SolanaM Unit}
    {P : SvmState → Prop} (room : StackRoom s 8) (hBv3 : Bv.toNat + 3 < 2 ^ 64)
    (h : ∀ r t, Fr s t 8 → TailMeta s t →
      r.toNat = nextReserveRateNat prev.toNat Q.toNat B.toNat Bv.toNat →
      ∃ u, K r t = .ok () u ∧ P u) :
    ∃ u, (nextReserveRateU64 prev Q B Bv >>= K) s = .ok () u ∧ P u := by
  obtain ⟨r, t, run, val, fr, mt⟩ := nextReserveRate_succeeds prev Q B Bv s room hBv3
  exact seq (Q := fun r t' => r.toNat = nextReserveRateNat prev.toNat Q.toNat B.toNat Bv.toNat ∧
      Fr s t' 8 ∧ TailMeta s t')
    ⟨r, t, run, val, fr, mt⟩ fun r t' q => h r t' q.2.1 q.2.2 q.1
/-- Memory frame relative to an entry state, outside an explicit write predicate. -/
def FrW (t z : SvmState) (W : Ptr → Prop) : Prop :=
  ∀ x, ¬ W x → z.mem x = t.mem x
theorem FrW.mono {t z : SvmState} {W V : Ptr → Prop} (h : FrW t z W) (sub : ∀ x, W x → V x) :
    FrW t z V :=
  fun x hx => h x fun hw => hx (sub x hw)
theorem FrW.trans {t z u : SvmState} {W : Ptr → Prop} (a : FrW t z W) (b : FrW z u W) :
    FrW t u W :=
  fun x hx => (b x hx).trans (a x hx)
/-- A stack-confined step is a `FrW` outside stack memory. -/
theorem FrW.ofFr {s t : SvmState} {n : Nat} (h : Fr s t n) :
    FrW s t (fun x => x.toNat < STACK_MEM_HI.toNat) :=
  fun x hx => h.2 x fun hh => hh.elim hx id
theorem FrW.w64 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a v : UInt64)
    (nw : a.toNat + 8 < 2 ^ 64) (_hw : ∀ x, Sp a 8 x → W x ∨ Sp a 8 x) :
    FrW t (z.writeU64 a v) (fun x => W x ∨ Sp a 8 x) :=
  fun x hx => (CPI.mem_writeU64_outside_nat z a x v nw (by
    have hs : ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) := fun hs => hx (Or.inr hs)
    omega)).trans (h x fun hw2 => hx (Or.inl hw2))
theorem FrW.w8 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64) (v : UInt8)
    (_hw : ∀ x, Sp a 1 x → W x ∨ Sp a 1 x) :
    FrW t (z.writeU8 a v) (fun x => W x ∨ Sp a 1 x) :=
  fun x hx => (mem_writeU8_outside z a x v fun hs => hx (Or.inr hs)).trans
    (h x fun hw2 => hx (Or.inl hw2))
theorem FrW.rd64 {t z : SvmState} {W : Ptr → Prop} (h : FrW t z W) (a : UInt64)
    (nw : a.toNat + 8 ≤ 2 ^ 64) (hd : ∀ x, Sp a 8 x → ¬ W x) : z.readU64 a = t.readU64 a :=
  readU64_eq_of_mem_agree nw fun x hx => h x (hd x hx)
/-- Saturated addition on naturals: the high-water mark caps at `2 ^ 64 - 1`. -/
theorem satAdd64_toNat (a b : UInt64) :
    (RewardModule.satAdd64 a b).toNat = min (2 ^ 64 - 1) (a.toNat + b.toNat) := by
  show UInt64.toNat (if a + b < a then _ else _) = _
  split
  all_goals u64_arith
/-- `nextCursor` transport across states agreeing on the account header bytes. -/
theorem nextCursor_congr {z1 z2 : SvmState} {tp : AccountView} {v : Ptr}
    (h : AccountView.nextCursor tp z1 = .ok v z1)
    (h8 : z2.readU8 tp = z1.readU8 tp)
    (h64 : z2.readU64 (tp + ABI.accDataLenOffset) = z1.readU64 (tp + ABI.accDataLenOffset)) :
    AccountView.nextCursor tp z2 = .ok v z2 := by
  obtain ⟨-, hv⟩ := (nextCursor_ok_iff tp v z1 z1).mp h
  exact (nextCursor_ok_iff tp v z2 z2).mpr ⟨rfl, by rw [hv, h8, h64]⟩
/-- Serialized geometry of the seven settle accounts, in order. -/
structure GeoS (cfg ep au esc tm tp sink : AccountView) : Prop where
  o0 : cfg.toNat + 488 ≤ ep.toNat
  o1 : ep.toNat + 200 ≤ au.toNat
  o2 : au.toNat + 88 ≤ esc.toNat
  o3 : esc.toNat + 253 ≤ tm.toNat
  o4 : tm.toNat + 170 ≤ tp.toNat
  o5 : tp.toNat + 88 ≤ sink.toNat
  hi : STACK_MEM_HI.toNat ≤ cfg.toNat
  nw : sink.toNat + 152 < 2 ^ 64
/-- Every byte the settle tail may write: stack, the cfg and epoch spans, and the
target escrow, mint, and burn sink token spans touched by the burn CPI. -/
def Wsettle (cfg ep esc tm sink : AccountView) (x : Ptr) : Prop :=
  x.toNat < STACK_MEM_HI.toNat ∨ Sp cfg.dataPtr 400 x ∨ Sp ep.dataPtr 112 x ∨
    Sp esc.dataPtr 165 x ∨ Sp tm.dataPtr 82 x ∨ Sp sink.dataPtr 165 x
end Percolator.Verify.AbstractRewardSettleAndTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardSettleAndTrace."
