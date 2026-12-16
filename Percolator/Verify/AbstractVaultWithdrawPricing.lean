import Percolator.Verify.AbstractVaultAmmRewards
import LeanSVM.Verify.SharePoolAuto
import LeanSVM.Verify.SymExec
import LeanSVM.Verify.Hygiene

/-! Withdrawal economics. A request fixes a ceiling on the live claim. Neither
    the ceiling nor the IM test depends on the number of serialized markets. -/

namespace Percolator.Verify.AbstractVaultWithdrawPricing

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault

structure Quote where
  burn : UInt64
  total : UInt64
  capital : UInt64
  pending : UInt64
  snapshot : UInt64
  delay : UInt64

def prorate (n value d : UInt64) : UInt64 := UInt64.ofNat (floorMulDiv n.toNat value.toNat d.toNat)

def Quote.live (q : Quote) := prorate q.burn q.capital q.total

def Quote.limit (q : Quote) (live : UInt64) : UInt64 :=
  if q.delay == 0 then live else min live (prorate q.burn q.snapshot q.pending)

def Quote.payout (q : Quote) := q.limit q.live

theorem prorate_nat {n d : UInt64} (hd : n ≤ d) (v : UInt64) :
    (prorate n v d).toNat = floorMulDiv n.toNat v.toNat d.toNat := by
  exact UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt
    (Nat.lt_of_le_of_lt (floorMulDiv_le_right _ _ _ (UInt64.le_iff_toNat_le.mp hd)) v.toNat_lt))

theorem Quote.immediate {q : Quote} (h : q.delay = 0) : q.payout = q.live := by
  simp [payout, limit, h]

theorem Quote.delayed {q : Quote} (h : q.delay > 0) :
    q.payout = min q.live (prorate q.burn q.snapshot q.pending) := by
  simp [payout, limit, UInt64.pos_iff_ne_zero.mp h]

theorem Quote.drain {q : Quote} (h : q.delay > 0) (hp : q.pending > 0) (hd : q.burn = q.pending) :
    q.payout = min q.live q.snapshot := by
  rw [delayed h, hd]
  have pos : 0 < q.pending.toNat := UInt64.lt_iff_toNat_lt.mp hp
  simp only [prorate, floorMulDiv, Nat.mul_div_cancel_left _ pos, UInt64.ofNat_toNat]

private theorem cap_le (a b : UInt64) : (if a ≤ b then a else b) ≤ a := by
  split
  · exact UInt64.le_refl _
  · exact UInt64.le_of_lt (UInt64.not_le.mp ‹_›)

theorem Quote.le_live (q : Quote) : q.payout ≤ q.live := by
  unfold payout limit
  split
  · exact UInt64.le_refl _
  · exact cap_le _ _

/-- The compiled queue also enforces the ceiling without any assumption on scratch space. -/
theorem queued_payout_le_live {rData delay burn live slot payout : UInt64} {s t : SvmState}
    (run : pvQueuedPayout rData delay burn live slot s = .ok payout t) : payout ≤ live := by
  unfold pvQueuedPayout at run
  split at run
  · unfold pvExitCapLimit at run
    svm_symexec run 6
    obtain ⟨bound, _, _, last⟩ := step_bind run
    rw [((pure_ok_iff ..).mp last).1]
    exact cap_le live bound
  · rw [((pure_ok_iff ..).mp run).1]
    exact UInt64.le_refl _

structure SpotLeg where
  status : UInt8
  mark : Nat
  feed : Nat
  quantity : Nat
  long : Bool

def SpotLeg.adverse (l : SpotLeg) : Nat :=
  if l.status = STATUS_WINDDOWN ∨ l.status = STATUS_RESOLVED then 0
  else (if l.long then l.mark - l.feed else l.feed - l.mark) * l.quantity / POS_SCALE.toNat

def SpotLeg.aligned (l : SpotLeg) :=
  l.status = STATUS_WINDDOWN ∨ l.status = STATUS_RESOLVED ∨ l.status = STATUS_ACTIVE ∧ l.mark = l.feed

def spotEquity (credited : Nat) (legs : List SpotLeg) := credited - (legs.map SpotLeg.adverse).sum

theorem SpotLeg.no_loss {l : SpotLeg} (ha : l.aligned) : l.adverse = 0 := by
  rcases ha with hw | hr | ⟨_, eq⟩
  · exact ite_eq_left (Or.inl hw)
  · exact ite_eq_left (Or.inr hr)
  · simp [adverse, eq]

theorem spot_equity_eq_mark_nav (credited : Nat) (legs : List SpotLeg)
    (ha : ∀ l ∈ legs, l.aligned) : spotEquity credited legs = credited := by
  induction legs with
  | nil => rfl
  | cons l ls ih =>
    simpa only [spotEquity, List.map_cons, List.sum_cons, SpotLeg.no_loss (ha l List.mem_cons_self),
      Nat.zero_add] using ih (fun x h => ha x (List.mem_cons_of_mem _ h))

def PoolBounds (burn total equity payout : Nat) : Prop :=
  payout * total ≤ burn * equity ∧ (total - burn) * equity ≤ total * (equity - payout)

theorem withdrawal_pool_bounds (burn total equity payout : Nat) (_ht : 0 < total)
    (hb : burn ≤ total) (hp : payout ≤ burn * equity / total) : PoolBounds burn total equity payout :=
  ⟨Nat.le_trans (Nat.mul_le_mul_right total hp) (Nat.div_mul_le_self _ _),
    by simpa only [Nat.mul_comm equity, Nat.mul_comm (equity - payout)] using
      SharePoolAuto.withdraw_capped_nonDilutive hb hp⟩

theorem Quote.bounds (q : Quote) (ht : 0 < q.total.toNat) (hb : q.burn ≤ q.total) :
    PoolBounds q.burn.toNat q.total.toNat q.capital.toNat q.payout.toNat :=
  withdrawal_pool_bounds _ _ _ _ ht (UInt64.le_iff_toNat_le.mp hb)
    (Nat.le_trans (UInt64.le_iff_toNat_le.mp q.le_live) (Nat.le_of_eq (prorate_nat hb _)))

theorem compiled_pricing_le_spot_equity
    {cap burn total live delay payout rData slot : UInt64} {sA sB : SvmState}
    (ht : 0 < total.toNat) (hb : burn.toNat ≤ total.toNat)
    (hzero : cap = 0 → live = 0)
    (hprice : cap ≠ 0 → live.toNat = burn.toNat * cap.toNat / total.toNat)
    (queue : pvQueuedPayout rData delay burn live slot sA = .ok payout sB)
    (legs : List SpotLeg) (ha : ∀ l ∈ legs, l.aligned) :
    let equity := spotEquity cap.toNat legs
    equity = cap.toNat ∧ PoolBounds burn.toNat total.toNat equity payout.toNat := by
  simp only [spot_equity_eq_mark_nav _ _ ha, true_and]
  apply withdrawal_pool_bounds _ _ _ _ ht hb
  apply Nat.le_trans (UInt64.le_iff_toNat_le.mp (queued_payout_le_live queue))
  by_cases hz : cap = 0
  · simp [hzero hz]
  · exact Nat.le_of_eq (hprice hz)

def GateWords (rd : Ptr → UInt64) (f : Ptr) : Prop :=
  (rd (f + PflOff.totalIm) = 0 ∨
    rd (f + PflOff.totalIm) ≤ (rd (f + PflOff.capital) + rd (f + PflOff.totalLockedMm)) / 5) ∧
  (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat < 2 ^ 64

def FiveImGateWords (rd : Ptr → UInt64) (f : Ptr) : Prop :=
  5 * (rd (f + PflOff.totalIm)).toNat ≤
    (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat ∧
  (rd (f + PflOff.capital)).toNat + (rd (f + PflOff.totalLockedMm)).toNat < 2 ^ 64

theorem exit_gate_iff {im equity : UInt64} : im ≤ equity / 5 ↔ 5 * im.toNat ≤ equity.toNat := by
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_div, show (5 : UInt64).toNat = 5 from rfl,
    Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]

theorem exit_gate_of_five_mul {postIm postEq : UInt64}
    (h : 5 * postIm.toNat ≤ postEq.toNat) : postIm ≤ postEq / 5 := exit_gate_iff.mpr h

theorem exit_gate_of_pre_equity {cap locked payout postIm : UInt64}
    (hfit : cap.toNat + locked.toNat < 2 ^ 64) (hle : payout.toNat ≤ cap.toNat + locked.toNat)
    (h5 : 5 * postIm.toNat ≤ (cap.toNat + locked.toNat) - payout.toNat) :
    postIm ≤ (cap + locked - payout) / 5 := by
  rw [exit_gate_iff, u64_sub_toNat_noWrap (by rwa [u64_add_toNat_noWrap hfit]), u64_add_toNat_noWrap hfit]
  exact h5

theorem FiveImGateWords.iff_gateWords {rd : Ptr → UInt64} {f : Ptr} :
    FiveImGateWords rd f ↔ GateWords rd f := by
  unfold FiveImGateWords GateWords
  rw [exit_gate_iff]
  constructor
  · exact fun h => ⟨Or.inr (by simpa only [u64_add_toNat_noWrap h.2] using h.1), h.2⟩
  · rintro ⟨h | h, fit⟩
    · exact ⟨by simp [h], fit⟩
    · exact ⟨by rwa [u64_add_toNat_noWrap fit] at h, fit⟩

theorem FiveImGateWords.toGateWords {rd : Ptr → UInt64} {f : Ptr} (h : FiveImGateWords rd f) :
    GateWords rd f := iff_gateWords.mp h

end Percolator.Verify.AbstractVaultWithdrawPricing

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawPricing."
