import Percolator.Verify.AbstractGovernanceSpecsStory
import Percolator.IncentivesModule
import Percolator.PercolatorVault
import Percolator.InsuranceModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule
open Percolator.Verify.AbstractGovernanceSpecs
set_option autoImplicit false
namespace Percolator.Verify.AbstractIncentivesSpecs
theorem Kit.mul_bps_div_le {a b : Nat} (hb : b ≤ 10_000) : a * b / 10_000 ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm 10_000 a ▸ Nat.mul_le_mul_left a hb)
open Kit
theorem Kit.disj_inSpan {a sa b sb x : Ptr} (dj : spansDisjoint a sa b sb)
    (ha : inSpan a sa x) (hb : inSpan b sb x) : False := by
  unfold spansDisjoint at dj
  unfold inSpan at ha hb
  omega
scoped macro "split_or_imp" : tactic => `(tactic| repeat' refine or_imp.mpr ⟨?_, ?_⟩)
set_option hygiene false in
/-- Close `WritesOnly s s' spans` from the handler frame `hframe`: every written byte is below the stack top
    `hHi` or inside a field of a listed record whose `SpanValid` fact is in scope. -/
scoped macro "writes_only_close" : tactic => `(tactic| (
  intro x high outside
  refine hframe.mem x ?_
  dsimp only
  repeat' refine not_or_intro ?_ ?_
  all_goals
    intro w
    first
    | exact outside_field outside (by repeat first | exact .head _ | apply List.Mem.tail) (by assumption) (by decide) w
    | exact absurd high (Nat.not_le_of_gt (Nat.lt_of_lt_of_le w hHi))))
/-! ## 1. Pure schedule -/
/-- Natural-number schedule `min(terminal, init + e * ramp)`. -/
def baseEpochMintNat (init ramp terminal e : Nat) : Nat := min terminal (init + e * ramp)
/-- Emission of epoch `e` at a rate of `bps` basis points. -/
def effectiveEpochMintNat (init ramp terminal bps e : Nat) : Nat := baseEpochMintNat init ramp terminal e * bps / 10_000
/-- The compiled schedule equals the natural-number schedule whenever `init ≤ terminal`. -/
theorem baseEpochMint_toNat (i r t e : UInt64) (le : i.toNat ≤ t.toNat) :
    (baseEpochMint i r t e).toNat = baseEpochMintNat i.toNat r.toNat t.toNat e.toNat := by
  have bound := t.toNat_lt
  have quot : ((t - i) / r).toNat = (t.toNat - i.toNat) / r.toNat := by
    rw [UInt64.toNat_div, MathAuto.toNat_sub_eq le]
  have under := Nat.div_mul_le_self (t.toNat - i.toNat) r.toNat
  unfold baseEpochMint baseEpochMintNat
  by_cases zero : r = 0
  · grind
  have over := Nat.lt_mul_div_succ (t.toNat - i.toNat) (Nat.pos_of_ne_zero fun z => zero (UInt64.toNat_inj.mp z))
  by_cases late : e > (t - i) / r
  · have step := Nat.mul_le_mul_left r.toNat
      (show (t.toNat - i.toNat) / r.toNat + 1 ≤ e.toNat from quot ▸ UInt64.lt_iff_toNat_lt.mp late)
    grind
  · have step := Nat.mul_le_mul_right r.toNat (quot ▸ UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp late))
    grind [UInt64.toNat_add, UInt64.toNat_mul]
theorem incentives_baseEpochMint_monotone_and_capped (init ramp terminal : Nat) :
    (∀ e, baseEpochMintNat init ramp terminal e ≤ terminal) ∧
    (∀ e later, e ≤ later → baseEpochMintNat init ramp terminal e ≤ baseEpochMintNat init ramp terminal later) ∧
    ∀ i r t e : UInt64, i.toNat ≤ t.toNat →
      (baseEpochMint i r t e).toNat = baseEpochMintNat i.toNat r.toNat t.toNat e.toNat := by
  refine ⟨fun e => Nat.min_le_left .., fun e later le => ?_, baseEpochMint_toNat⟩
  have step := Nat.mul_le_mul_right ramp le
  unfold baseEpochMintNat
  omega
/-- The compiled rate selector never exceeds the larger of its two inputs. -/
theorem effValue_le {active pending activate e bound : UInt64} (ha : active.toNat ≤ bound.toNat)
    (hp : pending.toNat ≤ bound.toNat) : (effValue active pending activate e).toNat ≤ bound.toNat := by
  grind [effValue]
theorem incentives_effectiveEpochMint_bounded_and_zero_capable (init ramp terminal bps e : Nat) :
    (bps ≤ 10_000 → effectiveEpochMintNat init ramp terminal bps e ≤ baseEpochMintNat init ramp terminal e ∧
      baseEpochMintNat init ramp terminal e ≤ terminal) ∧
    effectiveEpochMintNat init ramp terminal 0 e = 0 ∧
    ∀ active pending activate epoch : UInt64, active.toNat ≤ 10_000 → pending.toNat ≤ 10_000 →
      (effValue active pending activate epoch).toNat ≤ 10_000 := by
  refine ⟨fun le => ⟨mul_bps_div_le le, Nat.min_le_left ..⟩,
    Nat.zero_div _, fun _ _ _ _ ha hp => effValue_le (bound := 10_000) ha hp⟩
/-- A governance write at `cur` promotes the value in force and schedules `next` at `cur + delay`. Until then,
    every epoch (past, current, or inside the delay) reads the value that was in force at `cur`. -/
theorem effValue_window {active pending activate cur delay next e : UInt64}
    (fits : cur.toNat + delay.toNat < 2 ^ 64) (early : e.toNat < cur.toNat + delay.toNat) :
    effValue (effValue active pending activate cur) next (cur + delay) e =
      effValue active pending activate cur := by
  have sum := MathAuto.toNat_add_eq fits
  grind [effValue, UInt64.le_iff_toNat_le]
/-- An epoch `e ≤ cur` reads the same value as `cur` when the pending value is settled for it: nothing is
    pending, or it activated at or before `e`, or it has not activated by `cur`. -/
theorem effValue_settled {active pending activate e cur : UInt64} (past : e.toNat ≤ cur.toNat)
    (settled : activate = 0 ∨ activate.toNat ≤ e.toNat ∨ cur.toNat < activate.toNat) :
    effValue active pending activate e = effValue active pending activate cur := by
  grind [effValue, UInt64.le_iff_toNat_le]
/-- Limit of the two-slot design: an epoch strictly before an activation that has already happened is not
    settled, and a later governance write changes what `effValue` reads for it. Here the rate was `10_000`
    until epoch `5` and `5_000` from then on. A write at epoch `7` promotes `5_000`, and epoch `3` then reads
    `5_000` instead of `10_000`. The handlers never read such an epoch: a pool opens only during its own epoch
    and `incentives_no_open_epoch_rewrite` covers every epoch that still accepts receipts. -/
theorem effValue_unsettled_past_epoch_can_change :
    effValue (effValue 10_000 5_000 5 7) 0 (7 + 1) 3 ≠ effValue 10_000 5_000 5 3 := by
  decide
/-- A timelocked slot pair: `active` now and `pending` from epoch `activate` on (`0`: nothing pending). The mint
    rate of a config and the weight of a target are both stored this way. -/
structure Sched where
  active : UInt64
  pending : UInt64
  activate : UInt64
/-- The value in force at epoch `e`. -/
def Sched.inForce (x : Sched) (e : UInt64) : UInt64 := effValue x.active x.pending x.activate e
/-- The governance write at epoch `cur`: promote the value in force, schedule `next` at `cur + delay`. -/
def Sched.apply (x : Sched) (cur delay next : UInt64) : Sched := ⟨x.inForce cur, next, cur + delay⟩
/-- Any sequence of governance writes to one slot pair, each at a current epoch in `[lo, hi)` with a rate or
    weight of at most `10_000`: exactly the guards `ApplyGovProposal` enforces. -/
inductive SchedTrace (delay : UInt64) (lo hi : Nat) : Sched → Sched → Prop
  | start (x : Sched) : SchedTrace delay lo hi x x
  | apply {x y : Sched} (cur next : UInt64) : SchedTrace delay lo hi x y → lo ≤ cur.toNat → cur.toNat < hi →
      cur.toNat + delay.toNat < 2 ^ 64 → next.toNat ≤ 10_000 → SchedTrace delay lo hi x (y.apply cur delay next)
/-- No sequence of governance writes lifts a rate or weight above `10_000`, at any epoch. -/
theorem schedTrace_bounded {delay : UInt64} {lo hi : Nat} {x y : Sched} (trace : SchedTrace delay lo hi x y)
    (ha : x.active.toNat ≤ 10_000) (hp : x.pending.toNat ≤ 10_000) (e : UInt64) :
    (y.inForce e).toNat ≤ 10_000 := by
  have both : y.active.toNat ≤ 10_000 ∧ y.pending.toNat ≤ 10_000 := by
    induction trace with
    | start => exact ⟨ha, hp⟩
    | apply cur next _ _ _ _ rate ih => exact ⟨effValue_le (bound := 10_000) ih.1 ih.2, rate⟩
  exact effValue_le (bound := 10_000) both.1 both.2
/-- Timelock over a whole trace: if every write lands in `[lo, lo + delay)`, every epoch before `lo + delay`
    still reads the value `v` it read before the trace. -/
theorem schedTrace_timelocked {delay : UInt64} {lo hi : Nat} {x y : Sched} {v : UInt64}
    (trace : SchedTrace delay lo hi x y) (short : hi ≤ lo + delay.toNat)
    (held : ∀ e : UInt64, e.toNat < lo + delay.toNat → x.inForce e = v) :
    ∀ e : UInt64, e.toNat < lo + delay.toNat → y.inForce e = v := by
  induction trace with
  | start => exact held
  | apply cur next _ low high fits _ ih =>
    intro e early
    exact (effValue_window fits (by omega)).trans (ih cur (Nat.lt_of_lt_of_le high short))
/-! ## 2. Cumulative issuance -/
/-- Per-epoch minted totals and the cumulative supply after any sequence of claims in epochs `< E`. Each step
    carries exactly the guard proven for `ClaimEpoch`: `totalMinted + payout ≤ epochMintCap`. -/
inductive ClaimTrace (cap : Nat → Nat) (E : Nat) : (Nat → Nat) → Nat → Prop
  | genesis : ClaimTrace cap E (fun _ => 0) 0
  | claim {minted : Nat → Nat} {total : Nat} (e payout : Nat) : ClaimTrace cap E minted total → e < E →
      minted e + payout ≤ cap e →
      ClaimTrace cap E (fun x => if x = e then minted e + payout else minted x) (total + payout)
private theorem sumTo_le {f g : Nat → Nat} (le : ∀ e, f e ≤ g e) (n : Nat) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.add_le_add ih (le k)
private theorem sumTo_le_mul {f : Nat → Nat} {bound : Nat} (le : ∀ e, f e ≤ bound) (n : Nat) :
    sumTo f n ≤ n * bound := by
  induction n with
  | zero => exact Nat.le_of_eq (Nat.zero_mul _).symm
  | succ k ih => exact Nat.succ_mul k bound ▸ Nat.add_le_add ih (le k)
theorem incentives_cumulative_issuance_bounded {init ramp terminal E total : Nat} {cap minted : Nat → Nat}
    (capped : ∀ e, cap e ≤ baseEpochMintNat init ramp terminal e) (trace : ClaimTrace cap E minted total) :
    total ≤ sumTo (baseEpochMintNat init ramp terminal) E ∧
    sumTo (baseEpochMintNat init ramp terminal) E ≤ E * terminal := by
  have inv : total = sumTo minted E ∧ ∀ e, minted e ≤ cap e := by
    induction trace with
    | genesis => exact ⟨(Nat.eq_zero_of_le_zero (sumTo_le_mul (bound := 0) (fun _ => Nat.le_refl _) E)).symm,
        fun _ => Nat.zero_le _⟩
    | claim e payout _ early guard ih =>
      have moved := sumTo_update ‹Nat → Nat› e (‹Nat → Nat› e + payout) E
      grind
  exact ⟨inv.1 ▸ sumTo_le (fun e => Nat.le_trans (inv.2 e) (capped e)) E, sumTo_le_mul (fun _ => Nat.min_le_left ..) E⟩
/-! ## 3. Handler theorems -/
/-- First slot at which epoch `e` can be claimed and from which it accepts no receipt:
    `epochEnd(e) + epochLen / 2`. -/
def claimOpenSlotNat (genesis epochLen epoch : Nat) : Nat := genesis + epoch * epochLen + epochLen + epochLen / 2
theorem submitGraceSlots_toNat (epochLen : UInt64) : (submitGraceSlots epochLen).toNat = epochLen.toNat / 2 := by
  rw [submitGraceSlots, UInt64.toNat_shiftRight]
  exact Nat.shiftRight_eq_div_pow ..
theorem Kit.claimOpenSlot_toNat {g e L : UInt64}
    (hmul : e.toNat * L.toNat < 2 ^ 64) (ha1 : g.toNat + (e * L).toNat < 2 ^ 64)
    (ha2 : (g + e * L).toNat + L.toNat < 2 ^ 64)
    (ha3 : (g + e * L + L).toNat + (submitGraceSlots L).toNat < 2 ^ 64) :
    (g + e * L + L + submitGraceSlots L).toNat = claimOpenSlotNat g.toNat L.toNat e.toNat := by
  rw [MathAuto.toNat_add_eq ha3, MathAuto.toNat_add_eq ha2, MathAuto.toNat_add_eq ha1,
    MathAuto.toNat_mul_eq hmul, submitGraceSlots_toNat]
  rfl
/-- What a successful `ClaimEpoch` checked in `s` and wrote before its only CPI. `mid` is the state handed
    to SPL `MintTo`, and `payout` the minted amount. The claim ran at or after `claimOpenSlot` of the pool's epoch,
    when `totalScore` no longer changes. -/
abbrev Claimed (s mid : SvmState) (cfg pool chk owner : AccountView) (payout : UInt64) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧ k.owner = readPubkey s (keyPtr owner) ∧
  k.cfg = readPubkey s (keyPtr cfg) ∧ p.cfg = readPubkey s (keyPtr cfg) ∧ k.lastEpoch = p.epoch ∧
  p.target = k.target ∧ k.hasClaimed = 0 ∧
  claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat p.epoch.toNat ≤ s.slot.toNat ∧
  payout.toNat = k.epochScore.toNat * p.epochMintCap.toNat / p.totalScore.toNat ∧
  p.totalMinted.toNat + payout.toNat ≤ p.epochMintCap.toNat ∧ payout.toNat ≤ p.epochMintCap.toNat ∧
  p.epochMintCap.toNat ≤ c.terminalEpochMint.toNat ∧
  (SpanValid (dataPtr pool) EpochPool.size → SpanValid (dataPtr chk) ReceiptCheckpoint.size →
    spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
    (ReceiptCheckpoint.read mid (dataPtr chk)).hasClaimed = 1 ∧
    (EpochPool.read mid (dataPtr pool)).totalMinted.toNat = p.totalMinted.toNat + payout.toNat)
theorem incentives_claimEpoch_strictly_bounded (input : Ptr) (s s' : SvmState) (hLo : 49 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleClaimEpoch input s = .ok () s') :
    ∃ n cfg ix progId pool chk owner args mid, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok owner s ∧
      claimPrefix input s = .ok args mid ∧ Claimed s mid cfg pool chk owner args.2.2.2.2.1 := by
  obtain ⟨args, mid, pre, -⟩ := (bind_ok_iff ..).mp h
  have run := pre
  unfold claimPrefix claimOpenSlot checkRec at pre
  simp only [bind_assoc, pure_bind] at pre
  svm_symexec pre
  subst hret
  have minted := MathAuto.toNat_add_eq hadd_3
  have guard := minted ▸ UInt64.le_iff_toNat_le.mp hreq_17
  have ended := claimOpenSlot_toNat hmul hadd hadd_1 hadd_2 ▸ UInt64.le_iff_toNat_le.mp hreq_13
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, pool, chk, owner, _, mid, hparse, hcursor, hcursor_1, hcursor_2, run,
    hreq_10, hkey_3, hkey_2, hkey, hreq_14.1, hkey_1, hreq_14.2, ended, hmulDiv_2, guard,
    Nat.le_trans (Nat.le_add_left ..) guard, UInt64.le_iff_toNat_le.mp hreq_16, fun _ _ _ => ?_⟩
  have claimed : (ReceiptCheckpoint.read mid (dataPtr chk)).hasClaimed = 1 := by svm_struct_update
  have total : (EpochPool.read mid (dataPtr pool)).totalMinted =
      (EpochPool.read s (dataPtr pool)).totalMinted + payout := by svm_struct_update
  exact ⟨claimed, total ▸ minted⟩
/-- Promoting at `cur` and scheduling a new value at `cur + delay` (`delay ≥ 1`) leaves the value in force at
    `cur` unchanged. -/
theorem effValue_timelocked {active pending activate cur delay next : UInt64} (one : 1 ≤ delay.toNat)
    (fits : cur.toNat + delay.toNat < 2 ^ 64) :
    effValue (effValue active pending activate cur) next (cur + delay) cur =
      effValue active pending activate cur :=
  effValue_window fits (by omega)
/-- Which epochs are still open for `SubmitReceipt` at slot `now`: none before `currentEpoch - 1`, and
    `currentEpoch - 1` only during the first `epochLen / 2` slots of the current epoch. -/
theorem open_submission_epochs {now g L e : Nat} (pos : 0 < L) (started : g ≤ now)
    (open_ : now < claimOpenSlotNat g L e) :
    (now - g) / L ≤ e + 1 ∧ ((now - g) / L = e + 1 → (now - g) % L < L / 2) := by
  have split := Nat.div_add_mod (now - g) L
  have small := Nat.mod_lt (now - g) pos
  unfold claimOpenSlotNat at open_
  rw [Nat.mul_comm e L] at open_
  have near : (now - g) / L ≤ e + 1 := Nat.le_of_not_lt fun far => by
    have step := Nat.mul_le_mul_left L (show e + 2 ≤ (now - g) / L from far)
    rw [Nat.mul_add] at step
    omega
  refine ⟨near, fun last => ?_⟩
  rw [last, Nat.mul_add] at split
  omega
/-- The grace-window rule of `ApplyGovProposal`, on a slot pair: nothing is pending, or the pending value did not
    activate exactly at the current epoch, or the previous epoch is closed for submissions. -/
abbrev GraceRule (x : Sched) (cur : UInt64) (now g L : Nat) : Prop :=
  x.activate = 0 ∨ x.activate ≠ cur ∨ L / 2 ≤ (now - g) % L
/-- The reported promotion is rejected. With `genesis = 0` and `epochLen = 2`, slot `2` is epoch `1` and still
    inside the grace window of epoch `0` (`2 < 3`). A pending `10_000` that activates at epoch `1` fails the rule
    there, so `ApplyGovProposal` cannot copy it into `active`, where epoch `0` would read it instead of `100`. -/
theorem graceRule_rejects_grace_window_promotion :
    ¬ GraceRule ⟨100, 10_000, 1⟩ 1 2 0 2 ∧ 2 < claimOpenSlotNat 0 2 0 ∧ GraceRule ⟨100, 10_000, 1⟩ 1 3 0 2 := by
  decide
/-- No open epoch is rewritten. Under the grace-window rule, a governance write at the current epoch leaves the
    value read by every started epoch that still accepts receipts (the current one, and the previous one inside
    its grace window) exactly as it was. -/
theorem Sched.apply_keeps_open_epoch {x : Sched} {cur delay next e : UInt64} {now g L : Nat}
    (one : 1 ≤ delay.toNat) (fits : cur.toNat + delay.toNat < 2 ^ 64) (pos : 0 < L) (started : g ≤ now)
    (current : cur.toNat = (now - g) / L) (past : e.toNat ≤ cur.toNat)
    (open_ : now < claimOpenSlotNat g L e.toNat) (rule : GraceRule x cur now g L) :
    (x.apply cur delay next).inForce e = x.inForce e := by
  obtain ⟨near, grace⟩ := open_submission_epochs pos started open_
  refine Eq.trans (b := x.inForce cur) (effValue_window fits (by omega)) (effValue_settled past ?_).symm
  grind [UInt64.toNat_inj]
/-- The mint-rate slot pair of a config. -/
abbrev rateOf (c : IncentiveConfig) : Sched := ⟨c.activeMintBps, c.pendingMintBps, c.pendingMintActivateEpoch⟩
/-- The weight slot pair of a target. -/
abbrev weightOf (t : IncentiveTarget) : Sched := ⟨t.activeWeight, t.pendingWeight, t.pendingActivateEpoch⟩
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
