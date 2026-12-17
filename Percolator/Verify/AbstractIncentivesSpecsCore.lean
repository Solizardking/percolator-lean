import Percolator.Verify.AbstractGovernanceSpecs
import Percolator.IncentivesModule
import Percolator.PercolatorVault
import Percolator.InsuranceModule
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open LeanSVM LeanSVM.Input LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.GovernanceModule Percolator.IncentivesModule Percolator.Verify.AbstractGovernanceSpecs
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
/-- The birth-frozen fields of a config are the same in `c` and `c'`. -/
abbrev Frozen (c c' : IncentiveConfig) : Prop :=
  c'.pdaBump = c.pdaBump ∧ c'.mint = c.mint ∧ c'.govProgram = c.govProgram ∧ c'.govRealm = c.govRealm ∧
  c'.initEpochMint = c.initEpochMint ∧ c'.rampStep = c.rampStep ∧
  c'.terminalEpochMint = c.terminalEpochMint ∧ c'.epochLenSlots = c.epochLenSlots ∧
  c'.genesisSlot = c.genesisSlot ∧ c'.activationDelayEpochs = c.activationDelayEpochs ∧
  c'.maxTargets = c.maxTargets
/-- Config-level effect of an applied proposal: exactly one of the three governance actions. -/
abbrev GovStep (c c' : IncentiveConfig) (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) : Prop :=
  (p.actionKind = 1 ∧ c' = { c with weightReserve := c'.weightReserve } ∧
    c'.weightReserve.toNat ≤ BPS_DEN.toNat ∧
    ∃ oldB newB : Nat,
      oldB = (targetWeightBound t.activeWeight t.pendingWeight t.pendingActivateEpoch).toNat ∧
      newB = (if p.newValue > effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur
        then p.newValue else effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch cur).toNat ∧
      oldB ≤ c.weightReserve.toNat ∧ c'.weightReserve.toNat = c.weightReserve.toNat - oldB + newB) ∨
  (p.actionKind = 0 ∧ c.targetCount.toNat < c.maxTargets.toNat ∧ c.maxTargets.toNat ≤ 1024 ∧
    c' = { c with
      targetCount := c.targetCount + 1
      weightReserve := c.weightReserve + p.newValue }) ∨
  (p.actionKind = 2 ∧ c' = { c with
    activeMintBps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
    pendingMintBps := p.newValue
    pendingMintActivateEpoch := cur + c.activationDelayEpochs
    pendingMintPropId := p.proposalId })
/-- Safety of a governance step: the birth-frozen fields are preserved, the target count stays within
    `maxTargets ≤ 1024`, the pending rate stays `≤ 10_000`, and the rate in force at the current epoch is
    unchanged because any new rate activates at `cur + activationDelayEpochs`. -/
abbrev GovSafe (c c' : IncentiveConfig) (cur : UInt64) : Prop :=
  Frozen c c' ∧
  (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
  (c'.targetCount ≠ c.targetCount → c'.maxTargets.toNat ≤ 1024) ∧
  (c.pendingMintBps.toNat ≤ 10_000 → c'.pendingMintBps.toNat ≤ 10_000) ∧
  (c'.pendingMintActivateEpoch = c.pendingMintActivateEpoch ∨
    c'.pendingMintActivateEpoch.toNat = cur.toNat + c.activationDelayEpochs.toNat) ∧
  effValue c'.activeMintBps c'.pendingMintBps c'.pendingMintActivateEpoch cur =
    effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch cur
theorem Kit.frozen_refl (c : IncentiveConfig) : Frozen c c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem govStep_safe {c c' : IncentiveConfig} {t : IncentiveTarget} {p : GovProposal} {cur : UInt64}
    (step : GovStep c c' t p cur)
    (one : 1 ≤ c.activationDelayEpochs.toNat) (fits : cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64)
    (rate : p.newValue.toNat ≤ 10_000) : GovSafe c c' cur := by
  rcases step with ⟨-, same, -⟩ | ⟨-, room, top, rfl⟩ | ⟨-, rfl⟩
  · rw [same]
    exact ⟨frozen_refl _, id, fun ne => (ne rfl).elim, id, .inl rfl, rfl⟩
  · refine ⟨frozen_refl _, fun _ => ?_, fun _ => top, id, .inl rfl, rfl⟩
    have next : (c.targetCount + 1).toNat = c.targetCount.toNat + 1 :=
      MathAuto.toNat_add_eq (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt room) c.maxTargets.toNat_lt)
    exact next ▸ room
  · exact ⟨frozen_refl _, id, fun ne => (ne rfl).elim, fun _ => rate,
      .inr (MathAuto.toNat_add_eq fits), effValue_timelocked one fits⟩
/-- Any sequence of applied proposals on one config, each at a current epoch in `[lo, hi)`. Every step carries
    exactly the facts `ApplyGovProposal` is proven to check: its `GovStep`, a delay of at least one epoch, no
    epoch overflow, and a new value of at most `10_000`. -/
inductive GovTrace (lo hi : Nat) : IncentiveConfig → IncentiveConfig → Prop
  | start (c : IncentiveConfig) : GovTrace lo hi c c
  | step {c c' c'' : IncentiveConfig} (t : IncentiveTarget) (p : GovProposal) (cur : UInt64) :
      GovTrace lo hi c c' → GovStep c' c'' t p cur → lo ≤ cur.toNat → cur.toNat < hi →
      1 ≤ c'.activationDelayEpochs.toNat →
      cur.toNat + c'.activationDelayEpochs.toNat < 2 ^ 64 → p.newValue.toNat ≤ 10_000 → GovTrace lo hi c c''
/-- Over any sequence of applied proposals the birth-frozen fields never change, the target count stays within
    `maxTargets`, and the mint rate evolves only by timelocked writes of at most `10_000`. -/
theorem govTrace_safe {lo hi : Nat} {c c' : IncentiveConfig} (trace : GovTrace lo hi c c') :
    Frozen c c' ∧ (c.targetCount.toNat ≤ c.maxTargets.toNat → c'.targetCount.toNat ≤ c'.maxTargets.toNat) ∧
    SchedTrace c.activationDelayEpochs lo hi (rateOf c) (rateOf c') := by
  induction trace with
  | start => exact ⟨frozen_refl _, id, .start _⟩
  | step t p cur _ move low high one fits rate ih =>
    obtain ⟨f, count, sched⟩ := ih
    obtain ⟨g, room, -⟩ := govStep_safe move one fits rate
    refine ⟨by grind, fun le => room (count le), ?_⟩
    rcases move with ⟨-, same, -⟩ | ⟨-, -, -, rfl⟩ | ⟨-, rfl⟩
    · exact same ▸ sched
    · exact sched
    · exact f.2.2.2.2.2.2.2.2.2.1 ▸ sched.apply cur p.newValue low high (f.2.2.2.2.2.2.2.2.2.1 ▸ fits) rate
/-- The three records written by `ApplyGovProposal` are valid, pairwise disjoint account data spans. -/
abbrev ApplyGeometry (cfg applied target : AccountView) : Prop :=
  SpanValid (dataPtr cfg) IncentiveConfig.size ∧ SpanValid (dataPtr applied) AppliedProposal.size ∧
  SpanValid (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr cfg) IncentiveConfig.size ∧
  spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr target) IncentiveTarget.size ∧
  spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr cfg) IncentiveConfig.size
/-- The current epoch read by `ApplyGovProposal`. -/
abbrev currentEpoch (s : SvmState) (cfg : AccountView) : UInt64 :=
  (s.slot - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot) / (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots
theorem Kit.applyDeadline_toNat {endSlot delay epochLen : UInt64}
    (hadd : delay.toNat + 2 < 2 ^ 64)
    (hmul : (delay + 2).toNat * epochLen.toNat < 2 ^ 64)
    (hadd_1 : endSlot.toNat + ((delay + 2) * epochLen).toNat < 2 ^ 64) :
    endSlot.toNat + (delay.toNat + 2) * epochLen.toNat < 2 ^ 64 ∧
    (endSlot + (delay + 2) * epochLen).toNat = endSlot.toNat + (delay.toNat + 2) * epochLen.toNat := by
  have heq : (endSlot + (delay + 2) * epochLen).toNat = endSlot.toNat + (delay.toNat + 2) * epochLen.toNat := by
    rw [MathAuto.toNat_add_eq hadd_1, MathAuto.toNat_mul_eq hmul, MathAuto.toNat_add_eq hadd]
    rfl
  exact ⟨heq ▸ (endSlot + (delay + 2) * epochLen).toNat_lt, heq⟩
section Apply
variable {input : Ptr} {s s' : SvmState} {n : UInt64} {cfg prop applied target : AccountView}
  {ix : LeanSVM.ByteSlice} {progId : Ptr} (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
  (h : handleApplyGovProposal input s = .ok () s') (hp : parseIxOnly input s = .ok (n, cfg, ix, progId) s)
  (h1 : nextCursor cfg s = .ok prop s) (h2 : nextCursor prop s = .ok applied s)
  (h3 : nextCursor applied s = .ok target s) (geo : ApplyGeometry cfg applied target)
include hLo hHi h hp h1 h2 h3 geo
set_option hygiene false in
/-- Run every branch of `ApplyGovProposal` on the named accounts, with slots read at entry. -/
local macro "apply_run" : tactic => `(tactic| (
  unfold handleApplyGovProposal applyAddTarget applySetWeight applyDeadlineSlot promotable checkRec checkSized
    checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec +split h
  rotate_left 3
  cases h
  all_goals
    cases hparse.symm.trans hp
    cases hcursor.symm.trans h1
    cases hcursor_1.symm.trans h2
    cases hcursor_2.symm.trans h3
    try simp only [hF₂.slotEq] at *
    simp only [hF₁.slotEq] at *))
omit geo in
/-- Checks of `ApplyGovProposal` that follow its first branch: fresh marker, delay, bound on the new value, no
    epoch overflow, and for `AddTarget` the canonical target address. -/
theorem Kit.apply_checks :
    (AppliedProposal.read s (dataPtr applied)).applied = 0 ∧
    1 ≤ (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat ∧
    (GovProposal.read s (dataPtr prop)).newValue.toNat ≤ 10_000 ∧
    (currentEpoch s cfg).toNat + (IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat < 2 ^ 64 ∧
    (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat < 2 ^ 64 ∧
    s.slot.toNat < (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
      ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
        (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
      (dataPtr prop + GovProposal.targetKeyOff) 32) := by
  apply_run
  all_goals obtain ⟨hfit, heq⟩ := applyDeadline_toNat hadd hmul hadd_1
  · exact ⟨hreq_15, UInt64.le_iff_toNat_le.mp hreq_17.1, UInt64.le_iff_toNat_le.mp hreq_17.2, hadd_2, hfit,
      heq ▸ UInt64.lt_iff_toNat_lt.mp hreq_18,
      fun _ => atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_14⟩
  all_goals exact ⟨hreq_14, UInt64.le_iff_toNat_le.mp hreq_16.1, UInt64.le_iff_toNat_le.mp hreq_16.2, hadd_2, hfit,
    heq ▸ UInt64.lt_iff_toNat_lt.mp hreq_17, fun kind => absurd kind hc⟩
set_option hygiene false in
/-- `apply_run`, then name the record spans and drop the facts the readbacks do not use. -/
local macro "apply_exec" : tactic => `(tactic| (
  apply_run
  all_goals
    obtain ⟨validCfg, validApplied, validTarget, _, _, _⟩ := geo
    try clear hderivePda_1
    clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13
      hreq_14 hreq_15 hreq_16 hparse hcursor hcursor_1 hcursor_2 hrequireNonDup hrequireNonDup_1
      hrequireNonDup_2 hp h1 h2 h3 hadd hderivePda))
theorem Kit.apply_added_receiptProgram (kind : (GovProposal.read s (dataPtr prop)).actionKind = 0)
    (validProp : SpanValid (dataPtr prop) GovProposal.size)
    (djCfg : spansDisjoint (dataPtr cfg) IncentiveConfig.size (dataPtr prop) GovProposal.size)
    (djApplied : spansDisjoint (dataPtr applied) AppliedProposal.size (dataPtr prop) GovProposal.size)
    (djTarget : spansDisjoint (dataPtr target) IncentiveTarget.size (dataPtr prop) GovProposal.size) :
    (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
      (GovProposal.read s (dataPtr prop)).receiptProgram := by
  apply_exec
  · have srcFits := (validProp.field_noWrap (off := GovProposal.receiptProgramOff) (w := 32) (by decide)).2.1
    have copy := (copyPubkeyAt_spec validTarget (by decide) (spansDisjoint_sub_left validProp (by decide)
      (spansDisjoint_sub_left validTarget (by decide) djTarget).symm).symm srcFits hcopy_4).1
    have dst : (IncentiveTarget.read s' (dataPtr target)).receiptProgram =
        (IncentiveTarget.read s₁₃ (dataPtr target)).receiptProgram := by svm_struct_update
    have src : (GovProposal.read s₁₂ (dataPtr prop)).receiptProgram =
        (GovProposal.read s (dataPtr prop)).receiptProgram := by svm_struct_update
    exact dst.trans (copy.trans src)
  all_goals exact absurd kind hc
theorem Kit.apply_post :
    let c := IncentiveConfig.read s (dataPtr cfg)
    let p := GovProposal.read s (dataPtr prop)
    let cur := currentEpoch s cfg
    (AppliedProposal.read s' (dataPtr applied)).applied = 1 ∧
    GovStep c (IncentiveConfig.read s' (dataPtr cfg)) (IncentiveTarget.read s (dataPtr target)) p cur ∧
    (p.actionKind = 0 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      ⟨0, p.newValue, cur + c.activationDelayEpochs⟩) ∧
    (p.actionKind = 1 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      (weightOf (IncentiveTarget.read s (dataPtr target))).apply cur c.activationDelayEpochs p.newValue) ∧
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size), (dataPtr applied, AppliedProposal.size),
      (dataPtr target, IncentiveTarget.size)] := by
  apply_exec
  · have kept : IncentiveConfig.read s₁₈ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    have keptR : IncentiveConfig.read s₈ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    refine ⟨by svm_struct_update, .inr (.inl ⟨hc, UInt64.lt_iff_toNat_lt.mp hreq_24.1,
      UInt64.le_iff_toNat_le.mp hreq_24.2, ?_⟩), fun _ => ?_, fun k => absurd (hc.symm.trans k) (by decide),
      by writes_only_close⟩
    · rw [hs₂₀, (IncentiveConfig.read_after_set_weightReserve _ _ _ _ validCfg rfl).1,
        hs₁₉, (IncentiveConfig.read_after_set_targetCount _ _ _ _ validCfg rfl).1, kept,
        show s₈.readU64 (dataPtr cfg + IncentiveConfig.weightReserveOff) = _ from
          congrArg IncentiveConfig.weightReserve keptR]
      rfl
    · refine congr (congr (congrArg Sched.mk ?_) ?_) ?_
      all_goals
        show _ = _
        svm_struct_update
  · have keptC : IncentiveConfig.read s₁₁ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    have keptC7 : (IncentiveConfig.read s₇ (dataPtr cfg)).weightReserve =
        (IncentiveConfig.read s (dataPtr cfg)).weightReserve := by svm_struct_update
    have keptT : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    have hFin : IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s₁₁ (dataPtr target) := by
      svm_struct_update
    rw [show s₇.readU64 (dataPtr cfg + IncentiveConfig.weightReserveOff) = _ from keptC7] at hs₁₂ hreq_24 hadd_3 hsub
    have hSum := MathAuto.toNat_add_eq hadd_3
    rw [MathAuto.toNat_sub_eq hsub] at hSum
    have hR : IncentiveConfig.read s' (dataPtr cfg) = _ :=
      hs₁₂ ▸ (IncentiveConfig.read_after_set_weightReserve _ _ s₁₁ _ validCfg rfl).1
    rw [keptC] at hR
    refine keptT ▸ ?_
    refine ⟨by svm_struct_update, .inl ⟨hc_1, ?_, ?_, _, _, rfl, rfl, hsub, ?_⟩, fun k => absurd k hc, fun _ => ?_,
      by writes_only_close⟩
    any_goals rw [hR]
    · exact UInt64.le_iff_toNat_le.mp hreq_24
    · exact hSum
    · rw [hFin, hs₁₁, (IncentiveTarget.read_after_set_pendingPropId _ _ _ _ validTarget rfl).1,
        hs₁₀, (IncentiveTarget.read_after_set_pendingActivateEpoch _ _ _ _ validTarget rfl).1,
        hs₉, (IncentiveTarget.read_after_set_pendingWeight _ _ _ _ validTarget rfl).1,
        hs₈, (IncentiveTarget.read_after_set_activeWeight _ _ s₇ _ validTarget rfl).1]
      rfl
  · have kept : IncentiveConfig.read s₇ (dataPtr cfg) = IncentiveConfig.read s (dataPtr cfg) := by
      svm_struct_update
    refine ⟨by svm_struct_update, .inr (.inr ⟨hc_2, ?_⟩), fun k => absurd k hc, fun k => absurd k hc_1,
      by writes_only_close⟩
    rw [hs₁₁, (IncentiveConfig.read_after_set_pendingMintPropId _ _ _ _ validCfg rfl).1,
      hs₁₀, (IncentiveConfig.read_after_set_pendingMintActivateEpoch _ _ _ _ validCfg rfl).1,
      hs₉, (IncentiveConfig.read_after_set_pendingMintBps _ _ _ _ validCfg rfl).1,
      hs₈, (IncentiveConfig.read_after_set_activeMintBps _ _ s₇ _ validCfg rfl).1, kept]
    rfl
/-- The grace-window rule in machine words, as `ApplyGovProposal` evaluates it. -/
abbrev GraceWord (s : SvmState) (cfg : AccountView) (activate : UInt64) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  (activate = 0 ∨ activate ≠ currentEpoch s cfg) ∨
    (s.slot - c.genesisSlot) % c.epochLenSlots ≥ submitGraceSlots c.epochLenSlots
/-- Checks of `ApplyGovProposal` behind its second branch: the epoch clock is running, a weight or rate action
    passed the grace-window rule on the slot pair it promotes, an added target was not a target before, and a
    rate action leaves the target record untouched. -/
theorem Kit.apply_guard :
    0 < (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0) ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 1 →
      GraceWord s cfg (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch) ∧
    ((GovProposal.read s (dataPtr prop)).actionKind = 2 →
      GraceWord s cfg (IncentiveConfig.read s (dataPtr cfg)).pendingMintActivateEpoch ∧
      IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s (dataPtr target)) := by
  apply_run
  all_goals obtain ⟨validCfg, validApplied, validTarget, _, _, _⟩ := geo
  · have kept : IncentiveTarget.read s₈ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_16.1, UInt64.le_iff_toNat_le.mp hreq_16.2,
      fun _ => (congrArg IncentiveTarget.magic kept).symm.trans hreq_22,
      fun k => absurd (hc.symm.trans k) (by decide), fun k => absurd (hc.symm.trans k) (by decide)⟩
  · have kept : IncentiveTarget.read s₇ (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    rw [show s₇.readU64 (dataPtr target + IncentiveTarget.pendingActivateEpochOff) = _ from
      congrArg IncentiveTarget.pendingActivateEpoch kept] at hreq_23
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2, fun k => absurd k hc,
      fun _ => hreq_23, fun k => absurd (hc_1.symm.trans k) (by decide)⟩
  · have hTgt : IncentiveTarget.read s' (dataPtr target) = IncentiveTarget.read s (dataPtr target) := by
      svm_struct_update
    exact ⟨UInt64.lt_iff_toNat_lt.mp hreq_15.1, UInt64.le_iff_toNat_le.mp hreq_15.2, fun k => absurd k hc,
      fun k => absurd k hc_1, fun _ => ⟨hreq_18, hTgt⟩⟩
end Apply
/-- What a successful `ApplyGovProposal` checked in `s` and wrote in `s'`. The replay marker sits at the canonical
    address of `["inca", cfg.key, prop.key]`, so a proposal has exactly one marker per distributor, and an added
    target sits at the canonical address of `["inct", cfg.key, prop.targetKey]`. The handler writes only the
    config, the marker and the target record, so by `WritesOnly.kept` every `EpochPool` and `ReceiptCheckpoint`
    is untouched. A weight change is the timelocked write `Sched.apply` on the target, a new target starts at
    weight zero, and a rate change is the same write on the config (`GovStep`). -/
abbrev Applied (s s' : SvmState) (cfg prop applied target : AccountView) (progId : Ptr) : Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let p := GovProposal.read s (dataPtr prop)
  let cur := currentEpoch s cfg
  readPubkey s (ownerPtr prop) = c.govProgram ∧ p.magic = GOV_PROP_MAGIC ∧ p.realm = c.govRealm ∧ p.passed = 1 ∧
  (AppliedProposal.read s (dataPtr applied)).applied = 0 ∧ 1 ≤ c.activationDelayEpochs.toNat ∧
  p.newValue.toNat ≤ 10_000 ∧ cur.toNat + c.activationDelayEpochs.toNat < 2 ^ 64 ∧
  p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat < 2 ^ 64 ∧
  s.slot.toNat < p.votingEndSlot.toNat + (c.activationDelayEpochs.toNat + 2) * c.epochLenSlots.toNat ∧
  AtCanonicalPda s applied progId TAG_INC_APPLIED (keyPtr cfg) (keyPtr prop) 32 ∧
  (p.actionKind = 0 → AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg)
    (dataPtr prop + GovProposal.targetKeyOff) 32) ∧
  (ApplyGeometry cfg applied target →
    (AppliedProposal.read s' (dataPtr applied)).applied = 1 ∧
    GovStep c (IncentiveConfig.read s' (dataPtr cfg)) (IncentiveTarget.read s (dataPtr target)) p cur ∧
    GovSafe c (IncentiveConfig.read s' (dataPtr cfg)) cur ∧
    (p.actionKind = 0 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      ⟨0, p.newValue, cur + c.activationDelayEpochs⟩) ∧
    (p.actionKind = 1 → weightOf (IncentiveTarget.read s' (dataPtr target)) =
      (weightOf (IncentiveTarget.read s (dataPtr target))).apply cur c.activationDelayEpochs p.newValue) ∧
    WritesOnly s s' [(dataPtr cfg, IncentiveConfig.size), (dataPtr applied, AppliedProposal.size),
      (dataPtr target, IncentiveTarget.size)])
theorem incentives_applyGov_cpi_free_timelocked_and_schedule_immutable (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    CpiHandlerFree (handleApplyGovProposal input) ∧ ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      Applied s s' cfg prop applied target progId := by
  refine ⟨by cpi_free, ?_⟩
  have run := h
  unfold handleApplyGovProposal applyDeadlineSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  obtain ⟨fresh, one, rate, fits, deadlineFit, deadlineLt, placed⟩ :=
    apply_checks hLo hHi run hparse hcursor hcursor_1 hcursor_2
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, prop, applied, target, hparse, hcursor, hcursor_1, hcursor_2, hreq_8,
    hreq_10, hreq_11, hreq_12, fresh, one, rate, fits, deadlineFit, deadlineLt,
    atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_13, placed, fun geo => ?_⟩
  obtain ⟨hMarks, step, hAdd, hRew, hFrame⟩ := apply_post hLo hHi run hparse hcursor hcursor_1 hcursor_2 geo
  exact ⟨hMarks, step, govStep_safe step one fits rate, hAdd, hRew, hFrame⟩

theorem incentives_applyGov_before_deadline (input : Ptr) (s s' : SvmState)
    (hLo : 249 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧
      nextCursor prop s = .ok applied s ∧
      nextCursor applied s = .ok target s ∧
      s.slot.toNat < (GovProposal.read s (dataPtr prop)).votingEndSlot.toNat +
        ((IncentiveConfig.read s (dataPtr cfg)).activationDelayEpochs.toNat + 2) *
          (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, -, -, -, -, -, -, -, -, -, deadlineLt, -⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  exact ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, deadlineLt⟩
/-- The machine-word grace rule is the natural-number `GraceRule` at the handler's current epoch. -/
theorem graceWord_rule {s : SvmState} {cfg : AccountView} {x : Sched}
    (started : (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat ≤ s.slot.toNat)
    (word : GraceWord s cfg x.activate) :
    (currentEpoch s cfg).toNat = (s.slot.toNat - (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat) /
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat ∧
    GraceRule x (currentEpoch s cfg) s.slot.toNat (IncentiveConfig.read s (dataPtr cfg)).genesisSlot.toNat
      (IncentiveConfig.read s (dataPtr cfg)).epochLenSlots.toNat := by
  refine ⟨by rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started],
    or_assoc.mp (word.imp_right fun closed => ?_)⟩
  rwa [ge_iff_le, UInt64.le_iff_toNat_le, submitGraceSlots_toNat, UInt64.toNat_mod,
    MathAuto.toNat_sub_eq started] at closed
/-- No open submission epoch is rewritten by governance, directly over the compiled `ApplyGovProposal`.
    Take any started epoch `e ≤ currentEpoch` that still accepts `SubmitReceipt` at the slot of the call
    (`nowSlot < claimOpenSlot(e)`). By `open_submission_epochs` that is the current epoch, or the previous one
    during its grace window. After the call, the mint rate in force at `e` and the weight in force at `e` of the
    target record are exactly what they were before the call, for every action kind. An `AddTarget` writes a
    record that was not a target before (`magic = 0`), so no receipt could be scored against it.
    Epochs after the current one have no pool yet (`InitEpochPool` needs `epoch = currentEpoch`), so no epoch
    that can take a submission ever has its `effValue` weight or rate changed by this instruction. -/
theorem incentives_no_open_epoch_rewrite (input : Ptr) (s s' : SvmState) (hLo : 249 ≤ s.stackSp.toNat)
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : handleApplyGovProposal input s = .ok () s') :
    ∃ n cfg ix progId prop applied target, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok prop s ∧ nextCursor prop s = .ok applied s ∧ nextCursor applied s = .ok target s ∧
      (ApplyGeometry cfg applied target →
        let c := IncentiveConfig.read s (dataPtr cfg)
        let kind := (GovProposal.read s (dataPtr prop)).actionKind
        (kind = 0 → (IncentiveTarget.read s (dataPtr target)).magic = 0) ∧
        ∀ e : UInt64, e.toNat ≤ (currentEpoch s cfg).toNat →
          s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat e.toNat →
          (currentEpoch s cfg).toNat ≤ e.toNat + 1 ∧
          effValue (IncentiveConfig.read s' (dataPtr cfg)).activeMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintBps
              (IncentiveConfig.read s' (dataPtr cfg)).pendingMintActivateEpoch e =
            effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch e ∧
          (kind ≠ 0 → effValue (IncentiveTarget.read s' (dataPtr target)).activeWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingWeight
              (IncentiveTarget.read s' (dataPtr target)).pendingActivateEpoch e =
            effValue (IncentiveTarget.read s (dataPtr target)).activeWeight
              (IncentiveTarget.read s (dataPtr target)).pendingWeight
              (IncentiveTarget.read s (dataPtr target)).pendingActivateEpoch e)) := by
  obtain ⟨-, n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, -, -, -, -, -, one, -, fits,
    -, -, -, -, post⟩ :=
    incentives_applyGov_cpi_free_timelocked_and_schedule_immutable input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, prop, applied, target, hp, h1, h2, h3, fun geo => ?_⟩
  obtain ⟨-, step, -, -, reweigh, -⟩ := post geo
  obtain ⟨pos, started, fresh, weightRule, rateRule⟩ := apply_guard hLo hHi h hp h1 h2 h3 geo
  refine ⟨fresh, fun e past open_ => ⟨?_, ?_⟩⟩
  · rw [currentEpoch, UInt64.toNat_div, MathAuto.toNat_sub_eq started]
    exact (open_submission_epochs pos started open_).1
  · rcases step with ⟨kind, same, -⟩ | ⟨kind, -, -, same⟩ | ⟨kind, same⟩
    · refine ⟨by rw [same], fun _ => ?_⟩
      obtain ⟨current, rule⟩ := graceWord_rule (x := weightOf (IncentiveTarget.read s (dataPtr target))) started
        (weightRule kind)
      exact (congrArg (Sched.inForce · e) (reweigh kind)).trans
        (Sched.apply_keeps_open_epoch one fits pos started current past open_ rule)
    · exact ⟨by rw [same], fun targeted => absurd kind targeted⟩
    · obtain ⟨rule2, keptT⟩ := rateRule kind
      obtain ⟨current, rule⟩ :=
        graceWord_rule (x := rateOf (IncentiveConfig.read s (dataPtr cfg))) started rule2
      exact ⟨same ▸ Sched.apply_keeps_open_epoch one fits pos started current past open_ rule,
        fun _ => by rw [keptT]⟩
/-- A nonzero `forfeitPrev` needs a sixth account that signed and whose key is the receipt owner at `ownerKey`. -/
abbrev ForfeitSigned (s : SvmState) (receipt : AccountView) (ownerKey : Ptr) (forfeitPrev : UInt8) : Prop :=
  forfeitPrev ≠ 0 → ∃ owner, nextCursor receipt s = .ok owner s ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
    readPubkey s (keyPtr owner) = readPubkey s ownerKey
@[svm_symexec_rule]
theorem step_checkForfeit {β : Type} {n : UInt64} {receipt : AccountView} {ownerKey : Ptr} {forfeitPrev : UInt8}
    {f : Unit → SolanaM β} {r : β} {s t : SvmState}
    (h : (checkForfeit n receipt ownerKey forfeitPrev >>= f) s = .ok r t) :
    ForfeitSigned s receipt ownerKey forfeitPrev ∧ f () s = .ok r t := by
  obtain ⟨u, mid, run, rest⟩ := (bind_ok_iff ..).mp h
  unfold checkForfeit at run
  svm_symexec +split run
  all_goals cases hpost
  · exact ⟨fun _ => ⟨owner, hcursor, hreq_1, hreq_2⟩, rest⟩
  · exact ⟨fun live => (hc live).elim, rest⟩
/-- Score credited for `dt` uncounted slots: `floor(shares * dt / epochLen)`. -/
def receiptScoreNat (shares dt epochLen : Nat) : Nat := shares * dt / epochLen
/-- Once the watermark has advanced to `max(min(now, epochEnd), counted)`, a resubmission at the same slot
    finds zero uncounted slots, whatever the receipt start and epoch start. -/
theorem uncountedSlots_resubmit (start epochStart counted now epochEnd req : UInt64) :
    uncountedSlots start epochStart (maxU64 (minU64 now epochEnd) counted) now epochEnd req = 0 := by
  grind [uncountedSlots, maxU64_toNat, minU64_toNat, UInt64.lt_iff_toNat_lt]
/-- Queued shares are excluded: the scored share count is `shares - pendingWithdrawShares`, floored at zero. -/
theorem activeShares_toNat (shares pending : UInt64) :
    (activeShares shares pending).toNat = shares.toNat - pending.toNat := by
  unfold activeShares
  split
  · rename_i more
    exact MathAuto.toNat_sub_eq (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp more))
  · rename_i less
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, Nat.not_lt] at less
    exact (Nat.sub_eq_zero_of_le less).symm
/-- Counted slots never reach past `min(now, epochEnd)`, and once a withdrawal was requested before the epoch
    ended (`req ≠ 0`, `req < epochEnd`) they never reach past the request slot. -/
theorem uncountedSlots_clipped (start epochStart counted now epochEnd req : UInt64) :
    (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      min now.toNat epochEnd.toNat - max (max start.toNat epochStart.toNat) counted.toNat ∧
    (req ≠ 0 → req.toNat < epochEnd.toNat → (uncountedSlots start epochStart counted now epochEnd req).toNat ≤
      req.toNat - max (max start.toNat epochStart.toNat) counted.toNat) := by
  grind [uncountedSlots, maxU64_toNat, minU64_toNat, UInt64.lt_iff_toNat_lt]
/-- No pool or checkpoint is touched by frame: an `EpochPool` disjoint from the written spans keeps its fields. -/
theorem WritesOnly.pool_kept {s s' : SvmState} {written : List (Ptr × UInt64)} (only : WritesOnly s s' written)
    {e : Ptr} (valid : SpanValid e EpochPool.size) (apart : ∀ w ∈ written, spansDisjoint e EpochPool.size w.1 w.2) :
    EpochPool.read s' e = EpochPool.read s e :=
  EpochPool.read_congr valid (only.kept valid apart)
/-- A `ReceiptCheckpoint` disjoint from the written spans keeps its fields. -/
theorem WritesOnly.checkpoint_kept {s s' : SvmState} {written : List (Ptr × UInt64)}
    (only : WritesOnly s s' written) {e : Ptr} (valid : SpanValid e ReceiptCheckpoint.size)
    (apart : ∀ w ∈ written, spansDisjoint e ReceiptCheckpoint.size w.1 w.2) :
    ReceiptCheckpoint.read s' e = ReceiptCheckpoint.read s e :=
  ReceiptCheckpoint.read_congr valid (only.kept valid apart)
/-- No fake receipt: what `SubmitReceipt` checked of the target and of the external receipt. The target is a
    program-owned record at the canonical address of `["inct", cfg.key, targetKey]`. The receipt is owned by the
    target's receipt program, has the exact size and live magic of its layout (so an uninitialized or closed
    receipt is rejected), and names the target's vault or pool key. -/
abbrev ReceiptGenuine (s : SvmState) (cfg target receipt : AccountView) (progId : Ptr) : Prop :=
  let t := IncentiveTarget.read s (dataPtr target)
  readPubkey s (ownerPtr target) = readPubkey s progId ∧ t.magic = INC_TARGET_MAGIC ∧
  t.cfg = readPubkey s (keyPtr cfg) ∧
  AtCanonicalPda s target progId TAG_INC_TARGET (keyPtr cfg) (dataPtr target + IncentiveTarget.targetKeyOff) 32 ∧
  readPubkey s (ownerPtr receipt) = t.receiptProgram ∧
  s.readU64 (receipt + ABI.accDataLenOffset) = (if t.targetKind = 0 then 152 else 136) ∧
  s.readU32 (dataPtr receipt + 0) = (if t.targetKind = 0 then VAULT_RECEIPT_MAGIC else INS_RECEIPT_MAGIC) ∧
  readPubkey s (dataPtr receipt + if t.targetKind = 0 then 8 else 16) = t.targetKey
/-- What `SubmitReceipt` checked of an already initialized checkpoint: it belongs to this config, receipt and
    target, its epoch never moves backwards, it is unclaimed when it stays in its epoch, and moving it to a newer
    epoch with an unclaimed nonzero score needs `forfeitPrev = 1`. -/
abbrev CheckpointBound (s : SvmState) (cfg target pool chk receipt : AccountView) (forfeitPrev : UInt8) : Prop :=
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  k.magic ≠ 0 → k.magic = INC_CHK_MAGIC ∧ k.cfg = readPubkey s (keyPtr cfg) ∧
    k.receiptKey = readPubkey s (keyPtr receipt) ∧ k.target = readPubkey s (keyPtr target) ∧
    k.lastEpoch.toNat ≤ p.epoch.toNat ∧ (k.lastEpoch = p.epoch → k.hasClaimed = 0) ∧
    (k.lastEpoch ≠ p.epoch → k.hasClaimed = 1 ∨ k.epochScore = 0 ∨ forfeitPrev = 1)
/-- What a successful `SubmitReceipt` read in `s` and wrote in `s'`. `prevCounted` is the watermark in force
    (zero for a fresh checkpoint) and `epochEnd` the first slot after the pool's epoch. The checkpoint sits at the
    canonical address of `["incc", cfg.key, receipt.key]`, so a receipt has exactly one checkpoint per
    distributor, and the submission ran strictly before `claimOpenSlot` of the pool's epoch. The credited score
    uses only the shares not queued for withdrawal and the slots clipped by `uncountedSlots`. A positive score
    advances the watermark past every credited slot. Zero score preserves the watermark and both score ledgers
    relative to the checkpoint's epoch-adjusted previous score. -/
abbrev Submitted (s s' : SvmState) (cfg target pool chk receipt : AccountView) (progId : Ptr) (forfeitPrev : UInt8) :
    Prop :=
  let c := IncentiveConfig.read s (dataPtr cfg)
  let t := IncentiveTarget.read s (dataPtr target)
  let p := EpochPool.read s (dataPtr pool)
  let k := ReceiptCheckpoint.read s (dataPtr chk)
  let prevCounted := if k.magic = 0 then 0 else k.lastCountedSlot
  let epochStart := c.genesisSlot + p.epoch * c.epochLenSlots
  let shares := activeShares (s.readU64 (dataPtr receipt + if t.targetKind = 0 then 72 else 8))
    (s.readU64 (dataPtr receipt + 88))
  let dt := uncountedSlots (s.readU64 (dataPtr receipt + 104)) epochStart prevCounted s.slot
    (epochStart + c.epochLenSlots) (s.readU64 (dataPtr receipt + 112))
  let delta := receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat
  let prevScore := if k.magic = 0 ∨ k.lastEpoch < p.epoch then 0 else k.epochScore
  ReceiptGenuine s cfg target receipt progId ∧ p.cfg = readPubkey s (keyPtr cfg) ∧
  p.target = readPubkey s (keyPtr target) ∧ p.epochMintCap.toNat > 0 ∧
  s.slot.toNat < claimOpenSlotNat c.genesisSlot.toNat c.epochLenSlots.toNat p.epoch.toNat ∧
  AtCanonicalPda s chk progId TAG_INC_CHK (keyPtr cfg) (keyPtr receipt) 32 ∧
  CheckpointBound s cfg target pool chk receipt forfeitPrev ∧
  ForfeitSigned s receipt (dataPtr receipt + if t.targetKind = 0 then 40 else 48) forfeitPrev ∧
  (SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
    spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
    WritesOnly s s' [(dataPtr chk, ReceiptCheckpoint.size), (dataPtr pool, EpochPool.size)] ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastEpoch = p.epoch ∧
    (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot =
      (if delta > 0 then maxU64 (minU64 s.slot (epochStart + c.epochLenSlots)) prevCounted else prevCounted) ∧
    prevCounted.toNat ≤ (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot.toNat ∧
    (EpochPool.read s' (dataPtr pool)).totalScore.toNat = p.totalScore.toNat +
      receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat ∧
    ((delta = 0 → (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = prevScore ∧
      (EpochPool.read s' (dataPtr pool)).totalScore = p.totalScore) ∧
    (delta > 0 → ∀ start later req : UInt64,
      uncountedSlots start later (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot
        s.slot (epochStart + c.epochLenSlots) req = 0)) ∧
    (AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (ReceiptCheckpoint.read s' (dataPtr chk)).target = readPubkey s (keyPtr target)))
/-- Every successful submission authenticates account five against the live receipt's stored owner. -/
theorem submitReceipt_requires_owner_signer (input : Ptr) (s s' : SvmState)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt owner,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧ n ≥ 6 ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      nextCursor receipt s = .ok owner s ∧
      s.readU8 owner = 255 ∧ s.readU8 (owner + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey s (keyPtr owner) = readPubkey s
        (dataPtr receipt + if (IncentiveTarget.read s (dataPtr target)).targetKind = 0 then 40 else 48) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized at h
  simp only [bind_assoc, pure_bind] at h
  svm_symexec h
  refine ⟨_, _, _, _, _, _, _, _, _, hparse, hreq_20, hcursor, hcursor_1, hcursor_2,
    hcursor_3, hcursor_4, ?_, hreq_21, hreq_22⟩
  unfold AccountView.requireNonDup at hrequireNonDup_5
  svm_symexec hrequireNonDup_5
  assumption

theorem incentives_submitReceipt_readonly_and_anti_double_count (input : Ptr) (s s' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧ nextCursor pool s = .ok chk s ∧
      nextCursor chk s = .ok receipt s ∧
      Submitted s s' cfg target pool chk receipt progId (s.readU8 (ix.ptr + 1)) := by
  unfold handleSubmitReceipt claimOpenSlot checkRec checkSized checkPdaKey at h
  simp only [bind_assoc, pure_bind] at h
  svm_symexec h
  simp only [hF₂.slotEq, hF₁.slotEq] at *
  have early := claimOpenSlot_toNat hmul hadd hadd_1 hadd_2 ▸ UInt64.lt_iff_toNat_lt.mp hreq_26
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, chk, receipt, hparse, hcursor, hcursor_1, hcursor_2, hcursor_3,
    ⟨hreq_4, hreq_6, hkey, atCanonicalPda (len := 32) hF₁ hHi hderivePda hreq_23, hreq_14, hreq_16, hreq_17, hreq_18⟩,
    hkey_1, hkey_2, UInt64.lt_iff_toNat_lt.mp hreq_30,
    early, atCanonicalPda_after (len := 32) hF₁ hF₂ hHi hderivePda_1 hreq_24, fun live => ?_,
    (fun _ => ⟨owner, hcursor_4, hreq_21, hreq_22⟩), fun validChk validPool disjoint => ?_⟩
  · obtain ⟨⟨sameCfg, sameReceipt⟩, sameTarget⟩ := hreq_19.resolve_left live
    obtain ⟨magic, order⟩ := hreq_27.resolve_left live
    refine ⟨magic, sameCfg, sameReceipt, sameTarget, UInt64.le_iff_toNat_le.mp order, fun same => ?_, fun moved => ?_⟩
    · exact hreq_29.resolve_left fun stale => stale.elim live fun before => UInt64.ne_of_lt before same
    · exact or_assoc.mp (hreq_28.imp_left (Or.imp_left fun stale => stale.resolve_left (Or.rec live moved)))
  clear hderivePda hderivePda_1
  have frame : WritesOnly s s' [(dataPtr chk, ReceiptCheckpoint.size), (dataPtr pool, EpochPool.size)] := by
    writes_only_close
  have boundTarget : AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (ReceiptCheckpoint.read s' (dataPtr chk)).target = readPubkey s (keyPtr target) := by
    intro above fromChk _
    have validKey : SpanValid (keyPtr target) 32 := above
    have dst : (ReceiptCheckpoint.read s' (dataPtr chk)).target =
        (ReceiptCheckpoint.read s₈ (dataPtr chk)).target := by svm_struct_update
    have src : readPubkey s₇ (keyPtr target) = readPubkey s (keyPtr target) := by svm_struct_update
    exact dst.trans ((copyPubkeyAt_spec validChk (by decide) (spansDisjoint_sub_left validChk (by decide) fromChk)
      (Nat.le_of_lt above.2) hcopy_1).1.trans src)
  simp only [beq_iff_eq] at hs₁₂
  generalize mark : (if delta > 0 then maxU64 _ _ else _) = watermark at hs₁₂
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hs₁₃
  generalize scoreMark : (if s.readU32 (dataPtr chk + ReceiptCheckpoint.magicOff) = 0 ∨
    s.readU64 (dataPtr chk + ReceiptCheckpoint.lastEpochOff) <
      s.readU64 (dataPtr pool + EpochPool.epochOff) then (0 : UInt64)
    else s.readU64 (dataPtr chk + ReceiptCheckpoint.epochScoreOff)) = previousScore at hs₁₃
  revert hmulDiv_2 hadd_4
  clear hreq hreq_1 hreq_2 hreq_3 hreq_4 hreq_5 hreq_6 hreq_7 hreq_8 hreq_9 hreq_10 hreq_11 hreq_12 hreq_13 hreq_14
  have epoch : (ReceiptCheckpoint.read s' (dataPtr chk)).lastEpoch =
      s.readU64 (dataPtr pool + EpochPool.epochOff) := by svm_struct_update
  have counted : (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot = watermark := by svm_struct_update
  have total : (EpochPool.read s' (dataPtr pool)).totalScore =
      (EpochPool.read s (dataPtr pool)).totalScore + delta := by svm_struct_update
  have checkpointScore : (ReceiptCheckpoint.read s' (dataPtr chk)).epochScore = previousScore + delta := by
    svm_struct_update
  intro fits score
  rw [counted, total, ← mark]
  dsimp +instances only [IncentiveConfig.read, IncentiveTarget.read, EpochPool.read,
    ReceiptCheckpoint.read, receiptScoreNat] at checkpointScore ⊢
  rw [MathAuto.toNat_add_eq fits, score]
  have positive : delta > 0 ↔ delta.toNat > 0 := UInt64.lt_iff_toNat_lt
  simp only [positive, score]
  refine ⟨frame, epoch, True.intro, ?_, True.intro, ⟨?_, ?_⟩, boundTarget⟩
  · by_cases pos : delta.toNat > 0
    · rw [score] at pos
      rw [ite_eq_left pos, maxU64_toNat]
      exact Nat.le_max_right ..
    · rw [score] at pos
      rw [ite_eq_right pos]
      exact Nat.le_refl _
  · intro zero
    have empty : delta = 0 := UInt64.toNat_inj.mp (score.trans zero)
    rw [checkpointScore, empty, UInt64.add_zero, ← scoreMark]
    exact ⟨rfl, UInt64.add_zero _⟩
  · intro pos
    simp only [ite_eq_left pos]
    exact fun _ _ _ => uncountedSlots_resubmit ..
/-- A successful zero-score submission retains the previous watermark, including zero for a fresh checkpoint.
    The checked score increment is the natural-number `delta` below. -/
theorem submitReceipt_zero_delta_preserves_watermark (input : Ptr) (s s' : SvmState)
    (hLo : 265 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleSubmitReceipt input s = .ok () s') :
    ∃ n cfg ix progId target pool chk receipt,
      parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      nextCursor pool s = .ok chk s ∧ nextCursor chk s = .ok receipt s ∧
      let c := IncentiveConfig.read s (dataPtr cfg)
      let t := IncentiveTarget.read s (dataPtr target)
      let p := EpochPool.read s (dataPtr pool)
      let k := ReceiptCheckpoint.read s (dataPtr chk)
      let prevCounted := if k.magic = 0 then 0 else k.lastCountedSlot
      let epochStart := c.genesisSlot + p.epoch * c.epochLenSlots
      let shares := activeShares (s.readU64 (dataPtr receipt + if t.targetKind = 0 then 72 else 8))
        (s.readU64 (dataPtr receipt + 88))
      let dt := uncountedSlots (s.readU64 (dataPtr receipt + 104)) epochStart prevCounted s.slot
        (epochStart + c.epochLenSlots) (s.readU64 (dataPtr receipt + 112))
      let delta := receiptScoreNat shares.toNat dt.toNat c.epochLenSlots.toNat
      SpanValid (dataPtr chk) ReceiptCheckpoint.size → SpanValid (dataPtr pool) EpochPool.size →
      spansDisjoint (dataPtr chk) ReceiptCheckpoint.size (dataPtr pool) EpochPool.size →
      delta = 0 → (ReceiptCheckpoint.read s' (dataPtr chk)).lastCountedSlot = prevCounted := by
  obtain ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, info⟩ :=
    incentives_submitReceipt_readonly_and_anti_double_count input s s' hLo hHi h
  refine ⟨n, cfg, ix, progId, target, pool, chk, receipt, hp, h1, h2, h3, h4, ?_⟩
  dsimp only
  intro validChk validPool apart zero
  obtain ⟨_, _, watermark, _⟩ := info.2.2.2.2.2.2.2.2 validChk validPool apart
  simpa only [zero, Nat.lt_irrefl, ite_false] using watermark
/-- What a successful `InitEpochPool` wrote: the pool cap is this target's share
    `targetCap = floor(epochBudget * targetWeight / 10_000)` of the effective emission of the pool's epoch (not the
    whole epoch budget), within the birth-frozen schedule, and nothing is minted yet. The pool's epoch is the
    current epoch, so the cap uses the rate in force while that epoch runs, which no governance write changes
    (`effValue_timelocked`), and a past epoch can never be opened later at a different rate. The pool sits at the
    canonical address of
    `["incp", target.key, epoch]`, so each target has exactly one pool per epoch. -/
abbrev PoolOpened (s s' : SvmState) (cfg target pool : AccountView) (ix progId : Ptr) : Prop :=
  let epoch := s.readU64 (ix + 1)
  let c := IncentiveConfig.read s (dataPtr cfg)
  let bps := effValue c.activeMintBps c.pendingMintBps c.pendingMintActivateEpoch epoch
  let t := IncentiveTarget.read s (dataPtr target)
  let weight := effValue t.activeWeight t.pendingWeight t.pendingActivateEpoch epoch
  let base := baseEpochMintNat c.initEpochMint.toNat c.rampStep.toNat c.terminalEpochMint.toNat epoch.toNat
  bps.toNat ≤ 10_000 ∧ base ≤ c.terminalEpochMint.toNat ∧ epoch = currentEpoch s cfg ∧
  AtCanonicalPda s pool progId TAG_INC_POOL (keyPtr target) (ix + 1) 8 ∧
  (SpanValid (dataPtr pool) EpochPool.size →
    (EpochPool.read s' (dataPtr pool)).totalMinted = 0 ∧
    (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat =
      base * bps.toNat / 10_000 * weight.toNat / 10_000 ∧
    (EpochPool.read s' (dataPtr pool)).epochMintCap.toNat ≤ base ∧
    (AboveStack (keyPtr target) 32 →
      spansDisjoint (dataPtr pool) EpochPool.size (keyPtr target) 32 →
      (EpochPool.read s' (dataPtr pool)).target = readPubkey s (keyPtr target)))
theorem incentives_initEpochPool_cap_within_schedule (input : Ptr) (s s' : SvmState)
    (hLo : 161 ≤ s.stackSp.toNat) (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (h : handleInitEpochPool input s = .ok () s') :
    ∃ n cfg ix progId target pool, parseIxOnly input s = .ok (n, cfg, ix, progId) s ∧
      nextCursor cfg s = .ok target s ∧ nextCursor target s = .ok pool s ∧
      PoolOpened s s' cfg target pool ix.ptr progId := by
  unfold handleInitEpochPool checkRec checkSized checkPdaKey at h
  simp only [bind_assoc] at h
  svm_symexec h
  have rate : _ ≤ 10_000 := UInt64.le_iff_toNat_le.mp hreq_14.2
  have weight : _ ≤ 10_000 := UInt64.le_iff_toNat_le.mp hreq_15
  rw [baseEpochMint_toNat _ _ _ _ (UInt64.le_iff_toNat_le.mp hreq_14.1),
    show IncentivesModule.BPS_DEN.toNat = 10_000 from rfl] at hmulDiv_2
  rw [hF₁.slotEq] at hreq_13
  refine ⟨v.1, v.2.1, v.2.2.1, v.2.2.2, target, pool, hparse, hcursor, hcursor_1,
    rate, Nat.min_le_left .., hreq_13, atCanonicalPda (len := 8) hF₁ hHi hderivePda hreq_10, fun validPool => ?_⟩
  have minted : (EpochPool.read s' (dataPtr pool)).totalMinted = 0 := by svm_struct_update
  have capEq : (EpochPool.read s' (dataPtr pool)).epochMintCap = targetCap := by svm_struct_update
  refine ⟨minted, capEq ▸ hmulDiv_2_1.trans (hmulDiv_2 ▸ rfl),
    capEq ▸ hmulDiv_2_1.symm ▸ Nat.le_trans (mul_bps_div_le weight) (hmulDiv_2.symm ▸ mul_bps_div_le rate),
    fun above apart => copied_key_at_entry validPool (by decide) apart above hHi hframe (fun x => by
      split_or_imp
      all_goals exact fun w => inSpan_of_field validPool (by decide) w) hcopy_1⟩
end Percolator.Verify.AbstractIncentivesSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractIncentivesSpecs."
