import Percolator.Verify.AbstractWindDownZeroPnlResolve
/-!
# General `sweepResolvedDust` helpers (Issue #146 P1 #2)

`SweepFits`, its in-flight form `Carry`, the per-step relation `Step`, and the constructive bucket moves
(`take_pool` / `take_ins` / `take_buf` followed by `give_ins` / `give_rew`) for executing
`Core.Kernels.sweepResolvedDust` across all 8 authority combinations.
-/
namespace Percolator.Verify.AbstractResolvedSweepHelpers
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
/-- `SweepFits` with `c` atoms in flight between a bucket debit and the matching credit. Every move of the
    sweep debits one market pool and its DEX total by `c`, then credits another pair by the same `c`. -/
def Carry (D : Dex) (M : Market) (c : Nat) : Prop :=
  M.realizedPool.toNat ≤ D.totalResidual.toNat ∧ M.insurance.toNat ≤ D.totalInsurance.toNat ∧
  M.buffer.toNat ≤ D.totalBuffer.toNat ∧ M.insurance.toNat + M.buffer.toNat + M.rewardAccrued.toNat ≤
    D.totalInsurance.toNat + D.totalBuffer.toNat + D.totalRewards.toNat ∧
  D.totalInsurance.toNat + D.totalBuffer.toNat + D.totalRewards.toNat + D.totalResidual.toNat + c < 2 ^ 64
theorem SweepFits.carry {D : Dex} {M : Market} (h : SweepFits D M) : Carry D M 0 := h
/-- A sweep fragment from `s` to `t`: the DEX / market frame, the fields no branch writes, the two pools
    that stay zero once cleared, and the carry invariant at `t`. -/
structure Step (d m : Ptr) (s t : SvmState) (c : Nat) : Prop where
  mem : MemStackOr s t (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x)
  dmagic : (Dex.read t d).magic = (Dex.read s d).magic
  keep : (Market.read t m).magic = (Market.read s m).magic ∧ (Market.read t m).dex = (Market.read s m).dex ∧
    (Market.read t m).status = (Market.read s m).status ∧ (Market.read t m).totalPosPnl = (Market.read s m).totalPosPnl
  zero : ((Market.read s m).realizedPool = 0 → (Market.read t m).realizedPool = 0) ∧
    ((Market.read s m).insFronted = 0 → (Market.read t m).insFronted = 0)
  carry : Carry (Dex.read t d) (Market.read t m) c
theorem Step.refl {d m : Ptr} {s : SvmState} {c : Nat} (h : Carry (Dex.read s d) (Market.read s m) c) :
    Step d m s s c := ⟨MemStackOr.refl _ _, rfl, ⟨rfl, rfl, rfl, rfl⟩, ⟨id, id⟩, h⟩
theorem Step.trans {d m : Ptr} {s t u : SvmState} {c c' : Nat} (a : Step d m s t c) (b : Step d m t u c') :
    Step d m s u c' :=
  ⟨a.mem.trans_same b.mem, b.dmagic.trans a.dmagic, ⟨b.keep.1.trans a.keep.1, b.keep.2.1.trans a.keep.2.1,
    b.keep.2.2.1.trans a.keep.2.2.1, b.keep.2.2.2.trans a.keep.2.2.2⟩,
    ⟨b.zero.1 ∘ a.zero.1, b.zero.2 ∘ a.zero.2⟩, b.carry⟩
theorem u64_zero_of_not_pos' {x : UInt64} (h : ¬ x > 0) : x = 0 :=
  UInt64.toNat_inj.mp (Nat.eq_zero_of_not_pos fun hlt => h (UInt64.lt_iff_toNat_lt.mpr hlt))
theorem dm_frame_m {d m : Ptr} {sa sb : SvmState} {off wd : UInt64} (dspan : SpanValid d Dex.size)
    (mspan : SpanValid m Market.size) (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (fit : off.toNat + wd.toNat ≤ Market.size.toNat) (hw : StructMemWrites m [⟨off, wd⟩] sa sb) :
    Dex.read sb d = Dex.read sa d ∧ MemStackOr sa sb (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
  ⟨Dex.read_eq_of_memStackOr dspan (struct_frame_span mspan fit hw fun _ h => h) (fun _ hx hy => disj _ hx hy),
    struct_frame_span mspan fit hw fun _ h => Or.inr h⟩
theorem dm_frame_d {d m : Ptr} {sa sb : SvmState} {off wd : UInt64} (dspan : SpanValid d Dex.size)
    (mspan : SpanValid m Market.size) (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
    (fit : off.toNat + wd.toNat ≤ Dex.size.toNat) (hw : StructMemWrites d [⟨off, wd⟩] sa sb) :
    Market.read sb m = Market.read sa m ∧ MemStackOr sa sb (fun x => inSpan d Dex.size x ∨ inSpan m Market.size x) :=
  ⟨Market.read_eq_of_memStackOr mspan (struct_frame_span dspan fit hw fun _ h => h) (fun _ hx hy => disj _ hy hx),
    struct_frame_span dspan fit hw fun _ h => Or.inl h⟩
section Moves
variable {d m : Ptr} {s : SvmState} {β : Type} {k : SolanaM β} {Q : β → SvmState → Prop} {x : UInt64}
  (dspan : SpanValid d Dex.size) (mspan : SpanValid m Market.size)
  (disj : ∀ x, inSpan d Dex.size x → inSpan m Market.size x → False)
set_option hygiene false in
/-- Zero one market pool, debit its DEX total by the old value, and package the result as a `Step`. -/
local macro "take_tac " setL:ident off:ident subL:ident le:term:max c:term:max : tactic => `(tactic| (
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨rd1, w1⟩ := $setL m 0 s _ mspan rfl
  obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
  obtain ⟨_, t, hk⟩ := op17_sub_ok (err := Err.arithmeticOverflow) (ptr := d) (off := $off) $le
  obtain ⟨rd2, rfl, hn, -, w2⟩ := $subL _ _ _ _ _ _ dspan hk
  obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
  rw [hD1] at rd2 hn
  rw [rd1] at hM2
  have st : Step d m s t $c := ⟨mf1.trans_same mf2, by rw [rd2], by simp only [hM2, and_self],
    by simp only [hM2, imp_self, implies_true, and_self], by
      simp only [Carry, hM2, rd2, UInt64.toNat_zero] at hn ⊢
      omega⟩
  refine .bind_of_eq rfl (.bind_of_eq hk ?_)))
set_option hygiene false in
/-- Credit one market pool and its DEX total by the amount in flight. -/
local macro "give_tac " fM:ident offM:ident rdM:ident fD:ident offD:ident rdD:ident : tactic => `(tactic| (
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  obtain ⟨_, s1, hk1⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := m) (off := $offM) (delta := x)
    (show ($fM (Market.read s m)).toNat + _ < _ from by omega)
  obtain ⟨rd1, rfl, hn1, -, w1⟩ := $rdM _ _ _ _ _ mspan hk1
  obtain ⟨hD1, mf1⟩ := dm_frame_m dspan mspan disj (by decide) w1
  obtain ⟨_, t, hk2⟩ := op17_add_ok (err := Err.arithmeticOverflow) (ptr := d) (off := $offD) (delta := x)
    (show ($fD (Dex.read s1 d)).toNat + _ < _ from hD1.symm ▸ (by omega))
  obtain ⟨rd2, rfl, hn2, -, w2⟩ := $rdD _ _ _ _ _ dspan hk2
  obtain ⟨hM2, mf2⟩ := dm_frame_d dspan mspan disj (by decide) w2
  rw [hD1] at rd2 hn2
  rw [rd1] at hM2
  exact .bind_of_eq hk1 (.bind_of_eq hk2 (next t ⟨mf1.trans_same mf2, by rw [rd2], by simp only [hM2, and_self],
    by simp only [hM2, imp_self, and_self], by
      simp only [Carry, hM2, rd2] at hn1 hn2 ⊢
      omega⟩))))
include dspan mspan disj
/-- Clear the realized pool and debit the DEX residual by the same dust. -/
theorem take_pool (hc : Carry (Dex.read s d) (Market.read s m) 0)
    (next : ∀ t, Step d m s t (Market.read s m).realizedPool.toNat → (Market.read t m).realizedPool = 0 →
      ExecOk k t Q) :
    ExecOk (Market.set_realizedPool m 0 >>= fun _ =>
      Dex.sub_totalResidual d (Market.read s m).realizedPool >>= fun _ => k) s Q := by
  take_tac Market.read_after_set_realizedPool Dex.totalResidualOff Dex.read_after_sub_totalResidual
    (show _ ≤ (Dex.read _ d).totalResidual.toNat from hD1.symm ▸ h1) (Market.read s m).realizedPool.toNat
  exact next t st (by rw [hM2])
/-- Clear orphaned market insurance and debit the DEX insurance total. -/
theorem take_ins (hc : Carry (Dex.read s d) (Market.read s m) 0)
    (next : ∀ t, Step d m s t (Market.read s m).insurance.toNat → ExecOk k t Q) :
    ExecOk (Market.set_insurance m 0 >>= fun _ =>
      Dex.sub_totalInsurance d (Market.read s m).insurance >>= fun _ => k) s Q := by
  take_tac Market.read_after_set_insurance Dex.totalInsuranceOff Dex.read_after_sub_totalInsurance
    (show _ ≤ (Dex.read _ d).totalInsurance.toNat from hD1.symm ▸ h2) (Market.read s m).insurance.toNat
  exact next t st
/-- Clear the orphaned market buffer and debit the DEX buffer total. -/
theorem take_buf (hc : Carry (Dex.read s d) (Market.read s m) 0)
    (next : ∀ t, Step d m s t (Market.read s m).buffer.toNat → ExecOk k t Q) :
    ExecOk (Market.set_buffer m 0 >>= fun _ =>
      Dex.sub_totalBuffer d (Market.read s m).buffer >>= fun _ => k) s Q := by
  take_tac Market.read_after_set_buffer Dex.totalBufferOff Dex.read_after_sub_totalBuffer
    (show _ ≤ (Dex.read _ d).totalBuffer.toNat from hD1.symm ▸ h3) (Market.read s m).buffer.toNat
  exact next t st
/-- Credit the amount in flight to market insurance and the DEX insurance total. -/
theorem give_ins (hc : Carry (Dex.read s d) (Market.read s m) x.toNat) (next : ∀ t, Step d m s t 0 → ExecOk k t Q) :
    ExecOk (Market.add_insurance m x >>= fun _ => Dex.add_totalInsurance d x >>= fun _ => k) s Q := by
  give_tac Market.insurance Market.insuranceOff Market.read_after_add_insurance
    Dex.totalInsurance Dex.totalInsuranceOff Dex.read_after_add_totalInsurance
/-- Credit the amount in flight to accrued rewards and the DEX reward total. -/
theorem give_rew (hc : Carry (Dex.read s d) (Market.read s m) x.toNat) (next : ∀ t, Step d m s t 0 → ExecOk k t Q) :
    ExecOk (Market.add_rewardAccrued m x >>= fun _ => Dex.add_totalRewards d x >>= fun _ => k) s Q := by
  give_tac Market.rewardAccrued Market.rewardAccruedOff Market.read_after_add_rewardAccrued
    Dex.totalRewards Dex.totalRewardsOff Dex.read_after_add_totalRewards
/-- Clear `insFronted` on a resolved market. No bucket moves. -/
theorem set_fronted (hc : Carry (Dex.read s d) (Market.read s m) 0)
    (next : ∀ t, Step d m s t 0 → (Market.read t m).insFronted = 0 → ExecOk k t Q) :
    ExecOk (Market.set_insFronted m 0 >>= fun _ => k) s Q := by
  obtain ⟨rd, w⟩ := Market.read_after_set_insFronted m 0 s _ mspan rfl
  obtain ⟨hD, mf⟩ := dm_frame_m dspan mspan disj (by decide) w
  exact .bind_of_eq rfl (next _ ⟨mf, by rw [hD], by simp only [rd, and_self],
    by simp only [rd, imp_self, implies_true, and_self], by simpa only [Carry, rd, hD] using hc⟩ (by rw [rd]))
end Moves
end Percolator.Verify.AbstractResolvedSweepHelpers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolvedSweepHelpers."
