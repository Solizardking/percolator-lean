import Percolator.Verify.TypedSameSlotPoolVaultDepBook
import Percolator.Verify.AbstractVaultWithdrawExistsC
import LeanSVM.Verify.Hygiene

/-!
Preservation of `cpiHandler`, `callerSlotPrivileges`, and `linkedCalleeProgs` (`PrivCfg`)
across all pre-CPI stages of `PercolatorVault` Op 2 (`DepositVault`) and Op 3 (`WithdrawVault`).
-/

namespace Percolator.Verify.TypedVaultQueueCpiPriv

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec
open Percolator Percolator.PercolatorVault OracleAdapter
open Percolator.Verify.TypedShareLedgerVaultDeposit
open Percolator.Verify.TypedSameSlotPoolVaultDepCfg

/-- Preservation of all three CPI-configuration fields across non-CPI execution. -/
def PrivCfg (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧
  t.callerSlotPrivileges = s.callerSlotPrivileges ∧
  t.linkedCalleeProgs = s.linkedCalleeProgs

theorem PrivCfg.rfl {s : SvmState} : PrivCfg s s := ⟨Eq.refl _, Eq.refl _, Eq.refl _⟩

theorem PrivCfg.trans {s u t : SvmState} (h1 : PrivCfg s u) (h2 : PrivCfg u t) : PrivCfg s t :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem writeU64_priv (s : SvmState) (p v : UInt64) :
    (s.writeU64 p v).callerSlotPrivileges = s.callerSlotPrivileges := rfl

theorem writeU32_priv (s : SvmState) (p : UInt64) (v : UInt32) :
    (s.writeU32 p v).callerSlotPrivileges = s.callerSlotPrivileges := rfl

theorem writeU32_linked (s : SvmState) (p : UInt64) (v : UInt32) :
    (s.writeU32 p v).linkedCalleeProgs = s.linkedCalleeProgs := rfl

private theorem pure_scale64 (a b : UInt64) : PureM (scaleU64ToE6 a b) := by
  unfold scaleU64ToE6
  exact SvmPeel.PureOp.pureM

private theorem pure_scale64c (a b : UInt64) : PureM (scaleU64ToE6Ceil a b) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  unfold scaleU64ToE6Ceil
  exact SvmPeel.PureOp.pureM

private theorem pure_div128 (a b c : UInt64) : PureM (divU128By64 a b c) := by
  unfold divU128By64
  exact SvmPeel.PureOp.pureM

private theorem pure_div128c (a b c : UInt64) : PureM (divU128By64Ceil a b c) := by
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold divU128By64Ceil
  exact SvmPeel.PureOp.pureM

private theorem pure_scale128 (a b c : UInt64) : PureM (scaleU128ToE6 a b c) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  unfold scaleU128ToE6
  exact SvmPeel.PureOp.pureM

private theorem pure_parse (feed : AccountView) (a b c : Ptr) (ft : UInt8)
    (p q : Bool) (m cs ct : UInt64) : PureM (parseOracleFeed feed a b c ft p q m cs ct) := by
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6 a b) := fun a b => ⟨pure_scale64 a b⟩
  haveI : ∀ a b, SvmPeel.PureOp (scaleU64ToE6Ceil a b) := fun a b => ⟨pure_scale64c a b⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64 a b c) := fun a b c => ⟨pure_div128 a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (divU128By64Ceil a b c) := fun a b c => ⟨pure_div128c a b c⟩
  haveI : ∀ a b c, SvmPeel.PureOp (scaleU128ToE6 a b c) := fun a b c => ⟨pure_scale128 a b c⟩
  unfold parseOracleFeed
  dsimp only
  repeat'
    first
    | exact SvmPeel.PureOp.pureM
    | refine PureM.bind SvmPeel.PureOp.pureM fun _ => ?_
    | refine PureM.ite _ (fun _ => ?_) fun _ => ?_

private theorem skip_pure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  intro s r t run
  unfold pvSkipAccounts at run
  split at run
  · obtain ⟨next, u, head, tail⟩ := (bind_ok_iff ..).mp run
    have same := SvmPeel.PureOp.pureM s next u head
    subst u
    exact skip_pure next (rem - 1) s r t tail
  · exact ((pure_ok_iff ..).mp run).2
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by change 1 ≤ rem.toNat
                               omega)]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem sysClock_priv {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : PrivCfg s t := by
  unfold sysGetClock at run
  split at run
  · cases run
    exact PrivCfg.rfl
  · split at run
    · cases run
    · cases run
      exact PrivCfg.rfl

theorem getClockSlot_priv {slot : UInt64} {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) : PrivCfg s t := by
  unfold PercolatorVault.getClockSlot at run
  svm_symexec run
  have hc := sysClock_priv hclock
  simpa only [PrivCfg, hs₁, SymExec.withStackSp] using hc

theorem mul_priv_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ PrivCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ head with rfl | rfl
  all_goals exact ⟨q, _, head, PrivCfg.rfl, tail⟩

private theorem ceil_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ PrivCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have h : PrivCfg s u := by
    unfold Math.mulDiv64Ceil at head
    svm_symexec +split head using [mul_priv_step]
    all_goals simp_all only [PrivCfg, and_self]
  exact ⟨q, u, head, h, tail⟩

private theorem margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      PrivCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have h : PrivCfg s u := by
    unfold pvComputeMarginWithAdlFloor at head
    svm_symexec +split head using [ceil_step]
    all_goals simp_all only [PrivCfg, and_self]
  exact ⟨q, u, head, h, tail⟩

private theorem mkt_priv {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) : PrivCfg s t := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, ceil_step, margin_step]
  all_goals first | exact mkt_priv run | cases run | simp_all only [PrivCfg, and_self]
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by change 1 ≤ rem.toNat
                               omega)]
  change rem.toNat - 1 < rem.toNat
  omega

private theorem mkt_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      PrivCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, mkt_priv head, tail⟩

private theorem scan_priv {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) : PrivCfg s t := by
  unfold scanPvPflPosPnlLoop at run
  svm_symexec +split run using [mkt_step]
  all_goals
    first
    | subst t
      exact PrivCfg.rfl
    | have tail := scan_priv run
      simp_all only [PrivCfg, and_self]
termination_by MAX_LEGS.toNat - idx.toNat
decreasing_by
  all_goals
    have less : idx.toNat < MAX_LEGS.toNat :=
      UInt64.lt_iff_toNat_lt.mp (by assumption : idx < MAX_LEGS)
    have next : (idx + 1).toNat = idx.toNat + 1 :=
      u64_add_toNat_noWrap (by change idx.toNat + 1 < 2 ^ 64
                               change idx.toNat < 8 at less
                               omega)
    rw [next]
    omega

private theorem scan_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {data ctx slot idx acc : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (scanPvPflPosPnlLoop data ctx slot idx acc mode >>= f) s = .ok r t) :
    ∃ q u, scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q u ∧
      PrivCfg s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, scan_priv head, tail⟩

theorem loadFreshPvNav_priv {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : PrivCfg s t := by
  unfold loadFreshPvNav at run
  svm_symexec run using [scan_step]
  assumption

private theorem pair_priv {vData ammData : Ptr} {perc mkt feed : AccountView}
    {slot ts : UInt64} {isW : Bool} {s t : SvmState}
    (run : pvDepositPairAligned vData ammData perc mkt feed slot ts isW s = .ok () t) :
    PrivCfg s t := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨pure_parse feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, mul_priv_step]
  all_goals
    first
    | assumption
    | subst t
      exact PrivCfg.rfl

private theorem pair_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc mkt feed : AccountView} {slot ts : UInt64} {isW : Bool}
    {s t : SvmState}
    (run : (pvDepositPairAligned vData ammData perc mkt feed slot ts isW >>= f) s = .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc mkt feed slot ts isW s = .ok () u ∧
      PrivCfg s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, pair_priv head, tail⟩

private theorem pairs_priv {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {isW : Bool} {s t : SvmState}
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isW s = .ok () t) :
    PrivCfg s t := by
  unfold pvDepositPairsLoop at run
  svm_symexec +split run using [pair_step]
  · have tail := pairs_priv run
    simp_all only [PrivCfg, and_self]
  · subst t
    exact PrivCfg.rfl
termination_by rem.toNat
decreasing_by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp (by assumption : rem > 0)
  rw [u64_sub_toNat_noWrap (by change 1 ≤ rem.toNat
                               omega)]
  change rem.toNat - 1 < rem.toNat
  omega

theorem spotAligned_priv {vData ctx : Ptr} {isW : Bool} {pfl perc : AccountView}
    {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isW s = .ok () t) : PrivCfg s t := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) := fun cur rem => ⟨skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals try exact room
  · have hAll := (sysClock_priv hclock).trans (pairs_priv run)
    simpa only [PrivCfg, hs₁, SymExec.withStackSp] using hAll
  · subst t
    exact PrivCfg.rfl

theorem zeroWords_priv (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) : PrivCfg s t := by
  suffices ∀ n o c, c.toNat = n → ∀ s t, CPI.zeroWords base o c s = .ok () t → PrivCfg s t from
    this count.toNat off count rfl s t run
  intro n
  induction n with
  | zero =>
      intro o c eq s t run
      have hz : c = 0 := UInt64.toNat_inj.mp eq
      subst c
      rw [CPI.zeroWords.eq_def] at run
      simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at run
      exact run.2 ▸ PrivCfg.rfl
  | succ n ih =>
      intro o c eq s t run
      have ne : (c == 0) = false := beq_false_of_ne (fun hz => by rw [hz] at eq
                                                                  contradiction)
      rw [CPI.zeroWords.eq_def] at run
      simp only [ne, Bool.false_eq_true, ↓reduceDIte] at run
      obtain ⟨_, mid, store, rest⟩ := (bind_ok_iff ..).mp run
      have next : (c - 1).toNat = n := by
        rw [u64_sub_toNat_noWrap (by change 1 ≤ c.toNat
                                     omega)]
        change c.toNat - 1 = n
        omega
      have m1 : PrivCfg s mid := by
        cases store
        exact PrivCfg.rfl
      exact m1.trans (ih (o + 8) (c - 1) next mid t rest)

#print axioms getClockSlot_priv
#print axioms loadFreshPvNav_priv
#print axioms spotAligned_priv
#print axioms zeroWords_priv

end Percolator.Verify.TypedVaultQueueCpiPriv

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiPriv."
