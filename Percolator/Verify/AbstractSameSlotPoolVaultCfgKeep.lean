import Percolator.Verify.AbstractSameSlotPoolVaultPres
import Percolator.Verify.AbstractExactVaultSpecFrame

/-!
`CfgKeep`: the CPI configuration (`cpiHandler`, `callerSlotPrivileges`, `linkedCalleeProgs`) and the transaction
allocation counter are untouched by the non-CPI kernels of `PercolatorVault` Ops 2/3 (clock, fresh NAV scan,
spot alignment, `zeroWords`). One symbolic execution per kernel, shared by the `DepCfg`, `PrivCfg` and `TxKeep`
projections of Issues #138, #171 and #176.
-/

namespace Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

open LeanSVM LeanSVM.Verify Percolator
open Percolator.PercolatorVault

/-- No non-memory, non-stack-pointer field that a CPI consults has changed. -/
def CfgKeep (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.callerSlotPrivileges = s.callerSlotPrivileges ∧
    t.linkedCalleeProgs = s.linkedCalleeProgs ∧ t.txDataAllocated = s.txDataAllocated

theorem CfgKeep.rfl {s : SvmState} : CfgKeep s s := ⟨Eq.refl _, Eq.refl _, Eq.refl _, Eq.refl _⟩

theorem CfgKeep.trans {s u t : SvmState} (h1 : CfgKeep s u) (h2 : CfgKeep u t) : CfgKeep s t :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩

private theorem rem_dec {rem : UInt64} (pos : rem > 0) : (rem - 1).toNat < rem.toNat := by
  have pos : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp pos
  rw [u64_sub_toNat_noWrap (by change 1 ≤ rem.toNat
                               omega)]
  change rem.toNat - 1 < rem.toNat
  omega

theorem keep_mul_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64 a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64 a b d s = .ok q u ∧ CfgKeep s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  rcases MathSpecs.mulDiv64_state_eq _ _ _ _ _ _ head with rfl | rfl
  all_goals exact ⟨q, _, head, CfgKeep.rfl, tail⟩

private theorem ceil_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {a b d : UInt64} {s t : SvmState}
    (run : (Math.mulDiv64Ceil a b d >>= f) s = .ok r t) :
    ∃ q u, Math.mulDiv64Ceil a b d s = .ok q u ∧ CfgKeep s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have hcfg : CfgKeep s u := by
    unfold Math.mulDiv64Ceil at head
    svm_symexec +split head using [keep_mul_step]
    all_goals simp_all only [CfgKeep, and_self]
  exact ⟨q, u, head, hcfg, tail⟩

private theorem margin_step {β : Type} {f : UInt64 → SolanaM β} {r : β}
    {eff oi raw mark bps floor : UInt64} {s t : SvmState}
    (run : (pvComputeMarginWithAdlFloor eff oi raw mark bps floor >>= f) s = .ok r t) :
    ∃ q u, pvComputeMarginWithAdlFloor eff oi raw mark bps floor s = .ok q u ∧
      CfgKeep s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  have hcfg : CfgKeep s u := by
    unfold pvComputeMarginWithAdlFloor at head
    svm_symexec +split head using [ceil_step]
    all_goals simp_all only [CfgKeep, and_self]
  exact ⟨q, u, head, hcfg, tail⟩

private theorem mkt_keep {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () t) : CfgKeep s t := by
  unfold verifyLegMarketEntryKLoop at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, ceil_step, margin_step]
  all_goals first | exact mkt_keep run | cases run | simp_all only [CfgKeep, and_self]
termination_by rem.toNat
decreasing_by exact rem_dec (by assumption)

private theorem mkt_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {mkt lp perc slot rem : UInt64} {mode : UInt8} {s t : SvmState}
    (run : (verifyLegMarketEntryKLoop mkt lp perc slot rem mode >>= f) s = .ok r t) :
    ∃ u, verifyLegMarketEntryKLoop mkt lp perc slot rem mode s = .ok () u ∧
      CfgKeep s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, mkt_keep head, tail⟩

private theorem scan_keep {data ctx slot idx acc q : UInt64} {mode : UInt8} {s t : SvmState}
    (run : scanPvPflPosPnlLoop data ctx slot idx acc mode s = .ok q t) : CfgKeep s t := by
  unfold scanPvPflPosPnlLoop at run
  svm_symexec +split run using [mkt_step]
  all_goals
    first
    | subst t
      exact CfgKeep.rfl
    | have tail := scan_keep run
      simp_all only [CfgKeep, and_self]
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
      CfgKeep s u ∧ f q u = .ok r t := by
  obtain ⟨q, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨q, u, head, scan_keep head, tail⟩

theorem nav_keep {data ctx slot : UInt64} {pfl perc : AccountView} {mode : UInt8}
    {s t : SvmState} {q : UInt64 × UInt64}
    (run : loadFreshPvNav data pfl perc ctx slot mode s = .ok q t) : CfgKeep s t := by
  unfold loadFreshPvNav at run
  svm_symexec run using [scan_step]
  assumption

private theorem pair_keep {vData ammData : Ptr} {perc market feed : AccountView}
    {slot ts : UInt64} {isWithdraw : Bool} {s t : SvmState}
    (run : pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () t) :
    CfgKeep s t := by
  haveI : ∀ d mid i n, SvmPeel.PureOp (OracleAmmMatcher.findAmmMarketSlotLoop d mid i n) :=
    fun d mid i n => ⟨Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop d mid i n⟩
  haveI : ∀ feed a b c ft p q m cs ct,
      SvmPeel.PureOp (OracleAdapter.parseOracleFeed feed a b c ft p q m cs ct) :=
    fun feed a b c ft p q m cs ct => ⟨AbstractExactVaultSpecFrame.oracle_pure feed a b c ft p q m cs ct⟩
  unfold pvDepositPairAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, keep_mul_step]
  all_goals
    first
    | assumption
    | subst t
      exact CfgKeep.rfl

private theorem pair_step {β : Type} {f : Unit → SolanaM β} {r : β}
    {vData ammData : Ptr} {perc market feed : AccountView} {slot ts : UInt64} {isWithdraw : Bool}
    {s t : SvmState}
    (run : (pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw >>= f) s =
      .ok r t) :
    ∃ u, pvDepositPairAligned vData ammData perc market feed slot ts isWithdraw s = .ok () u ∧
      CfgKeep s u ∧ f () u = .ok r t := by
  obtain ⟨⟨⟩, u, head, tail⟩ := (bind_ok_iff ..).mp run
  exact ⟨u, head, pair_keep head, tail⟩

private theorem pairs_keep {vData ammData : Ptr} {perc : AccountView}
    {mc fc rem slot ts : UInt64} {isWithdraw : Bool} {s t : SvmState}
    (run : pvDepositPairsLoop vData ammData perc mc fc rem slot ts isWithdraw s = .ok () t) :
    CfgKeep s t := by
  unfold pvDepositPairsLoop at run
  svm_symexec +split run using [pair_step]
  · have tail := pairs_keep run
    simp_all only [CfgKeep, and_self]
  · subst t
    exact CfgKeep.rfl
termination_by rem.toNat
decreasing_by exact rem_dec (by assumption)

theorem clock_keep {p rc : UInt64} {s t : SvmState}
    (run : sysGetClock p s = .ok rc t) : CfgKeep s t := by
  unfold sysGetClock at run
  split at run
  · cases run
    exact CfgKeep.rfl
  · split at run
    · cases run
    · cases run
      exact CfgKeep.rfl

theorem spot_keep {vData ctx : Ptr} {isWithdraw : Bool} {pfl perc : AccountView}
    {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : pvCheckDepositSpotAligned vData pfl perc ctx isWithdraw s = .ok () t) : CfgKeep s t := by
  haveI : ∀ cur rem, SvmPeel.PureOp (pvSkipAccounts cur rem) :=
    fun cur rem => ⟨AbstractExactVaultSpecFrame.skip_pure cur rem⟩
  unfold pvCheckDepositSpotAligned at run
  svm_symexec +split run using [PercolatorVault.requireNonDup, OracleAdapter.getClockSlotAndTs]
  all_goals try exact room
  · simpa only [CfgKeep, hs₁, SymExec.withStackSp] using (clock_keep hclock).trans (pairs_keep run)
  · subst t
    exact CfgKeep.rfl

theorem getClockSlot_keep {slot : UInt64} {s t : SvmState} (room : 40 ≤ s.stackSp.toNat)
    (run : PercolatorVault.getClockSlot s = .ok slot t) : CfgKeep s t := by
  unfold PercolatorVault.getClockSlot at run
  svm_symexec run
  simpa only [CfgKeep, hs₁, SymExec.withStackSp] using clock_keep hclock

theorem zeroWords_keep (base off count : Ptr) {s t : SvmState}
    (run : CPI.zeroWords base off count s = .ok () t) : CfgKeep s t := by
  suffices ∀ n o c, c.toNat = n → ∀ s t, CPI.zeroWords base o c s = .ok () t → CfgKeep s t from
    this count.toNat off count rfl s t run
  intro n
  induction n with
  | zero =>
      intro o c eq s t run
      have hz : c = 0 := UInt64.toNat_inj.mp eq
      subst c
      rw [CPI.zeroWords.eq_def] at run
      simp only [beq_self_eq_true, ↓reduceDIte, pure_ok_iff] at run
      exact run.2 ▸ CfgKeep.rfl
  | succ n ih =>
      intro o c eq s t run
      have ne : (c == 0) = false := beq_false_of_ne (fun hz => by rw [hz] at eq
                                                                  contradiction)
      rw [CPI.zeroWords.eq_def] at run
      simp only [ne, Bool.false_eq_true, ↓reduceDIte] at run
      obtain ⟨_, mid, store, rest⟩ := (bind_ok_iff ..).mp run
      have m1 : CfgKeep s mid := by
        cases store
        exact CfgKeep.rfl
      have next : (c - 1).toNat = n := by
        rw [u64_sub_toNat_noWrap (by change 1 ≤ c.toNat
                                     omega)]
        change c.toNat - 1 = n
        omega
      exact m1.trans (ih (o + 8) (c - 1) next mid t rest)

end Percolator.Verify.AbstractSameSlotPoolVaultDepCfg

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSameSlotPoolVaultDepCfg."
