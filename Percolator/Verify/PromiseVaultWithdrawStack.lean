import Percolator.Verify.TypedOracleAmmSpecs

/-!
# Vault `Withdraw` stack budget

`stackAlloc` never fails in the model, so every `mulDiv64` value fact needs `8 ≤ stackSp`. This file bounds the stack
the vault withdraw path uses ahead of its payout division: `Uses k m` says `m` lowers `stackSp` by at most `k` bytes
and leaves memory at or above the entry `stackSp` alone. `withdraw_room` turns one entry premise on `stackSp` into the
room the payout division needs.
-/

namespace Percolator.Verify.PromiseVaultWithdrawStack

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.DoStep LeanSVM.Verify.SvmPeel
open Percolator Percolator.PercolatorVault

/-- With `k` bytes of room, `m` lowers `stackSp` by at most `k` and keeps memory at or above the entry `stackSp`. -/
def Uses {α : Type} (k : Nat) (m : SolanaM α) : Prop :=
  ∀ s a t, m s = .ok a t → k ≤ s.stackSp.toNat → s.stackSp.toNat ≤ t.stackSp.toNat + k ∧
    t.stackSp.toNat ≤ s.stackSp.toNat ∧ ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x

theorem Uses.pure {α : Type} {m : SolanaM α} (hp : PureM m) : Uses 0 m := fun s a t h _ => by
  cases hp s a t h
  exact ⟨Nat.le_add_right _ _, Nat.le_refl _, fun _ _ => rfl⟩

theorem Uses.mono {α : Type} {m : SolanaM α} {k n : Nat} (h : Uses k m) (le : k ≤ n) : Uses n m := fun s a t run room =>
  have ⟨lo, hi, mem⟩ := h s a t run (Nat.le_trans le room)
  ⟨by omega, hi, mem⟩

theorem Uses.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {j k : Nat} (hm : Uses j m)
    (hf : ∀ a, Uses k (f a)) : Uses (j + k) (m >>= f) := fun s b t run room => by
  obtain ⟨a, u, first, rest⟩ := (bind_ok_iff ..).mp run
  obtain ⟨lo, hi, mem⟩ := hm s a u first (by omega)
  obtain ⟨lo', hi', mem'⟩ := hf a u b t rest (by omega)
  exact ⟨by omega, by omega, fun x hx => (mem' x (by omega)).trans (mem x hx)⟩

theorem Uses.ite {α : Type} {c : Prop} [Decidable c] {x y : SolanaM α} {j k : Nat} (hx : Uses j x) (hy : Uses k y) :
    Uses (max j k) (if c then x else y) := by
  split
  · exact hx.mono (Nat.le_max_left _ _)
  · exact hy.mono (Nat.le_max_right _ _)

theorem Uses.dite {α : Type} {c : Prop} [Decidable c] {x : c → SolanaM α} {y : ¬ c → SolanaM α} {j k : Nat}
    (hx : ∀ h, Uses j (x h)) (hy : ∀ h, Uses k (y h)) : Uses (max j k) (if h : c then x h else y h) := by
  split
  · exact (hx _).mono (Nat.le_max_left _ _)
  · exact (hy _).mono (Nat.le_max_right _ _)

private theorem subNat (a b : UInt64) (k : Nat) (hk : b.toNat = k) (le : k ≤ a.toNat) : (a - b).toNat = a.toNat - k :=
  hk ▸ UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hk ▸ le))

private theorem ofSpec {s t : SvmState} (room : 8 ≤ s.stackSp.toNat)
    (sp : t.stackSp = s.stackSp ∨ t.stackSp = s.stackSp - 8)
    (mem : ∀ x : UInt64, (x < s.stackSp - 8 ∨ s.stackSp ≤ x) → t.mem x = s.mem x) :
    s.stackSp.toNat ≤ t.stackSp.toNat + 8 ∧ t.stackSp.toNat ≤ s.stackSp.toNat ∧
      ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x := by
  have sub := subNat s.stackSp 8 8 rfl room
  refine ⟨?_, ?_, fun x hx => mem x (.inr (UInt64.le_iff_toNat_le.mpr hx))⟩
  all_goals rcases sp with e | e
  all_goals rw [e]
  all_goals omega

theorem Uses.md (a b d : UInt64) : Uses 8 (Math.mulDiv64 a b d) := fun s q t run room =>
  have ⟨_, _, sp, mem⟩ := Math.mulDiv64_ok_spec a b d q s t room run
  ofSpec room sp mem

theorem Uses.mdc (a b d : UInt64) : Uses 8 (Math.mulDiv64Ceil a b d) := fun s q t run room =>
  have ⟨_, _, sp, mem⟩ := Math.mulDiv64Ceil_ok_spec a b d q s t room run
  ofSpec room sp mem

/-- A clock read: a `40`-byte frame, the syscall into it, then pure reads. -/
theorem Uses.clock {α : Type} {k : Ptr → UInt64 → SolanaM α} (hk : ∀ buf rc, PureM (k buf rc)) :
    Uses 40 (stackAlloc 40 >>= fun buf => sysGetClock buf >>= k buf) := fun s a t run room => by
  obtain ⟨buf, s0, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, rfl⟩ := (stackAlloc_ok_iff ..).mp alloc
  obtain ⟨rc, s1, -, -, frame, stack, run⟩ := SymExec.step_sysGetClock run
  cases hk _ _ _ _ _ run
  have sub := subNat s.stackSp 40 40 rfl room
  have lo := stack.1
  have hi := stack.2
  refine ⟨?_, ?_, fun x hx => frame.mem x fun bad => ?_⟩
  · change s.stackSp.toNat ≤ t.stackSp.toNat + 40
    change (s.stackSp - 40).toNat - 0 ≤ _ at lo
    omega
  · change t.stackSp.toNat ≤ (s.stackSp - 40).toNat at hi
    omega
  · have lt := x.toNat_lt
    rcases bad with below | span
    · change x.toNat < (s.stackSp - 40).toNat at below
      omega
    · unfold SymExec.WSpan at span
      change (x.toNat + (2 ^ 64 - (s.stackSp - 40).toNat)) % 2 ^ 64 < 40 at span
      omega

local macro "uses_step" : tactic => `(tactic| with_reducible first
  | exact Uses.pure PureOp.pureM | exact Uses.md _ _ _ | exact Uses.mdc _ _ _
  | apply Uses.bind | apply Uses.ite | apply Uses.dite | intro _ | dsimp only | split)

private theorem legUses (lp key cur : UInt64) (mode : UInt8) (m rem : UInt64) :
    Uses 24 (verifyLegMarketEntryKLoop m lp key cur rem mode) := by
  induction m, rem using verifyLegMarketEntryKLoop.induct with
  | case1 m rem _ ih =>
    rw [verifyLegMarketEntryKLoop]
    unfold pvComputeMarginWithAdlFloor
    apply Uses.mono
    repeat' with_reducible first | exact ih _ | uses_step
    omega
  | case2 m rem h =>
    rw [verifyLegMarketEntryKLoop, dite_eq_right h]
    exact (Uses.pure PureOp.pureM).mono (Nat.zero_le _)

private theorem scanUses (f mCtx cur : UInt64) (mode : UInt8) (idx acc : UInt64) :
    Uses (24 * (8 - idx.toNat)) (scanPvPflPosPnlLoop f mCtx cur idx acc mode) := by
  induction idx, acc using scanPvPflPosPnlLoop.induct f with
  | case1 idx acc lt ih ih' =>
    have lt8 : idx.toNat < 8 := UInt64.lt_iff_toNat_lt.mp lt
    have next : (idx + 1).toNat = idx.toNat + 1 :=
      (UInt64.toNat_add idx 1).trans (Nat.mod_eq_of_lt (show idx.toNat + 1 < 2 ^ 64 by omega))
    rw [scanPvPflPosPnlLoop]
    apply Uses.mono
    repeat' with_reducible first | exact ih _ | exact ih' | exact legUses _ _ _ _ _ _ | uses_step
    omega
  | case2 idx acc h =>
    rw [scanPvPflPosPnlLoop, dite_eq_right h]
    exact (Uses.pure PureOp.pureM).mono (Nat.zero_le _)

/-- `loadFreshPvNav` scans `8` legs, and each leg check runs at most three ceiling divisions. -/
theorem navUses (v : Ptr) (pfl perc : AccountView) (mCtx : Ptr) (cur : UInt64) (mode : UInt8) :
    Uses 192 (loadFreshPvNav v pfl perc mCtx cur mode) := by
  unfold loadFreshPvNav
  apply Uses.mono
  repeat' with_reducible first | exact scanUses _ _ _ _ _ _ | uses_step
  decide

private theorem feedPure (feed : AccountView) (k o f : Ptr) (ty : UInt8) (pin stale : Bool) (age cur ts : UInt64) :
    PureM (OracleAdapter.parseOracleFeed feed k o f ty pin stale age cur ts) := by
  unfold OracleAdapter.parseOracleFeed OracleAdapter.scaleU64ToE6Ceil OracleAdapter.scaleU128ToE6
    OracleAdapter.divU128By64Ceil OracleAdapter.scaleU64ToE6 OracleAdapter.divU128By64
  dsimp only
  repeat' with_reducible first | exact PureOp.pureM | apply PureM.bind | apply PureM.ite | intro _ | split

private theorem pairUses (v amm : Ptr) (perc mkt feed : AccountView) (cur ts : UInt64) (w : Bool) :
    Uses 8 (pvDepositPairAligned v amm perc mkt feed cur ts w) := by
  unfold pvDepositPairAligned
  apply Uses.mono
  repeat' with_reducible first
    | exact Uses.pure (TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop _ _ _ _)
    | exact Uses.pure (feedPure _ _ _ _ _ _ _ _ _ _) | uses_step
  omega

private theorem pairsUses (v amm : Ptr) (perc : AccountView) (cur ts : UInt64) (w : Bool) (mc fc rem : UInt64) :
    Uses (8 * rem.toNat) (pvDepositPairsLoop v amm perc mc fc rem cur ts w) := by
  induction mc, fc, rem using pvDepositPairsLoop.induct with
  | case1 mc fc rem pos ih =>
    have pos' : 0 < rem.toNat := UInt64.lt_iff_toNat_lt.mp pos
    have prev := subNat rem 1 1 rfl pos'
    rw [pvDepositPairsLoop]
    apply Uses.mono
    repeat' with_reducible first | exact ih _ _ | exact pairUses _ _ _ _ _ _ _ _ | uses_step
    omega
  | case2 mc fc rem h =>
    rw [pvDepositPairsLoop, dite_eq_right h]
    exact (Uses.pure PureOp.pureM).mono (Nat.zero_le _)

private theorem skipPure (cur rem : UInt64) : PureM (pvSkipAccounts cur rem) := by
  induction cur, rem using pvSkipAccounts.induct with
  | case1 cur rem pos ih =>
    rw [pvSkipAccounts, dite_eq_left pos]
    exact PureM.bind (PureM.nextCursor _) ih
  | case2 cur rem h =>
    rw [pvSkipAccounts, dite_eq_right h]
    exact PureM.pure _

/-- The live-spot check costs one clock frame plus one division per trailing market, `mCtx[16]` of them. -/
theorem spotCheck_sp {v mCtx : Ptr} {pfl perc : AccountView} {w : Bool} {s t : SvmState}
    (run : pvCheckDepositSpotAligned v pfl perc mCtx w s = .ok () t)
    (room : 40 + 8 * (s.readU64 (mCtx + 16)).toNat ≤ s.stackSp.toNat) :
    s.stackSp.toNat ≤ t.stackSp.toNat + (40 + 8 * (s.readU64 (mCtx + 16)).toNat) := by
  unfold pvCheckDepositSpotAligned OracleAdapter.getClockSlotAndTs at run
  replace run := SvmPeel.bind_loadU64_ok run
  rcases (do_ite_ok_iff ..).mp run with ⟨-, run⟩ | ⟨-, run⟩
  · dsimp only at run
    replace run := SvmPeel.bind_loadU64_ok run
    replace run := SvmPeel.bind_loadU64_ok run
    have key {m : SolanaM Unit} (u : Uses (40 + 8 * (s.readU64 (mCtx + 16)).toNat) m) (r : m s = .ok () t) :=
      (u s () t r room).1
    refine key ?_ run
    apply Uses.mono
    repeat' with_reducible first
      | exact Uses.pure (skipPure _ _) | exact Uses.clock fun _ _ => PureOp.pureM
      | exact pairsUses _ _ _ _ _ _ _ _ _ | uses_step
    omega
  · cases ((pure_ok_iff ..).mp run).2
    omega

private theorem mktCount_le {v : Ptr} {pfl : AccountView} {n k : UInt64} {s t : SvmState} (hn : 11 ≤ n)
    (run : pvDepositMktCount v pfl (n - 1) s = .ok k t) : k.toNat ≤ n.toNat := by
  have hn' : 11 ≤ n.toNat := UInt64.le_iff_toNat_le.mp hn
  have one := subNat n 1 1 rfl (by omega)
  unfold pvDepositMktCount at run
  svm_peel_ext_all run
  rcases (do_ite_ok_iff ..).mp run with ⟨-, run⟩ | ⟨-, run⟩
  · cases ((pure_ok_iff ..).mp run).1
    have := subNat (n - 1) 10 10 rfl (by omega)
    omega
  · obtain ⟨hr, run⟩ := SvmPeel.bind_require_ok run
    cases ((pure_ok_iff ..).mp run).1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have h13 : 13 ≤ (n - 1).toNat := UInt64.le_iff_toNat_le.mp hr.1
    have := subNat (n - 1) 11 11 rfl (by omega)
    have sh := UInt64.toNat_shiftRight (n - 1 - 11) 1
    have := Nat.shiftRight_le (n - 1 - 11).toNat ((1 : UInt64).toNat % 64)
    omega

/-- **Stack room at the payout division of vault `Withdraw`.** From the entry state `s`, the handler's own steps up
    to `priceIn` lower `stackSp` by at most `296 + 8 * n` bytes, which leaves the `8` the division needs: the clock
    frame (`40`), the market-context frame (`24`), `loadFreshPvNav` (`192`) and the live-spot check
    (`40 + 8 * nMk`, `nMk ≤ n`). `n` is the account count the handler read at `input`. -/
theorem withdraw_room {input v mCtx a b prog : Ptr} {vault pfl perc : AccountView} {ix : LeanSVM.ByteSlice}
    {n slot off val nMk : UInt64} {r : UInt64 × UInt64} {s c p navIn spotIn priceIn : SvmState}
    (hSp : 304 + 8 * (s.readU64 input).toNat ≤ s.stackSp.toNat)
    (hp : parseIxOnly input s = .ok (n, vault, ix, prog) s) (hn : 11 ≤ n)
    (hClock : PercolatorVault.getClockSlot s = .ok slot c) (hPend : storeU64 v off val c = .ok () p)
    (hMk : pvDepositMktCount v pfl (n - 1) p = .ok nMk p)
    (hCtx : (do let m ← stackAlloc 24
                storeU64 m 0 a
                storeU64 m 8 b
                storeU64 m 16 nMk
                pure m) p = .ok mCtx navIn)
    (hNav : loadFreshPvNav v pfl perc mCtx slot 0 navIn = .ok r spotIn)
    (hSpot : pvCheckDepositSpotAligned v pfl perc mCtx true spotIn = .ok () priceIn) :
    8 ≤ priceIn.stackSp.toNat := by
  have hN : n = s.readU64 input := by
    unfold parseIxOnly numAccounts at hp
    replace hp := SvmPeel.bind_rawLoadU64_ok hp
    svm_peel_ext_all hp
    exact (Prod.mk.inj ((pure_ok_iff ..).mp hp).1).1
  subst hN
  have le := mktCount_le hn hMk
  have clock : Uses 40 PercolatorVault.getClockSlot := Uses.clock fun _ _ => PureOp.pureM
  obtain ⟨c1, -, -⟩ := clock s slot c hClock (by omega)
  cases (storeU64_ok_iff ..).mp hPend
  have c2 : (c.writeU64 (v + off) val).stackSp.toNat = c.stackSp.toNat := rfl
  generalize c.writeU64 (v + off) val = p at *
  simp only [bind_ok_iff, stackAlloc_ok_iff, storeU64_ok_iff, pure_ok_iff] at hCtx
  obtain ⟨m, _, ⟨em, rfl⟩, _, _, rfl, _, _, rfl, _, navIn, e3, rfl, rfl⟩ := hCtx
  have rd : navIn.readU64 (mCtx + 16) = nMk := e3 ▸ SvmState.readU64_writeU64_same _ _ _
  have sp3 : navIn.stackSp.toNat = mCtx.toNat := e3 ▸ rfl
  clear e3
  have lt := p.stackSp.toNat_lt
  have sub : mCtx.toNat = p.stackSp.toNat - 24 := em ▸ subNat _ _ 24 rfl (by omega)
  have at16 : (mCtx + 16).toNat = mCtx.toNat + 16 :=
    (UInt64.toNat_add mCtx 16).trans (Nat.mod_eq_of_lt (show mCtx.toNat + 16 < 2 ^ 64 by omega))
  obtain ⟨n1, -, mem⟩ := navUses v pfl perc mCtx slot 0 navIn r spotIn hNav (by omega)
  have rd' : spotIn.readU64 (mCtx + 16) = nMk :=
    rd ▸ readU64_eq_of_mem_agree (by omega) fun x hx => mem x (Nat.le_trans (by omega) hx.1)
  subst rd'
  have spot := spotCheck_sp hSpot (by omega)
  omega

end Percolator.Verify.PromiseVaultWithdrawStack

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseVaultWithdrawStack."
