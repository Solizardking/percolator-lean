import Percolator.Verify.AbstractVaultOpenDelayedData
import LeanSVM.Verify.Hygiene

/-!
# Delayed Open-Leg Fixture Spot Safety (Issues #114, #115, #171)

Proves `open_delayed_fixture_withdrawSafety` for the concrete slot-100 open fixture.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultOpenDelayedSafety

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.AbstractVaultAmmRewards (pvAmmSlotPtr)
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault Percolator.TypedAccounts
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.TypedVaultSpotAlignedSufficiency
open Percolator.Verify.AbstractVaultOpenDispatch Percolator.Verify.AbstractVaultOpenDelayedData

private abbrev pendingWord : Ptr := (witnessAcc 0).dataPtr + PvOff.totalPendingShares
private abbrev PendingFrame (t : SvmState) := MemStackOr witnessState t (fun x => inSpan pendingWord 8 x)

private instance (p : Ptr) (n : Nat) : Decidable (inAccMem p n) := by
  unfold inAccMem
  infer_instance
private instance (p n q m : UInt64) : Decidable (spansDisjoint p n q m) := by
  unfold spansDisjoint
  infer_instance

private theorem pending_clear {p n : UInt64} (h : spansDisjoint pendingWord 8 p n) :
    Avoids p n (fun x => inSpan pendingWord 8 x) := fun _ hx hw => not_inSpan_of_spansDisjoint h hx hw
private theorem pending_r8 {t : SvmState} (h : PendingFrame t) (p : Ptr) (mem : inAccMem p 1)
    (clear : spansDisjoint pendingWord 8 p 1) : t.readU8 p = witnessState.readU8 p :=
  readU8_outside_writes h mem (pending_clear clear)
private theorem pending_r32 {t : SvmState} (h : PendingFrame t) (p : Ptr) (mem : inAccMem p 4)
    (clear : spansDisjoint pendingWord 8 p 4) : t.readU32 p = witnessState.readU32 p :=
  readU32_outside_writes h mem (pending_clear clear)
private theorem pending_r64 {t : SvmState} (h : PendingFrame t) (p : Ptr) (mem : inAccMem p 8)
    (clear : spansDisjoint pendingWord 8 p 8) : t.readU64 p = witnessState.readU64 p :=
  readU64_outside_writes h mem (pending_clear clear)
private theorem pending_rk {t : SvmState} (h : PendingFrame t) (p : Ptr) (mem : inAccMem p 32)
    (clear : spansDisjoint pendingWord 8 p 32) : readPubkey t p = readPubkey witnessState p :=
  readPubkey_outside_writes h mem (pending_clear clear)

private theorem fixture_key_ok {p q : Ptr} {s : SvmState} (h : readPubkey s p = readPubkey s q) :
    pubkeyEq p q s = .ok true s :=
  (pubkeyEq_ok_iff ..).mpr ⟨by simp [h], rfl⟩

set_option hygiene false in
local macro "pending_val " h:ident : tactic => `(tactic| (
  first
    | rw [pending_r8 $h _ (by decide +kernel) (by decide +kernel)]
    | rw [pending_r32 $h _ (by decide +kernel) (by decide +kernel)]
    | rw [pending_r64 $h _ (by decide +kernel) (by decide +kernel)]
    | rw [pending_rk $h _ (by decide +kernel) (by decide +kernel),
          pending_rk $h _ (by decide +kernel) (by decide +kernel)]
  decide +kernel))

private theorem fixture_market {w : SvmState} (h : PendingFrame w) :
    MarketValid (witnessAcc 0).dataPtr (witnessAcc 10) (witnessAcc 11) w := by
  constructor
  all_goals pending_val h

private theorem fixture_active {w : SvmState} (h : PendingFrame w) :
    ActiveAligned (witnessAcc 0).dataPtr (witnessAcc 12).dataPtr (witnessAcc 10) (witnessAcc 11) (witnessAcc 13)
      100 0 true w 0 1000000 0 := by
  refine ⟨fixture_market h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · pending_val h
  · pending_val h
  · intro impossible
    cases impossible
  · pending_val h
  · rw [pending_r64 h _ (by decide +kernel) (by decide +kernel),
      pending_r8 h _ (by decide +kernel) (by decide +kernel)]
    have mid : witnessState.readU64 (AccountView.dataPtr (witnessAcc 11) + MktOff.marketId) = 0 := by decide +kernel
    have cnt : (witnessState.readU8 ((witnessAcc 12).dataPtr + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 = 1 := by
      decide +kernel
    rw [mid, cnt, OracleAmmMatcher.findAmmMarketSlotLoop]
    simp only [show (0 : UInt64) < 1 from by decide +kernel, ↓reduceDIte]
    have allowed : w.readU64 ((witnessAcc 12).dataPtr + (OracleAmmMatcher.AmmOff.allowedMarkets + 0 * 8)) = 0 := by
      pending_val h
    simp only [loadU64, rawLoadU64, allowed, Bind.bind, SolanaM.bind, beq_self_eq_true,
      ↓reduceIte, Pure.pure, SolanaM.pure]
  · pending_val h
  · pending_val h
  · dsimp only
    have ft : w.readU8 (pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.feedType) = 1 := by
      pending_val h
    have flags : w.readU8 (pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.flags) = 0 := by
      pending_val h
    have age : w.readU64 (pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.maxFeedAge) = 0 := by
      pending_val h
    have key := fixture_key_ok (p := AccountView.keyPtr (witnessAcc 13))
      (q := pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.feedAccount) (by pending_val h)
    have owner := fixture_key_ok (p := AccountView.ownerPtr (witnessAcc 13))
      (q := pvAmmSlotPtr (witnessAcc 12).dataPtr 0 + OracleAmmMatcher.AmmSlotOff.feedOwner) (by pending_val h)
    have len : w.readU64 ((witnessAcc 13) + ABI.accDataLenOffset) = 133 := by pending_val h
    have disc : w.readU64 (AccountView.dataPtr (witnessAcc 13) + 0) = OracleAdapter.DISC_PYTH_V2 := by pending_val h
    have ver : w.readU8 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.verLevel) = 1 := by pending_val h
    have price : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.price) = 1 := by pending_val h
    have conf : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.conf) = 0 := by pending_val h
    have expo : w.readU32 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.expo) = 0 := by pending_val h
    have time : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.publishTime) = 0 := by
      pending_val h
    have slot : w.readU64 (AccountView.dataPtr (witnessAcc 13) + OracleAdapter.PythOff.postedSlot) = 100 := by
      pending_val h
    rw [ft, flags, age]
    unfold OracleAdapter.parseOracleFeed
    simp only [UInt64.add_zero] at disc
    simp [key, owner, AccountView.dataLen, loadU64, loadU32, loadU8, rawLoadU64, rawLoadU32, rawLoadU8,
      Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, len, disc, ver, price, conf, expo,
      time, slot, OracleAdapter.FEED_CUSTOM, OracleAdapter.FEED_PYTH_V2, OracleAdapter.PythOff.minSize,
      show OracleAdapter.pow10Loop 1 6 = 1000000 from by decide +kernel, MAX_PRICE]
  · pending_val h
  · pending_val h
  · pending_val h

private theorem fixture_next {w : SvmState} (h : PendingFrame w) (k : Nat) (sz : UInt64)
    (nd : witnessState.readU8 (witnessAcc k) = ABI.nonDupMarker := by decide +kernel)
    (len : witnessState.readU64 (witnessAcc k + ABI.accDataLenOffset) = sz := by decide +kernel)
    (mem8 : inAccMem (witnessAcc k) 1 := by decide +kernel)
    (clear8 : spansDisjoint pendingWord 8 (witnessAcc k) 1 := by decide +kernel)
    (mem64 : inAccMem (witnessAcc k + ABI.accDataLenOffset) 8 := by decide +kernel)
    (clear64 : spansDisjoint pendingWord 8 (witnessAcc k + ABI.accDataLenOffset) 8 := by decide +kernel) :
    AccountView.nextCursor (witnessAcc k) w =
      .ok (witnessAcc k + ((sz + ABI.accStrideRoundAdd) &&& ABI.align8Mask)) w := by
  have n := (pending_r8 h _ mem8 clear8).trans nd
  have l := (pending_r64 h _ mem64 clear64).trans len
  simp only [AccountView.nextCursor, rawLoadU8, rawLoadU64, Bind.bind, SolanaM.bind,
    n, l, beq_self_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure]

private theorem fixture_header {w : SvmState} (h : PendingFrame w) :
    OpenHeader (witnessAcc 0).dataPtr (witnessAcc 5) (witnessAcc 12) w := by
  constructor
  all_goals pending_val h

private theorem fixture_spot :
    SpotAlignedReads witnessAccs [witnessAcc 11] [witnessAcc 13] 14
      (witnessAcc 12) (witnessAcc 13) witnessState := by
  refine ⟨by decide, by decide, rfl, by decide, fun _ h => fixture_header h,
    fun _ h => by pending_val h, fun _ h => by pending_val h,
    fun _ h => ⟨rfl, by decide +kernel, witnessAcc 12, fixture_next h 11 MktOff.size, rfl⟩,
    fun _ h => fixture_next h 12 OracleAmmMatcher.AmmOff.size,
    fun _ h => ⟨rfl, by decide +kernel, witnessAcc 14, fixture_next h 13 OracleAdapter.PythOff.minSize, trivial⟩, ?_⟩
  intro w h plain j t localRun
  have frame : PendingFrame t := h.trans_same (localRun.frame.weaken (fun _ bad => bad.elim))
  obtain ⟨_, _, rfl⟩ := plain
  exact ⟨Or.inl ⟨0, 1000000, 0, fixture_active frame, by decide +kernel⟩, trivial⟩

/-- The concrete positive-slot open fixture passes the spot guard by its read-level sufficiency proof. -/
theorem open_delayed_fixture_withdrawSafety :
    WithdrawSafety witnessAccs [witnessAcc 11] 14 witnessState :=
  fixture_spot.withdrawSafety

end Percolator.Verify.AbstractVaultOpenDelayedSafety

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenDelayedSafety."
