import Percolator.Verify.AbstractVaultInvExitStates
import Percolator.Verify.TypedVaultSpotAlignedSufficiency
import Percolator.Verify.AbstractVaultOpenDispatch

/-!
# Post-Fill Spot Safety of the Inventory-Bearing Exit Witness (Issue #195)

`post_withdrawSafety`: the compiled withdrawal spot guard accepts the post-fill state `wdS 2`. The
market is active, its mark `1000000` equals the Pyth feed price read through matcher slot `0`, and
the feed is fresh at slot `10`. The proof follows `AbstractVaultOpenDelayedSafety` on the same
14-account pointer layout (market `11`, AMM context `12`, feed `13`).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitOpenSpot

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator.Verify.AbstractVaultAmmRewards (pvAmmSlotPtr)
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault Percolator.TypedAccounts
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.TypedVaultSpotAlignedSufficiency
open Percolator.Verify.AbstractVaultOpenDispatch Percolator.Verify.AbstractVaultInvExitData

private abbrev witnessState : SvmState := wdS 2
private abbrev witnessAccs : Accs := wdA
private abbrev witnessAcc (k : Nat) : AccountView :=
  match k with
  | 0 => 17179869192
  | 5 => 17179921632
  | 10 => 17179974544
  | 11 => 17179984880
  | 12 => 17179995680
  | 13 => 17180007872
  | _ => 17180018344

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

private abbrev slot0 : Ptr := pvAmmSlotPtr (witnessAcc 12).dataPtr 0
private abbrev feedData : Ptr := AccountView.dataPtr (witnessAcc 13)

/-- Matcher-slot and Pyth feed values of the post-fill state (one kernel evaluation). -/
private theorem feed_vals :
    witnessState.readU8 (slot0 + OracleAmmMatcher.AmmSlotOff.feedType) = 1 ∧
    witnessState.readU8 (slot0 + OracleAmmMatcher.AmmSlotOff.flags) = 0 ∧
    witnessState.readU64 (slot0 + OracleAmmMatcher.AmmSlotOff.maxFeedAge) = 60 ∧
    readPubkey witnessState (AccountView.keyPtr (witnessAcc 13)) =
      readPubkey witnessState (slot0 + OracleAmmMatcher.AmmSlotOff.feedAccount) ∧
    readPubkey witnessState (AccountView.ownerPtr (witnessAcc 13)) =
      readPubkey witnessState (slot0 + OracleAmmMatcher.AmmSlotOff.feedOwner) ∧
    witnessState.readU64 ((witnessAcc 13) + ABI.accDataLenOffset) = 136 ∧
    witnessState.readU64 (feedData + 0) = OracleAdapter.DISC_PYTH_V2 ∧
    witnessState.readU8 (feedData + OracleAdapter.PythOff.verLevel) = 1 ∧
    witnessState.readU64 (feedData + OracleAdapter.PythOff.price) = 1 ∧
    witnessState.readU64 (feedData + OracleAdapter.PythOff.conf) = 0 ∧
    witnessState.readU32 (feedData + OracleAdapter.PythOff.expo) = 0 ∧
    witnessState.readU64 (feedData + OracleAdapter.PythOff.publishTime) = 1000 ∧
    witnessState.readU64 (feedData + OracleAdapter.PythOff.postedSlot) = 10 := by decide +kernel

set_option hygiene false in
local macro "fr8" h:ident : term => `(pending_r8 $h _ (by decide +kernel) (by decide +kernel))
set_option hygiene false in
local macro "fr32" h:ident : term => `(pending_r32 $h _ (by decide +kernel) (by decide +kernel))
set_option hygiene false in
local macro "fr64" h:ident : term => `(pending_r64 $h _ (by decide +kernel) (by decide +kernel))
set_option hygiene false in
local macro "frk" h:ident : term => `(pending_rk $h _ (by decide +kernel) (by decide +kernel))

/-- The pinned Pyth feed parses to `(1000000, 0)` at `(slot, ts) = (10, 1000)` on any pending-frame state. -/
private theorem fixture_parsed {w : SvmState} (h : PendingFrame w) :
    OracleAdapter.parseOracleFeed (witnessAcc 13) (slot0 + OracleAmmMatcher.AmmSlotOff.feedAccount)
      (slot0 + OracleAmmMatcher.AmmSlotOff.feedOwner) (slot0 + OracleAmmMatcher.AmmSlotOff.feedId)
      (w.readU8 (slot0 + OracleAmmMatcher.AmmSlotOff.feedType))
      ((w.readU8 (slot0 + OracleAmmMatcher.AmmSlotOff.flags) &&& 1) != 0) false
      (w.readU64 (slot0 + OracleAmmMatcher.AmmSlotOff.maxFeedAge)) 10 1000 w = .ok (1000000, 0) w := by
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13⟩ := feed_vals
  have ft := (fr8 h).trans v1
  have flags := (fr8 h).trans v2
  have age := (fr64 h).trans v3
  have key := fixture_key_ok (((frk h).trans v4).trans (frk h).symm)
  have owner := fixture_key_ok (((frk h).trans v5).trans (frk h).symm)
  have len := (fr64 h).trans v6
  have disc := (fr64 h).trans v7
  have ver := (fr8 h).trans v8
  have price := (fr64 h).trans v9
  have conf := (fr64 h).trans v10
  have expo := (fr32 h).trans v11
  have time := (fr64 h).trans v12
  have slot := (fr64 h).trans v13
  rw [ft, flags, age]
  unfold OracleAdapter.parseOracleFeed
  simp only [UInt64.add_zero] at disc
  simp [key, owner, AccountView.dataLen, loadU64, loadU32, loadU8, rawLoadU64, rawLoadU32, rawLoadU8,
    Bind.bind, Pure.pure, SolanaM.bind, SolanaM.pure, SolanaM.require, len, disc, ver, price, conf, expo,
    time, slot, OracleAdapter.FEED_CUSTOM, OracleAdapter.FEED_PYTH_V2, OracleAdapter.PythOff.minSize,
    show OracleAdapter.pow10Loop 1 6 = 1000000 from by decide +kernel, MAX_PRICE]

/-- Market `1` is found at matcher slot `0`. -/
private theorem fixture_found {w : SvmState} (h : PendingFrame w) :
    OracleAmmMatcher.findAmmMarketSlotLoop (witnessAcc 12).dataPtr
      (w.readU64 (AccountView.dataPtr (witnessAcc 11) + MktOff.marketId)) 0
      (w.readU8 ((witnessAcc 12).dataPtr + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 w = .ok 0 w := by
  rw [pending_r64 h _ (by decide +kernel) (by decide +kernel),
    pending_r8 h _ (by decide +kernel) (by decide +kernel)]
  have mid : witnessState.readU64 (AccountView.dataPtr (witnessAcc 11) + MktOff.marketId) = 1 := by decide +kernel
  have cnt : (witnessState.readU8 ((witnessAcc 12).dataPtr + OracleAmmMatcher.AmmOff.allowedCount)).toUInt64 = 1 := by
    decide +kernel
  rw [mid, cnt, OracleAmmMatcher.findAmmMarketSlotLoop]
  simp only [show (0 : UInt64) < 1 from by decide +kernel, ↓reduceDIte]
  have allowed : w.readU64 ((witnessAcc 12).dataPtr + (OracleAmmMatcher.AmmOff.allowedMarkets + 0 * 8)) = 1 := by
    pending_val h
  simp only [loadU64, rawLoadU64, allowed, Bind.bind, SolanaM.bind, beq_self_eq_true,
    ↓reduceIte, Pure.pure, SolanaM.pure]

private theorem fixture_active {w : SvmState} (h : PendingFrame w) :
    ActiveAligned (witnessAcc 0).dataPtr (witnessAcc 12).dataPtr (witnessAcc 10) (witnessAcc 11) (witnessAcc 13)
      10 1000 true w 0 1000000 0 := by
  refine ⟨fixture_market h, ?_, ?_, ?_, ?_, fixture_found h, ?_, ?_, fixture_parsed h, ?_, ?_, ?_⟩
  · pending_val h
  · pending_val h
  · intro impossible
    cases impossible
  · pending_val h
  · pending_val h
  · pending_val h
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
    fun _ h => ⟨rfl, by decide +kernel, witnessAcc 14, fixture_next h 13 136, trivial⟩, ?_⟩
  intro w h plain j t localRun
  have frame : PendingFrame t := h.trans_same (localRun.frame.weaken (fun _ bad => bad.elim))
  obtain ⟨_, _, rfl⟩ := plain
  exact ⟨Or.inl ⟨0, 1000000, 0, fixture_active frame, by decide +kernel⟩, trivial⟩

/-- The post-fill state passes the withdrawal spot guard: the active market mark equals the live
    Pyth feed price through the matcher slot, so `WithdrawSafety` holds. -/
theorem post_withdrawSafety :
    WithdrawSafety witnessAccs [witnessAcc 11] 14 witnessState :=
  fixture_spot.withdrawSafety

end Percolator.Verify.AbstractVaultInvExitOpenSpot

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitOpenSpot."
