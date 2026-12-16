import Percolator.Verify.AbstractVaultOpenCompose
import Percolator.Verify.TypedVaultSpotAlignedSufficiency
import LeanSVM.Verify.Hygiene
/-! # Spot-Aligned Open-Portfolio Dispatch & Legacy Clock Boundary (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenDispatch
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs Percolator Percolator.PercolatorVault
open Percolator.TypedAccounts Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.TypedVaultSpotAlignedSufficiency Percolator.Verify.AbstractVaultOpenTrailBase
open Percolator.Verify.AbstractVaultOpenPay Percolator.Verify.AbstractVaultOpenCompose

/-- Immutable account and feed reads needed by the spot guard, including terminal skips. -/
structure SpotAlignedReads (a : Accs) (mkts feeds : List AccountView) (n : UInt64)
    (amm feedStart : AccountView) (s : SvmState) : Prop where
  lower : 1 ≤ mkts.length
  upper : mkts.length ≤ MAX_LEGS.toNat
  feedCount : feeds.length = mkts.length
  accountCount : n = 12 + 2 * UInt64.ofNat mkts.length
  header : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    OpenHeader (AccountView.dataPtr a.vault) a.vaultPfl amm w
  portfolioKey : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    readPubkey w (AccountView.keyPtr a.vaultPfl) =
      readPubkey w (AccountView.dataPtr a.vault + PvOff.vaultPortfolio)
  portfolioLength : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    w.readU64 (a.vaultPfl + ABI.accDataLenOffset) = PflOff.size
  marketPath : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    AccountPath (trailStartOf mkts) amm mkts w
  matcherNext : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) →
    AccountView.nextCursor amm w = .ok feedStart w
  feedPath : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) → Cursors feedStart feeds w
  pairs : ∀ w, MemStackOr s w (fun x => inSpan
    (AccountView.dataPtr a.vault + PvOff.totalPendingShares) 8 x) → Plain s w →
    ∀ j t, LocalStackRun j w t →
      AllPairs (fun m f => PairAccepted (AccountView.dataPtr a.vault) (AccountView.dataPtr amm)
        a.percProg m f w.slot w.unixTimestamp true t) mkts feeds

/-- Derive the execution contract from market status, aligned-feed reads, and account geometry. -/
theorem SpotAlignedReads.withdrawSafety
    {a : Accs} {mkts feeds : List AccountView} {n : UInt64}
    {amm feedStart : AccountView} {s : SvmState}
    (reads : SpotAlignedReads a mkts feeds n amm feedStart s) : WithdrawSafety a mkts n s :=
  withdrawSafety_of_spot_aligned a mkts feeds n s reads.lower reads.upper reads.feedCount
    reads.accountCount reads.header reads.portfolioKey reads.portfolioLength reads.marketPath
    reads.matcherNext reads.feedPath reads.pairs

/-- Open delayed withdrawal through the production dispatcher using `SpotAlignedReads`. -/
theorem vault_withdraw_delayed_of_spot_aligned_core_op7
    {n : UInt64} (input : Ptr) (a : Accs) (mkts feeds : List AccountView)
    (amm feedStart : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (spot : SpotAlignedReads a mkts feeds n amm feedStart s)
    (delay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (pending : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (burn : s.readU64 (ix.ptr + 1) ≤
      s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (matured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (hdr : HdrN n input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : LayTrail a ix mkts) (nav : NavHyp a ix s.slot s)
    (fresh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (shares : B1HypFull a ix s) (balances : BalHyps a)
    (paymentReads : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (coreReads : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧
      WithdrawPostFull a ix s v
        (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) ∧
      (s.readU64 (ix.ptr + 1) =
          s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) →
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawRequestSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) = 0 ∧
        v.readU64 (AccountView.dataPtr a.receipt + PvRecOff.exitCapPayout) = 0) := by
  obtain ⟨v, run, post, _, cleared⟩ := vault_withdraw_delayed_of_core_op7 input a mkts ix progId s
    delay pending burn matured spot.withdrawSafety hdr room align lay nav fresh shares balances
    paymentReads coreReads opcode
  exact ⟨v, run, post, fun full => (cleared full).2⟩

/-- Open-LP withdrawal through the production dispatcher using `SpotAlignedReads`. -/
theorem vault_withdraw_open_lp_of_spot_aligned_core_op7
    {n : UInt64} (input : Ptr) (a : Accs) (mkts feeds : List AccountView)
    (amm feedStart : AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (spot : SpotAlignedReads a mkts feeds n amm feedStart s)
    (hdr : HdrN n input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (lay : LayTrail a ix mkts) (nav : NavHyp a ix s.slot s)
    (fresh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (shares : B1HypFull a ix s) (queue : QueueHyp a ix s.slot s) (balances : BalHyps a)
    (paymentReads : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (coreReads : 0 < (payoutOfFull a ix s).toNat →
      StableCoreOp7TrailReadFacts s a mkts (payoutOfFull a ix s))
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v
        (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) :=
  vault_withdraw_open_lp_of_core_op7 input a mkts ix progId s ⟨spot.lower, spot.upper⟩
    spot.withdrawSafety hdr room align lay nav fresh shares queue balances paymentReads coreReads opcode

/-- The legacy memory-only CPI marshaler does not inherit the caller's Clock sysvar. -/
theorem marshaled_slot_zero {program : Pubkey} {mem : UInt64 → UInt8}
    {inv : CpiInvocation} {cs : SvmState}
    (marshal : marshalCpiCalleeState program mem inv = some cs) : cs.slot = 0 := by
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith at marshal
  split at marshal
  · exact (congrArg SvmState.slot (Option.some.inj marshal)).symm
  · contradiction

/-- Consequently, the required open-opcode-7 read certificate requires every active open leg's
    serialized refresh slot to be zero. -/
theorem open_op7_refresh_slot_zero {program : Pubkey} {u cs : SvmState}
    {inv : CpiInvocation} {amount j : UInt64}
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs) (bound : j.toNat < 8)
    (active : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).active ≠ 0)
    (nonflat : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).side ≠ SIDE_FLAT) :
    (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).lastRefreshSlot = 0 := by
  rcases facts.fresh.fresh j bound with inactive | flat | ⟨_, _, _, _, _, _, _, _, _, refresh, _⟩
  · exact False.elim (active inactive)
  · exact False.elim (nonflat flat)
  · exact refresh.trans (marshaled_slot_zero marshal)

/-- A receipt produced by a non-overflowing request with positive delay cannot have unlock slot zero. -/
theorem requested_unlock_positive {r : ReqAccs} {ix : LeanSVM.ByteSlice} {s0 s1 : SvmState}
    (requestReads : ReqHyp r ix s0) (post : ReqPost r ix s0 s1)
    (delay : 0 < s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)) :
    0 < s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawUnlockSlot) := by
  rw [post.2.2.2.1]
  apply UInt64.lt_iff_toNat_lt.mpr
  rw [u64_add_toNat_noWrap requestReads.fitUnlock]
  have positive := UInt64.lt_iff_toNat_lt.mp delay
  change 0 < (s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots)).toNat at positive
  change 0 < s0.slot.toNat + _
  omega

/-- A genuinely matured positive-delay receipt has a positive unlock slot and cannot satisfy legacy raw zero. -/
theorem positive_unlock_incompatible_with_legacy_open_op7
    {program : Pubkey} {u cs : SvmState} {inv : CpiInvocation} {amount j slot unlock : UInt64}
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs) (bound : j.toNat < 8)
    (active : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).active ≠ 0)
    (nonflat : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).side ≠ SIDE_FLAT)
    (refresh : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).lastRefreshSlot = slot)
    (positive : 0 < unlock) (matured : unlock ≤ slot) : False := by
  have zero : slot = 0 := refresh.symm.trans (open_op7_refresh_slot_zero marshal facts bound active nonflat)
  rw [zero] at matured
  exact absurd (UInt64.lt_iff_toNat_lt.mp positive) (Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp matured))

/-- Apply the clock obstruction directly to a receipt satisfying the real request postcondition. -/
theorem requested_delayed_open_op7_incompatible
    {r : ReqAccs} {ix : LeanSVM.ByteSlice} {s0 s1 u cs : SvmState}
    {program : Pubkey} {inv : CpiInvocation} {amount j slot : UInt64}
    (requestReads : ReqHyp r ix s0) (post : ReqPost r ix s0 s1)
    (delay : 0 < s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots))
    (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs) (bound : j.toNat < 8)
    (active : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).active ≠ 0)
    (nonflat : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).side ≠ SIDE_FLAT)
    (refresh : (Leg.read cs (Core.Kernels.legPtrAt (calleeView u inv 1).dataPtr j)).lastRefreshSlot = slot)
    (matured : s1.readU64 (AccountView.dataPtr r.receipt + PvRecOff.withdrawUnlockSlot) ≤ slot) : False :=
  positive_unlock_incompatible_with_legacy_open_op7 marshal facts bound active nonflat refresh
    (requested_unlock_positive requestReads post delay) matured

end Percolator.Verify.AbstractVaultOpenDispatch

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenDispatch."
