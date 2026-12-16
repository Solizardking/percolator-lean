import Percolator.Verify.AbstractVaultWithdrawSpotSafetyC
namespace Percolator.Verify.AbstractVaultWithdrawSpotSafety
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.WireAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultAmmRewards
open Percolator.Verify.AbstractExactVaultSpecFrame (nav_frame)
open Percolator.Verify.AbstractCpiWitnessKit (checkedResult checkedResult_ok stepPost)
open Percolator.Verify.AbstractVaultWithdrawWitness
open Percolator.Verify.TypedVaultSpotAlignedSufficiency
theorem divergent_walk_error {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc rem : UInt64}
    {s u : SvmState} (bad : DivergentWalk vData ammData perc slot ts mc fc rem s u) :
    pvDepositPairsLoop vData ammData perc mc fc rem slot ts true s = .err VErr.spotDiverged u := by
  induction bad with
  | here hp ready hd => exact diverged_pair_rejects_market_walk hp ready hd
  | next hp pair hm hf _ ih =>
    rw [pvDepositPairsLoop]
    simp only [hp, ↓reduceDIte]
    rwa [mbind_ok pair, mbind_ok hm, mbind_ok hf]
/-- Full-handler rejection, at every delay and at every trailing market index.
    The executable prefixes record the account parsing, NAV, matcher authentication and clock checks.
    The divergence certificate records valid feed authentication/confidence up to the failing comparison. -/
theorem handleWithdrawVault_diverged_active_leg_rejects
    {input vData ctx ammData mc fc rem slot ts : UInt64} {pfl perc : AccountView}
    {tail : SolanaM Unit} {s navOut pairStart failed : SvmState}
    (front : withdrawSpotFront input s = .ok (vData, pfl, perc, ctx, tail) navOut)
    (guardFront : spotCheckFront vData pfl perc ctx navOut =
      .ok (pvDepositPairsLoop vData ammData perc mc fc rem slot ts true) pairStart)
    (bad : DivergentWalk vData ammData perc slot ts mc fc rem pairStart failed) :
    handleWithdrawVault input s = .err VErr.spotDiverged failed :=
  withdraw_guard_error front (check_guard_error guardFront (divergent_walk_error bad))
/-- Opcode 3 propagates this complete-handler rejection unchanged. -/
theorem dispatch_diverged_active_leg_rejects {input : Ptr} {s failed : SvmState}
    {n : UInt64} {vault : AccountView} {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hp : Input.parseIxOnly input s = .ok (n, vault, ix, progId) s)
    (ho : s.readU8 (ix.ptr + 0) = 3)
    (hi : ix.len ≥ 1)
    (bad : handleWithdrawVault input s = .err VErr.spotDiverged failed) :
    PercolatorVault.dispatch input s = .err VErr.spotDiverged failed := by
  rwa [dispatch_op3_eq hp ho hi]
/-- Every trailing index is covered by the walk, with the exact visited account cursors and states. -/
def PairAt (vData ammData : Ptr) (perc : AccountView) (slot ts : UInt64) :
    Nat → Ptr → Ptr → SvmState → Ptr → Ptr → SvmState → Prop
  | 0, mc, fc, s, m, f, u => m = mc ∧ f = fc ∧ u = s
  | j + 1, mc, fc, s, m, f, u => ∃ mn fn s1 s2 s3,
    pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    PairAt vData ammData perc slot ts j mn fn s3 m f u
theorem every_trailing_market_spot_aligned
    {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc : UInt64} {s : SvmState} {k : Nat}
    (hs : PairsSpotSpec vData ammData perc slot ts k mc fc s) :
    ∀ j, j < k → ∃ m f u post, PairAt vData ammData perc slot ts j mc fc s m f u ∧
      pvDepositPairAligned vData ammData perc m f slot ts true u = .ok () post ∧
      PairSpotSpec ammData m f slot ts u := by
  induction k generalizing mc fc s with
  | zero => omega
  | succ k ih =>
    intro j hj
    obtain ⟨mn, fn, s1, s2, s3, hp, pair, hm, hf, rest⟩ := hs
    cases j with
    | zero => exact ⟨mc, fc, s, s1, ⟨rfl, rfl, rfl⟩, pair, hp⟩
    | succ j =>
      obtain ⟨m, f, u, post, path, pairRun, good⟩ := ih rest j (by omega)
      exact ⟨m, f, u, post, ⟨mn, fn, s1, s2, s3, pair, hm, hf, path⟩, pairRun, good⟩
/-- The authenticated feed equality from the compiled check makes every adverse spot adjustment zero.
    Quantity and side are arbitrary, including partially ADL-adjusted exposure. -/
theorem active_pair_spot_equity_eq_nav {ammData : Ptr} {mkt feed : AccountView}
    {slot ts : UInt64} {s : SvmState}
    (hs : ActiveSpotSpec ammData mkt feed slot ts s) (credited quantity : Nat) (long : Bool) :
    ∃ (mSlot maxC price conf : UInt64) (s1 s2 s3 : SvmState),
      OracleAdapter.parseOracleFeed feed (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedAccount)
        (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedOwner)
        (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedId)
        (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.feedType))
        (s1.readU8 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.flags) &&& 1 != 0) false
        (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxFeedAge)) slot ts s1 =
          .ok (price, conf) s2 ∧
      Math.mulDiv64 price (s1.readU64 (pvAmmSlotPtr ammData mSlot + OracleAmmMatcher.AmmSlotOff.maxConfBps))
        BPS_DEN s2 = .ok maxC s3 ∧ conf ≤ maxC ∧
      s3.readU64 (mkt.dataPtr + MktOff.markPrice) = price ∧
      spotEquity credited [⟨STATUS_ACTIVE, (s3.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat,
        price.toNat, quantity, long⟩] = credited := by
  obtain ⟨mSlot, maxC, price, conf, s1, s2, s3, _, _, _, parse, mul, hc, he⟩ := hs
  exact ⟨mSlot, maxC, price, conf, s1, s2, s3, parse, mul, hc, he, spot_equity_eq_mark_nav _ _
    (List.forall_mem_singleton.mpr (Or.inr (Or.inr ⟨rfl, congrArg UInt64.toNat he⟩)))⟩
/-- Flat-vault account geometry yields the complete framed safety contract without any feed premise. -/
theorem flat_withdraw_safety
    {a : Percolator.Verify.AbstractVaultWithdrawExists.Accs} {mkts : List AccountView}
    {n : UInt64} {s : SvmState}
    (count : ∀ w, MemStackOr s w (fun x => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 x) →
      pvDepositMktCount a.vault.dataPtr a.vaultPfl (n - 1) w = .ok (UInt64.ofNat mkts.length) w)
    (flat : ∀ w, MemStackOr s w (fun x => inSpan (a.vault.dataPtr + PvOff.totalPendingShares) 8 x) →
      w.readU64 (a.vaultPfl.dataPtr + PflOff.totalIm) = 0)
    (shape : (n > 11) = (UInt64.ofNat mkts.length > 0))
    (bounds : n >= 11 + UInt64.ofNat mkts.length)
    (legacy : n - 11 = UInt64.ofNat mkts.length) :
    Percolator.Verify.AbstractVaultWithdrawFull.WithdrawSafety a mkts n s :=
  ⟨count, shape, bounds, fun w hw => by simp only [flat w hw, beq_self_eq_true, ↓reduceIte, legacy],
    fun w _ hw _ _ _ _ _ _ =>
      ⟨w, flat_spot_check (flat w hw), Percolator.Verify.AbstractVaultWithdrawFull.LocalStackRun.refl w 256⟩⟩
/-- Terminal-market liveness includes a null feed and an aliased market-as-feed account. -/
theorem terminal_null_and_aliased_feed_witness :
    (SolanaM.runEntry (pvDepositPairAligned 17179869280 17179995208
      17179973984 17179984320 0 1 0 true)
      (withdrawalFixture STATUS_WINDDOWN 900000 true)).1 = 0 ∧
    (SolanaM.runEntry (pvDepositPairAligned 17179869280 17179995208
      17179973984 17179984320 17179984320 1 0 true)
      (withdrawalFixture STATUS_RESOLVED 900000 true)).1 = 0 := by
  decide +kernel
/-- With account memory above scratch, the equality holds in the input account snapshot itself. -/
def ActiveSpotInputSpec (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64) (s : SvmState) : Prop :=
  ActiveSpotCore ammData mkt feed curSlot curTs s fun feedP _ => s.readU64 (mkt.dataPtr + MktOff.markPrice) = feedP
theorem active_pair_input_mark_equals_live_feed
    {ammData : Ptr} {mkt feed : AccountView} {slot ts : UInt64} {s : SvmState}
    (room : 8 ≤ s.stackSp.toNat)
    (above : s.stackSp.toNat ≤ (mkt.dataPtr + MktOff.markPrice).toNat)
    (finish : (mkt.dataPtr + MktOff.markPrice).toNat + 8 ≤ 2 ^ 64)
    (hs : ActiveSpotSpec ammData mkt feed slot ts s) :
    ActiveSpotInputSpec ammData mkt feed slot ts s := by
  obtain ⟨mSlot, maxC, price, conf, s1, s2, s3, find, allowed, kind, parse, mul, hc, he⟩ := hs
  obtain rfl : s1 = s := Percolator.Verify.TypedOracleAmmSpecs.pure_findAmmMarketSlotLoop _ _ _ _ _ _ _ find
  obtain rfl : s2 = s1 := SvmPeel.PureOp.pureM (m := _) _ _ _ parse
  exact ⟨mSlot, maxC, price, conf, _, _, s3, find, allowed, kind, parse, mul, hc,
    ((SymFrame.of_mulDiv64 room mul).readU64_preserved above finish (fun _ _ h => h)).symm.trans he⟩
/-- Valuation records the parsed feed and actual comparison-state mark, without assuming their equality. -/
def ActiveLegValuation (ammData : Ptr) (mkt feed : AccountView) (curSlot curTs : UInt64)
    (s : SvmState) (l : SpotLeg) : Prop :=
  ActiveSpotCore ammData mkt feed curSlot curTs s fun feedP s3 =>
    l.mark = (s3.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat ∧ l.feed = feedP.toNat
def PairValuation (ammData : Ptr) (mkt feed : AccountView) (slot ts : UInt64)
    (s : SvmState) (l : SpotLeg) : Prop :=
  l.status = s.readU8 (mkt.dataPtr + MktOff.status) ∧
  ((l.status = STATUS_WINDDOWN ∨ l.status = STATUS_RESOLVED) ∧
    l.mark = (s.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat ∧ l.feed = 0 ∨
   l.status = STATUS_ACTIVE ∧ ActiveLegValuation ammData mkt feed slot ts s l)
theorem pair_has_live_valuation {ammData : Ptr} {mkt feed : AccountView} {slot ts : UInt64} {s : SvmState}
    (hs : PairSpotSpec ammData mkt feed slot ts s) (quantity : Nat) (long : Bool) :
    ∃ l : SpotLeg, PairValuation ammData mkt feed slot ts s l ∧
      l.quantity = quantity ∧ l.long = long ∧ l.aligned := by
  rcases hs with hw | hr | ⟨ha, active⟩
  · refine ⟨⟨STATUS_WINDDOWN, (s.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat, 0, quantity, long⟩,
      ⟨hw.symm, Or.inl ⟨Or.inl rfl, rfl, rfl⟩⟩, rfl, rfl, Or.inl rfl⟩
  · refine ⟨⟨STATUS_RESOLVED, (s.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat, 0, quantity, long⟩,
      ⟨hr.symm, Or.inl ⟨Or.inr rfl, rfl, rfl⟩⟩, rfl, rfl, Or.inr (Or.inl rfl)⟩
  · obtain ⟨mSlot, maxC, price, conf, s1, s2, s3, find, allowed, kind, parse, mul, hc, he⟩ := active
    exact ⟨⟨STATUS_ACTIVE, (s3.readU64 (mkt.dataPtr + MktOff.markPrice)).toNat, price.toNat, quantity, long⟩,
      ⟨ha.symm, Or.inr ⟨rfl, mSlot, maxC, price, conf, s1, s2, s3, find, allowed, kind, parse, mul, hc, rfl, rfl⟩⟩,
      rfl, rfl, Or.inr (Or.inr ⟨rfl, congrArg UInt64.toNat he⟩)⟩
/-- A valuation of every market in the exact cursor/state trace checked by the compiled guard. -/
def SpotValuationTrace (vData ammData : Ptr) (perc : AccountView) (slot ts : UInt64) :
    Nat → Ptr → Ptr → SvmState → List SpotLeg → Prop
  | 0, _, _, _, legs => legs = []
  | k + 1, mc, fc, s, legs => ∃ l rest mn fn s1 s2 s3,
    legs = l :: rest ∧ PairValuation ammData mc fc slot ts s l ∧
    pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    SpotValuationTrace vData ammData perc slot ts k mn fn s3 rest
theorem checked_pairs_have_live_valuation
    {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc : UInt64} {s : SvmState} {k : Nat}
    (hs : PairsSpotSpec vData ammData perc slot ts k mc fc s)
    (quantity : AccountView → Nat) (long : AccountView → Bool) :
    ∃ legs, SpotValuationTrace vData ammData perc slot ts k mc fc s legs ∧
      legs.length = k ∧ ∀ l ∈ legs, l.aligned := by
  induction k generalizing mc fc s with
  | zero => exact ⟨[], rfl, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨mn, fn, s1, s2, s3, spec, pair, hm, hf, rest⟩ := hs
    obtain ⟨l, valued, _, _, aligned⟩ := pair_has_live_valuation spec (quantity mc) (long mc)
    obtain ⟨legs, trace, length, allAligned⟩ := ih rest
    exact ⟨l :: legs, ⟨l, legs, mn, fn, s1, s2, s3, rfl, valued, pair, hm, hf, trace⟩,
      by simp only [List.length_cons, length], List.forall_mem_cons.mpr ⟨aligned, allAligned⟩⟩
/-- Spot equity is computed from the authenticated feeds in the actual successful guard trace.
    This constructs alignment from the guard, rather than requiring it as an economic premise. -/
theorem checked_live_spot_equity_equals_nav
    {vData ctx : Ptr} {pfl perc : AccountView} {s t : SvmState}
    (guard : pvCheckDepositSpotAligned vData pfl perc ctx true s = .ok () t)
    (openInventory : s.readU64 (pfl.dataPtr + PflOff.totalIm) ≠ 0)
    (credited : Nat) (quantity : AccountView → Nat) (long : AccountView → Bool) :
    ∃ amm feed slot ts sA sB legs,
      pvSkipAccounts (s.readU64 ctx) (s.readU64 (ctx + 16)) s = .ok amm sA ∧
      readPubkey sA (keyPtr amm) = readPubkey sA (pfl.dataPtr + PflOff.matcherCtx) ∧
      OracleAdapter.getClockSlotAndTs sA = .ok (slot, ts) sB ∧
      nextCursor amm sA = .ok feed sA ∧
      SpotValuationTrace vData (dataPtr amm) perc slot ts (s.readU64 (ctx + 16)).toNat
        (s.readU64 ctx) feed sB legs ∧
      legs.length = (s.readU64 (ctx + 16)).toNat ∧
      (∀ l ∈ legs, l.aligned) ∧ spotEquity credited legs = credited := by
  obtain ⟨amm, feed, slot, ts, sA, sB, skip, key, _, _, _, cursor, clock, _, _, pairs⟩ :=
    check_spot_spec guard openInventory
  obtain ⟨legs, trace, length, ha⟩ := checked_pairs_have_live_valuation pairs quantity long
  exact ⟨amm, feed, slot, ts, sA, sB, legs, skip, key, clock, cursor, trace, length, ha,
    spot_equity_eq_mark_nav credited legs ha⟩
/-- Effective exposure in the input portfolio, selected by the leg's market key and side. -/
def portfolioSideQuantity (s : SvmState) (pfl mkt : AccountView) (side : UInt8) : Nat :=
  ((List.range 8).map fun j =>
    let lp := pfl.dataPtr + PflOff.headerSize + UInt64.ofNat j * PflOff.legStride
    if s.readU8 (lp + LegOff.active) != 0 ∧ s.readU8 (lp + LegOff.side) = side ∧
        readPubkey s (lp + LegOff.market) = readPubkey s mkt.keyPtr then
      (Percolator.Verify.AbstractVaultWithdrawFull.expectedEffRaw (s.readU64 (lp + LegOff.rawBasis))
        (s.readU64 (mkt.dataPtr + (if side = SIDE_LONG then MktOff.oiLong else MktOff.oiShort)))
        (s.readU64 (mkt.dataPtr +
          (if side = SIDE_LONG then MktOff.rawBasisLong else MktOff.rawBasisShort)))).toNat
    else 0).sum
/-- Each checked market carries both sides of the actual input portfolio's effective exposure. -/
def PortfolioSpotTrace (initial : SvmState) (pfl : AccountView) (vData ammData : Ptr)
    (perc : AccountView) (slot ts : UInt64) : Nat → Ptr → Ptr → SvmState → List SpotLeg → Prop
  | 0, _, _, _, legs => legs = []
  | k + 1, mc, fc, s, legs => ∃ l r rest mn fn s1 s2 s3,
    legs = l :: r :: rest ∧
    PairValuation ammData mc fc slot ts s l ∧ PairValuation ammData mc fc slot ts s r ∧
    l.quantity = portfolioSideQuantity initial pfl mc SIDE_LONG ∧ l.long = true ∧
    r.quantity = portfolioSideQuantity initial pfl mc SIDE_SHORT ∧ r.long = false ∧
    pvDepositPairAligned vData ammData perc mc fc slot ts true s = .ok () s1 ∧
    nextCursor mc s1 = .ok mn s2 ∧ nextCursor fc s2 = .ok fn s3 ∧
    PortfolioSpotTrace initial pfl vData ammData perc slot ts k mn fn s3 rest
theorem checked_portfolio_valuation
    {vData ammData : Ptr} {perc : AccountView} {slot ts mc fc : UInt64} {s : SvmState} {k : Nat}
    (initial : SvmState) (pfl : AccountView)
    (hs : PairsSpotSpec vData ammData perc slot ts k mc fc s) :
    ∃ legs, PortfolioSpotTrace initial pfl vData ammData perc slot ts k mc fc s legs ∧
      ∀ l ∈ legs, l.aligned := by
  induction k generalizing mc fc s with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨mn, fn, s1, s2, s3, spec, pair, hm, hf, rest⟩ := hs
    obtain ⟨l, vl, ql, sl, al⟩ :=
      pair_has_live_valuation spec (portfolioSideQuantity initial pfl mc SIDE_LONG) true
    obtain ⟨r, vr, qr, sr, ar⟩ :=
      pair_has_live_valuation spec (portfolioSideQuantity initial pfl mc SIDE_SHORT) false
    obtain ⟨legs, trace, ha⟩ := ih rest
    exact ⟨l :: r :: legs,
      ⟨l, r, legs, mn, fn, s1, s2, s3, rfl, vl, vr, ql, sl, qr, sr, pair, hm, hf, trace⟩,
      List.forall_mem_cons.mpr ⟨al, List.forall_mem_cons.mpr ⟨ar, ha⟩⟩⟩
end Percolator.Verify.AbstractVaultWithdrawSpotSafety
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawSpotSafety."
