import Percolator.Verify.AbstractVaultDepositPflCommit
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathAuto

/-! Fresh-NAV inputs are preserved across a capital credit. -/

namespace Percolator.Verify.AbstractVaultDeposit

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- The complete live-market freshness predicate transports across preserved leg and market bytes. -/
theorem leg_market_fresh_preserved {s t : SvmState} {m : AccountView} {lp percKey curSlot : Ptr} {mode : UInt8}
    (header : RegionAgreement s t m 88) (market : RegionAgreement s t m.dataPtr MktOff.size)
    (leg : RegionAgreement s t lp LegOff.size) (program : RegionAgreement s t percKey 32)
    (f : LegMarketFresh m lp percKey curSlot mode s) : LegMarketFresh m lp percKey curSlot mode t := by
  have rSide {o1 o2 : Ptr} (h1 : o1.toNat + 8 ≤ MktOff.size.toNat) (h2 : o2.toNat + 8 ≤ MktOff.size.toNat) :
      t.readU64 (AccountView.dataPtr m + (if t.readU8 (lp + LegOff.side) == SIDE_LONG then o1 else o2)) =
      s.readU64 (AccountView.dataPtr m + (if s.readU8 (lp + LegOff.side) == SIDE_LONG then o1 else o2)) := by
    rw [leg.readU8 (off := LegOff.side) (by decide)]
    split
    · exact market.readU64 h1
    · exact market.readU64 h2
  have eSt := market.readU8 (off := MktOff.status) (by decide)
  refine ⟨(UInt64.add_zero m ▸ header.readU8 (off := 0) (by decide) : t.readU8 m = s.readU8 m) ▸ f.nd,
    (header.readKey (off := ABI.accKeyOffset) (by decide)).trans
      (f.key.trans (leg.readKey (off := LegOff.market) (by decide)).symm),
    (header.readKey (off := ABI.accOwnerOffset) (by decide)).trans
      (f.own.trans (readPubkey_eq_of_memEqRange (Nat.le_of_lt program.valid.2) program.bytes).symm),
    (header.readU64 (off := ABI.accDataLenOffset) (by decide)).trans f.dlen,
    (market.readU32 (off := MktOff.magic) (by decide)).trans f.magic,
    (leg.readU64 (off := LegOff.entryK) (by decide)).trans
      (f.entryK.trans (rSide (o1 := MktOff.kLong) (o2 := MktOff.kShort) (by decide) (by decide)).symm),
    ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [eSt, market.readU64 (off := MktOff.lastOracleSlot) (by decide),
    leg.readU8 (off := LegOff.postOracle) (by decide), leg.readU64 (off := LegOff.rawBasis) (by decide),
    rSide (o1 := MktOff.oiLong) (o2 := MktOff.oiShort) (by decide) (by decide),
    rSide (o1 := MktOff.rawBasisLong) (o2 := MktOff.rawBasisShort) (by decide) (by decide),
    market.readU64 (off := MktOff.markPrice) (by decide), market.readU64 (off := MktOff.mmBps) (by decide),
    leg.readU64 (off := LegOff.cachedMm) (by decide), market.readU64 (off := MktOff.minMm) (by decide)]
  all_goals first | exact f.fStrict | exact f.fLax | exact f.fit1 | exact f.fit2 | exact f.cachedMm

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- Live freshness transports using precisely the non-capital portfolio and trailing-market bytes. -/
theorem portfolio_fresh_preserved {s t : SvmState} {base percKey slot : Ptr} {mkts : List AccountView}
    (valid : SpanValid base PflOff.size)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n))
    (program : RegionAgreement s t percKey 32) (headers : ∀ m ∈ mkts, RegionAgreement s t m 88)
    (markets : ∀ m ∈ mkts, RegionAgreement s t m.dataPtr MktOff.size)
    (fresh : PflLegsFresh base percKey slot 1 mkts s) : PflLegsFresh base percKey slot 1 mkts t := by
  intro j hj active side
  have leg := portfolio_leg_region valid hj kept
  have ek := leg.readKey (off := LegOff.market) (by decide)
  have key (m : AccountView) (hm : m ∈ mkts) : accKey t m = accKey s m :=
    (headers m hm).readKey (off := ABI.accKeyOffset) (by decide)
  obtain ⟨refresh, bank, ⟨m, hm, matchKey⟩, coherent⟩ := fresh j hj
    (leg.readU8 (off := LegOff.active) (by decide) ▸ active) (leg.readU8 (off := LegOff.side) (by decide) ▸ side)
  exact ⟨(leg.readU64 (off := LegOff.lastRefreshSlot) (by decide)).trans refresh,
    (leg.readU8 (off := LegOff.bankruptMark) (by decide)).trans bank,
    ⟨m, hm, (key m hm).trans (matchKey.trans ek.symm)⟩, fun m hm matchKey => leg_market_fresh_preserved
      (headers m hm) (markets m hm) leg program (coherent m hm ((key m hm).symm.trans (matchKey.trans ek)))⟩

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- Non-capital byte preservation also preserves the complete positive-PnL sum. -/
theorem portfolio_pnl_preserved {s t : SvmState} {base : Ptr} (valid : SpanValid base PflOff.size)
    (kept : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
      t.mem (base + UInt64.ofNat n) = s.mem (base + UInt64.ofNat n)) :
    ∀ idx : Nat, posPnlFrom base t idx = posPnlFrom base s idx := by
  intro idx
  by_cases inside : idx < 8
  · have leg := portfolio_leg_region valid (by u64_arith : (UInt64.ofNat idx).toNat < 8) kept
    rw [posPnlFrom_lt8 base t inside, posPnlFrom_lt8 base s inside, leg.readU8 (off := LegOff.active) (by decide),
      leg.readU64 (off := LegOff.posPnl) (by decide), portfolio_pnl_preserved valid kept (idx + 1)]
  · rw [posPnlFrom_ge8 base t (by omega), posPnlFrom_ge8 base s (by omega)]
termination_by idx => 8 - idx

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- Exact NAV reevaluation after a collateral credit. Freshness premises concern the finite
    leg and market reads, rather than assuming that the post-state NAV reader succeeds. -/
theorem loadFreshPvNav_of_fresh_credit {s s1 : SvmState} {vData mCtx slot : Ptr} {pfl perc : AccountView}
    {mkts : List AccountView} {navDep amount : UInt64}
    (key : readPubkey s1 pfl.keyPtr = readPubkey s1 (vData + PvOff.vaultPortfolio))
    (owner : readPubkey s1 pfl.ownerPtr = readPubkey s1 perc.keyPtr)
    (len : s1.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size)
    (magic : s1.readU32 (pfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO)
    (pflMem : WireAuto.CpiBufAuto.inAccMem pfl.dataPtr PflOff.size.toNat)
    (percMem : WireAuto.CpiBufAuto.inAccMem perc.keyPtr 32) (headers : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m 88)
    (markets : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m.dataPtr MktOff.size.toNat) (count : mkts.length ≤ 8)
    (ctxBound : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat) (ctxAbove : s1.stackSp.toNat ≤ mCtx.toNat)
    (room : MathSpecs.StackRoom s1 192) (ctxStart : s1.readU64 (mCtx + 0) = trailStartOf mkts)
    (ctxKey : s1.readU64 (mCtx + 8) = perc.keyPtr) (ctxCount : s1.readU64 (mCtx + 16) = UInt64.ofNat mkts.length)
    (cursors : TrailCursors (trailStartOf mkts) mkts s1) (nondup : ∀ m ∈ mkts, s1.readU8 m = ABI.nonDupMarker)
    (fresh : PflLegsFresh pfl.dataPtr perc.keyPtr slot 1 mkts s1) (pnl : posPnlFrom pfl.dataPtr s1 0 = 0)
    (nav : navDep.toNat = (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat)
    (credit : (s1.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
      (s.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat)
    (locked : s1.readU64 (pfl.dataPtr + PflOff.totalLockedMm) = s.readU64 (pfl.dataPtr + PflOff.totalLockedMm))
    (fit : navDep.toNat + amount.toNat < 2 ^ 64) :
    ∃ t, loadFreshPvNav vData pfl perc mCtx slot 1 s1 = .ok (navDep + amount, navDep + amount) t := by
  obtain ⟨t, scan, frame⟩ := scanPvPflPosPnlLoop_ok pflMem percMem headers markets count ctxBound 8 0 0 s1 rfl
    ctxAbove room ctxStart ctxKey ctxCount cursors nondup fresh (by
      simp only [UInt64.toNat_zero, pnl, Nat.add_zero]
      decide)
  simp only [pnl, UInt64.toNat_zero, Nat.add_zero, show UInt64.ofNat 0 = (0 : UInt64) from rfl] at scan
  have res := loadFreshPvNav_of_scan_zero (vData := vData) key owner len magic scan
  simp only [locked, frame.readU64 (WireAuto.CpiBufAuto.inAccMem_sub pflMem (off := PflOff.capital) (w := 8)
    (by decide)), frame.readU64 (WireAuto.CpiBufAuto.inAccMem_sub pflMem (off := PflOff.totalLockedMm) (w := 8)
    (by decide))] at res
  have bound : (s1.readU64 (pfl.dataPtr + PflOff.capital)).toNat +
      (s.readU64 (pfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by omega
  exact ⟨t, UInt64.toNat_inj.mp ((toNat_add_eq bound).trans (.trans (by omega) (toNat_add_eq fit).symm)) ▸ res bound⟩

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- Finite account and leg conditions consumed by the strict NAV scan. -/
structure NavScanInputs (s : SvmState) (vData : Ptr) (pfl perc : AccountView)
    (mkts : List AccountView) (slot : Ptr) : Prop where
  key : readPubkey s pfl.keyPtr = readPubkey s (vData + PvOff.vaultPortfolio)
  owner : readPubkey s pfl.ownerPtr = readPubkey s perc.keyPtr
  len : s.readU64 (pfl + ABI.accDataLenOffset) = PflOff.size
  magic : s.readU32 (pfl.dataPtr + PflOff.magic) = MAGIC_PORTFOLIO
  pflMem : WireAuto.CpiBufAuto.inAccMem pfl.dataPtr PflOff.size.toNat
  percMem : WireAuto.CpiBufAuto.inAccMem perc.keyPtr 32
  headers : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m 88
  markets : ∀ m ∈ mkts, WireAuto.CpiBufAuto.inAccMem m.dataPtr MktOff.size.toNat
  count : mkts.length ≤ 8
  nondup : ∀ m ∈ mkts, s.readU8 m = ABI.nonDupMarker
  fresh : PflLegsFresh pfl.dataPtr perc.keyPtr slot 1 mkts s
  pnl : posPnlFrom pfl.dataPtr s 0 = 0

open Percolator.Verify.AbstractVaultWithdrawFull in
/-- The initialized market-context words and stack room for a strict NAV call. -/
structure NavContextInputs (s : SvmState) (mCtx : Ptr) (perc : AccountView)
    (mkts : List AccountView) : Prop where
  bound : mCtx.toNat + 24 ≤ STACK_MEM_HI.toNat
  above : s.stackSp.toNat ≤ mCtx.toNat
  room : MathSpecs.StackRoom s 192
  start : s.readU64 (mCtx + 0) = trailStartOf mkts
  key : s.readU64 (mCtx + 8) = perc.keyPtr
  count : s.readU64 (mCtx + 16) = UInt64.ofNat mkts.length
  cursors : TrailCursors (trailStartOf mkts) mkts s

/-- The account bytes needed for replay, deliberately excluding the credited capital word. -/
structure NavByteAgreement (s t : SvmState) (vData : Ptr) (pfl perc : AccountView)
    (mkts : List AccountView) : Prop where
  valid : SpanValid pfl.dataPtr PflOff.size
  portfolio : ∀ n : Nat, n < PflOff.size.toNat → n < 88 ∨ 96 ≤ n →
    t.mem (pfl.dataPtr + UInt64.ofNat n) = s.mem (pfl.dataPtr + UInt64.ofNat n)
  header : RegionAgreement s t pfl 88
  vaultKey : RegionAgreement s t (vData + PvOff.vaultPortfolio) 32
  program : RegionAgreement s t perc.keyPtr 32
  headers : ∀ m ∈ mkts, RegionAgreement s t m 88
  markets : ∀ m ∈ mkts, RegionAgreement s t m.dataPtr MktOff.size

/-- Rebuild all strict scan conditions from the preserved byte regions. -/
theorem NavScanInputs.preserved {s t : SvmState} {vData slot : Ptr} {pfl perc : AccountView} {mkts : List AccountView}
    (I : NavScanInputs s vData pfl perc mkts slot) (A : NavByteAgreement s t vData pfl perc mkts) :
    NavScanInputs t vData pfl perc mkts slot :=
  have key {b : Ptr} (R : RegionAgreement s t b 32) : readPubkey t b = readPubkey s b :=
    readPubkey_eq_of_memEqRange (Nat.le_of_lt R.valid.2) R.bytes
  have magic := portfolio_noncapital_region A.valid (off := PflOff.magic) (width := 4) (by decide)
    (Or.inl (by decide)) A.portfolio
  ⟨(A.header.readKey (off := ABI.accKeyOffset) (by decide)).trans (I.key.trans (key A.vaultKey).symm),
    (A.header.readKey (off := ABI.accOwnerOffset) (by decide)).trans (I.owner.trans (key A.program).symm),
    (A.header.readU64 (off := ABI.accDataLenOffset) (by decide)).trans I.len,
    (readU32_eq_of_memEqRange (Nat.le_of_lt magic.valid.2) magic.bytes).trans I.magic,
    I.pflMem, I.percMem, I.headers, I.markets, I.count,
    fun m hm => (UInt64.add_zero m ▸ (A.headers m hm).readU8 (off := 0) (by decide) : t.readU8 m = _).trans
      (I.nondup m hm),
    portfolio_fresh_preserved A.valid A.portfolio A.program A.headers A.markets I.fresh,
    (portfolio_pnl_preserved A.valid A.portfolio 0).trans I.pnl⟩

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
