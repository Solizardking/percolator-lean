/-
  Percolator.Verify.TypedLiqMultiLegMode1
  Closes Issue #103 (Part 2): constructive multi-leg Mode 1 (keeper-takeover) liquidation existence from
  portfolio `equity < maintenance margin` across all 8 leg slots, with sibling legs on the target market
  and on trailing markets preserved, and a concrete two-market two-leg witness.
-/
import Percolator.Verify.TypedLiqMultiLegExists
import Percolator.Verify.TypedLiqMode1Chain

namespace Percolator.Verify.TypedLiqMultiLegMode1

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Helpers Percolator.Verify.TypedLiqMode1Exists
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqMultiLegExists
open LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
open LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### 1. Mode 1 Freshness Prefix With Trailing Markets After the Keeper Accounts -/

/-- Mode 1 freshness prefix: the keeper portfolio and owner cursors, then `nAcc - 9` trailing markets. -/
def multiLegMode1Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView)
    (nAcc : UInt64) : SolanaM Ptr := do
  let arr ← stackAlloc 8
  storeU64 arr 0 mkt
  SolanaM.require (nAcc >= 9) Err.notEnoughAccountKeys
  let lpTmp ← AccountView.nextCursor tokProg
  let loTmp ← AccountView.nextCursor lpTmp
  let tc := if nAcc > 9 then nAcc - 9 else 0
  let ts ← if tc > 0 then AccountView.nextCursor loTmp else pure 0
  let ctx ← stackAlloc 40
  storeU64 ctx 0 pid
  storeU64 ctx 8 arr
  storeU64 ctx 16 1
  storeU64 ctx 24 ts
  storeU64 ctx 32 tc
  pure ctx

/-- The Mode 1 remainder after the target settle. -/
def multiLegMode1Next (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr)
    (nAcc rawB nM : UInt64) (side : UInt8) (slot mid i : UInt64) : SolanaM Unit := do
  let ctx ← multiLegMode1Setup mkt pid tokProg nAcc
  checkAllLegsFreshLoop (AccountView.dataPtr victim) ctx slot 0 false
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt (AccountView.dataPtr victim) i) 0 rawB 0 0 0 nM 0 1 side
    (TypedLiqPhases.liqTail dex mkt victim tokProg pid nAcc 0 1 side rawB slot mid ctx i)

theorem multiLeg_mode1_setup {mkt : AccountView} {pid : Ptr} {tp kp ko : AccountView}
    {nAcc trailStart : UInt64} {t : SvmState} (room : StackRoom t 49)
    (hn : decide (nAcc ≥ 9) = true)
    (cur : ∀ X, MemStackOr t X (fun _ => False) → AccountView.nextCursor tp X = .ok kp X ∧
      AccountView.nextCursor kp X = .ok ko X ∧
      (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) X =
        .ok trailStart X) :
    multiLegMode1Setup mkt pid tp nAcc t =
      .ok (freshSetupState mkt pid trailStart (if nAcc > 9 then nAcc - 9 else 0) t).stackSp
        (freshSetupState mkt pid trailStart (if nAcc > 9 then nAcc - 9 else 0) t) := by
  have lo := room.1
  have hi := room.2
  change t.stackSp.toNat ≤ 12884901888 at hi
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
    change 8 ≤ _
    omega)
  have mem : MemStackOr t (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt)
      (fun _ => False) :=
    stackOnly_writeU64 (s := t) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega)
  obtain ⟨c1, c2, c3⟩ := cur _ mem
  unfold multiLegMode1Setup
  have a8 := alloc_ok t 8 8 (by decide)
  have a40 := alloc_ok (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt) 40 40
    (by decide)
  have st (s : SvmState) (q o v : UInt64) : storeU64 q o v s = .ok () (s.writeU64 (q + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step a8 (bind_step (st _ _ 0 _) (bind_step (guard hn)
    (bind_step (by simpa only [u64_add_0] using c1) (bind_step (by simpa only [u64_add_0] using c2) ?_))))
  dsimp only
  by_cases htc : (if nAcc > 9 then nAcc - 9 else 0) > 0
  · simp only [htc, ↓reduceIte] at c3 ⊢
    refine bind_step c3 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]
  · simp only [htc, ↓reduceIte] at c3 ⊢
    refine bind_step c3 (bind_step a40 ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0,
      writeU64_stackSp]

/-! ### 2. Multi-Leg Mode 1 Conditions and Exact Postcondition -/

/-- Multi-leg Mode 1 (keeper takeover) preconditions tied to Core's `equity < mm`
(`portfolioEquityNat < portfolioMmNat` across all 8 leg slots) under `PortfolioMarginCoherent`.
The victim holds `2 ≤ activeLegCount` open legs: the liquidated target leg `i` and sibling legs that cover
their own cached maintenance margin (`sibCovered`) and are fresh on the target market or on `nAcc - 9`
trailing markets (Core's Mode 1 layout needs `nAcc ≥ 9`: the nine base accounts, then the trailing markets).
Liquidatability is derived from `equityBreach` alone (no independent shortfall or underwater premise). -/
structure MultiLegMode1Conditions (input : Ptr) (s : SvmState) where
  dex : AccountView
  mkt : AccountView
  victim : AccountView
  liqTok : AccountView
  mint : AccountView
  vault : AccountView
  tokProg : AccountView
  kp : AccountView
  ko : AccountView
  ix : LeanSVM.ByteSlice
  pid : Ptr
  sIn : SvmState
  nAcc : UInt64
  trailStart : UInt64
  D : Dex
  M : Market
  H : PortfolioHeader
  L : Leg
  HK : PortfolioHeader
  LK : Leg
  i : UInt64
  k : UInt64
  slot : UInt64
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s
  num : Input.numAccounts input s = .ok nAcc s
  nine : decide (nAcc ≥ 9) = true
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : TypedLiqMode1.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s =
    .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s =
    .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp)
  idx : i.toNat < 8
  kidx : k.toNat < 8
  reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L
  kreads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK
  room : StackRoom sIn 2048
  guards : ∀ t, MemStackOr sIn t (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    AccountView.nextCursor tokProg t = .ok kp t ∧ AccountView.nextCursor kp t = .ok ko t ∧
    (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) t =
      .ok trailStart t ∧ TypedLiqMode1.TakerGuards dex victim kp ko pid t
  pubkeys : ∀ t, MemStackOr sIn t (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey t (AccountView.ownerPtr mkt) = readPubkey t pid ∧
    t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey t (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
    inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
    ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) x
  mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
    SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32
  activeMarket : M.status = STATUS_ACTIVE
  magic : M.magic = MAGIC_MARKET
  fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
  activeLeg : L.active ≠ 0
  openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  entry : L.entryK = kSideOf L M
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  mmFresh : L.cachedMm.toNat = newMarginNat L M M.mmBps
  coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)
  equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) <
    portfolioMmNat sIn (AccountView.dataPtr victim)
  sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).posPnl.toNat
  multiLeg : 2 ≤ activeLegCount sIn (AccountView.dataPtr victim)
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 9 then nAcc - 9 else 0) i j sIn
  kfree : LK.active = 0
  kocc : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0
  kmiss : ∀ j : UInt64, j.toNat < 8 →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId
  kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT
  kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64
  kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64
  kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64
  kcnt : M.activeLegs.toNat + 1 < 2 ^ 64
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side
    L.rawBasis) (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
  parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s
  ixLen : 1 ≤ ix.len.toNat
  opcode : s.readU8 ix.ptr = 12

/-- Exact multi-leg Mode 1 outcome: the target leg is cleared (its `rawBasis` and the portfolio `totalMm`
strictly drop, `activeLegCount` drops by one), every sibling leg is untouched, the market and DEX are
unchanged, and the keeper holds the taken-over leg. -/
def MultiLegMode1Post {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s)
    (post : SvmState) : Prop :=
  let pT := AccountView.dataPtr h.victim
  let pK := AccountView.dataPtr h.kp
  let kl := creditedLeg (keeperSettled h.LK h.M h.L.market h.slot) h.M h.L.side h.L.rawBasis
  let M' := bumped h.M
  2 ≤ activeLegCount h.sIn pT ∧ activeLegCount h.sIn pT ≤ 8 ∧
  activeLegCount post pT + 1 = activeLegCount h.sIn pT ∧
  Dex.read post (AccountView.dataPtr h.dex) = h.D ∧ Market.read post (AccountView.dataPtr h.mkt) = h.M ∧
  PortfolioHeader.read post pT =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } ∧
  (PortfolioHeader.read post pT).totalMm.toNat < h.H.totalMm.toNat ∧
  Leg.read post (legPtrAt pT h.i) = zeroLeg ∧
  (Leg.read post (legPtrAt pT h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read post (legPtrAt pT j) = Leg.read h.sIn (legPtrAt pT j)) ∧
  (∃ nM nI : UInt64, nM.toNat = newMarginNat kl M' M'.mmBps ∧ nI.toNat = newMarginNat kl M' M'.imBps ∧
    Leg.read post (legPtrAt pK h.k) =
      { kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := h.slot, bankruptMark := 0,
                postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0, lockedMm := nM }) ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.k → Leg.read post (legPtrAt pK j) = Leg.read h.sIn (legPtrAt pK j))

private theorem run_congr' {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α}
    (eq : f = g) (run : g s = .ok a t) : f s = .ok a t := eq ▸ run

theorem multiLeg_mode1_wire_prefix {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s)
    {t post : SvmState} {nM : UInt64} {H' : PortfolioHeader} {L' : Leg}
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D h.M H' L')
    (hc : H'.capital = 0) (hl : L'.lockedMm = 0) (hm : L'.cachedMm = nM) (hp : L'.posPnl = 0)
    (next : multiLegMode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis nM h.L.side h.slot h.M.marketId h.i t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have idxBool : decide (h.i < MAX_LEGS) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side
    Market.oiLongOff Market.oiShortOff h.M.oiLong h.M.oiShort
    (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  have oiBool : decide ((if h.L.side = SIDE_LONG then h.M.oiLong else h.M.oiShort) > 0) = true :=
    decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode ?_))
  refine bind_step (guard (by decide)) (bind_step h.qty (bind_step h.checks ?_))
  refine bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct ?_)))
  refine bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle ?_)))
  refine bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard idxBool) ?_))
  refine bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl)
    (bind_step (fieldRun Leg.rawBasis h.reads.rl) (bind_step (guard (by simp [sideBool, rawBool])) ?_)))
  refine bind_step oiRun (bind_step (guard oiBool) (bind_step settle ?_))
  refine bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))
  rw [hc, hl, hm, hp]
  refine run_congr' ?_ next
  simp (config := {decide := true}) only [multiLegMode1Next, multiLegMode1Setup,
    TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind,
    TypedLiqPhases.ite_bind_solana,
    beq_self_eq_true, ↓reduceIte, Bool.true_or, Bool.or_true, Bool.false_or, decide_false,
    UInt64.sub_self, Bool.or_self, Bool.and_self, ge_iff_le, gt_iff_lt]
  all_goals rfl

abbrev MultiLegMode1Conditions.d {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.dex
abbrev MultiLegMode1Conditions.m {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.mkt
abbrev MultiLegMode1Conditions.pK {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.kp
abbrev MultiLegMode1Conditions.pT {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.victim
abbrev MultiLegMode1Conditions.Q {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) :
    Ptr → Prop :=
  TypedTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) h.pT h.pK

/-! ### 3. Constructive Multi-Leg Mode 1 Liquidation -/

/-- Shared multi-leg Mode 1 post-settle freshness + effective-qty + notional calculation,
reused by both `multiLeg_mode1_constructive_framed` and `multiLeg_mode1_general_constructive_framed`. -/
theorem multiLeg_mode1_fresh_notional_exists {dex mkt victim kp ko tokProg : AccountView}
    {pid nAcc trailStart i slot : UInt64}
    {sIn t : SvmState} {D1 : Dex} {M M1 : Market} {H1 : PortfolioHeader} {L L1 : Leg}
    (qf : TypedTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr kp))
    (hi : i.toNat < 8)
    (hrm : Market.read sIn (AccountView.dataPtr mkt) = M)
    (ct : Ctx sIn t (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) D1 M1 H1 L1)
    (roomT : StackRoom t 1992) (hnine : decide (nAcc ≥ 9) = true)
    (hguards : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
      AccountView.nextCursor tokProg u = .ok kp u ∧
      AccountView.nextCursor kp u = .ok ko u ∧
      (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) u =
        .ok trailStart u)
    (pubkeys : ∀ u, MemStackOr sIn u (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
        (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
      readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
      u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧
      readPubkey u (AccountView.keyPtr mkt) = L.market)
    (nonzero : mkt ≠ 0)
    (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨
        inSpan (AccountView.ownerPtr mkt) 32 x ∨
        inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
      ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) x)
    (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧
      SpanValid (AccountView.ownerPtr mkt) 32 ∧
      SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
    (hM1Fields : M1.magic = M.magic ∧ M1.marketId = M.marketId ∧ M1.dex = M.dex ∧
      M1.markPrice = M.markPrice ∧ M1.lastOracleSlot = M.lastOracleSlot ∧
      M1.maxStaleness = M.maxStaleness ∧ M1.imBps = M.imBps ∧ M1.mmBps = M.mmBps ∧
      M1.liqFeeBps = M.liqFeeBps ∧ M1.minMm = M.minMm ∧ M1.oiLong = M.oiLong ∧
      M1.oiShort = M.oiShort ∧ M1.rawBasisLong = M.rawBasisLong ∧
      M1.rawBasisShort = M.rawBasisShort ∧ M1.kLong = M.kLong ∧ M1.kShort = M.kShort)
    (hL1Fields : L1.side = L.side ∧ L1.rawBasis = L.rawBasis ∧ L1.market = L.market ∧
      L1.bankruptMark = 0 ∧ L1.entryK = kSideOf L1 M1 ∧
      L1.postOracle = (if M1.lastOracleSlot == slot then 1 else 0) ∧
      L1.lastRefreshSlot = slot ∧ L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps)
    (magic : M.magic = MAGIC_MARKET)
    (fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (sideNe : L.side ≠ SIDE_FLAT) (risk : 0 < L.rawBasis.toNat)
    (hNotFit : (effNat L M * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64)
    (hfitT : SyncFits L1 M1 H1)
    (h1Bound : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64)
    (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
      let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
      lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
      SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) mkt pid slot trailStart
        (if nAcc > 9 then nAcc - 9 else 0) i j sIn) :
    let tc : UInt64 := if nAcc > 9 then nAcc - 9 else 0
    let a := freshSetupState mkt pid trailStart tc t
    ∃ (b e v : SvmState) (eff notional : UInt64),
      a.stackSp ≠ 0 ∧
      a.readU64 a.stackSp = pid ∧ a.readU64 (a.stackSp + 8) = t.stackSp - 8 ∧
      a.readU64 (a.stackSp + 16) = 1 ∧ a.readU64 (t.stackSp - 8) = mkt ∧
      multiLegMode1Setup mkt pid tokProg nAcc t = .ok a.stackSp a ∧
      checkAllLegsFreshLoop (AccountView.dataPtr victim) a.stackSp slot 0 false a = .ok () b ∧
      sideEffQty (AccountView.dataPtr mkt) L.side L.rawBasis b = .ok eff e ∧
      eff.toNat = effNat L M ∧
      mulDiv64Ceil eff M.markPrice POS_SCALE e = .ok notional v ∧
      notional.toNat = (eff.toNat * M.markPrice.toNat + 1000000 - 1) / 1000000 ∧
      Ctx sIn b (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) D1 M1 H1 L1 ∧
      Ctx sIn v (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) D1 M1 H1 L1 ∧
      Below a v (TypedTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (AccountView.dataPtr kp)) ∧
      StackRoom v 1008 := by
  have pfT := qf.pfL
  have fT := pfT.leg hi
  obtain ⟨hMagic, -, -, hMark, hSlot, hStale, hImBps, hMmBps, -, hMinMm,
    hOiL, hOiS, hRawL, hRawS, hKL, hKS⟩ := hM1Fields
  let tc : UInt64 := if nAcc > 9 then nAcc - 9 else 0
  let a := freshSetupState mkt pid trailStart tc t
  obtain ⟨-, nz, ast, amem⟩ := freshSetup_exists mkt pid trailStart tc t (roomT.mono (by omega))
  have wO : MemStackOr sIn t (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) := op17_wall_of_ctx fT ct
  have setup : multiLegMode1Setup mkt pid tokProg nAcc t = .ok a.stackSp a :=
    multiLeg_mode1_setup (ko := ko) (kp := kp) (roomT.mono (by omega)) hnine fun X hX =>
      hguards X (wO.trans_same (hX.weaken fun _ => False.elim))
  have ca := ct.stackOnly fT amem
  have roomA : StackRoom a 1944 := ast.room_after (roomT.mono (by omega))
  obtain ⟨r0, r1, r2, -, -, r3⟩ := freshSetup_reads_gen mkt pid trailStart tc t
    (roomT.mono (by omega))
  have pubOp (u : SvmState) (hu : MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i))) :=
    pubkeys u (quadL qf hi hu)
  have hTargetSup : ∀ u, Below a u (fun _ => False) →
      Nonempty (SuppliedLiveLeg (AccountView.dataPtr victim)
        (legPtrAt (AccountView.dataPtr victim) i) a.stackSp slot u) := by
    intro u hb
    have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
      have r2' := roomA.2
      change a.stackSp.toNat ≤ 12884901888 at r2'
      exact r2'
    have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hb.1 aspLt
    have wU : MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
        (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) :=
      (wO.trans_same (amem.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
    have cu := ca.stackOnly fT wAu
    obtain ⟨own, sz, mkey⟩ := pubOp u wU
    have r1A : 208 ≤ t.stackSp.toNat := (roomT.mono (by omega)).1
    have r2A : t.stackSp.toNat ≤ 12884901888 := roomT.2
    have aspEq : a.stackSp = t.stackSp - 8 - 40 := by simp only [a, freshSetupState, writeU64_stackSp]
    have tsp : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by
      change 8 ≤ _
      omega)
    have aspN : a.stackSp.toNat = t.stackSp.toNat - 48 := by
      have h1 : (t.stackSp - 8 - 40).toNat = (t.stackSp - 8).toNat - 40 := u64_sub_toNat_noWrap (by
        change 40 ≤ (t.stackSp - 8).toNat
        omega)
      rw [aspEq, h1]
      omega
    have cell (o : UInt64) (ho : o.toNat ≤ 40) : u.readU64 (a.stackSp + o) = a.readU64 (a.stackSp + o) := by
      have add : (a.stackSp + o).toNat = a.stackSp.toNat + o.toNat := u64_add_toNat_noWrap (by
        change _ + _ < 2 ^ 64
        omega)
      exact cell_eq hb (by omega) (by
        change _ + 8 ≤ 12884901888
        omega) (fun _ _ hf => hf)
    have c0 := cell 0 (by decide)
    rw [u64_add_0] at c0
    have c8 := cell 8 (by decide)
    have c16 := cell 16 (by decide)
    have cHead : u.readU64 (t.stackSp - 8) = mkt :=
      (cell_eq hb (by omega) (by
        change (t.stackSp - 8).toNat + 8 ≤ 12884901888
        omega) (fun _ _ hf => hf)).trans r3
    have factsT := liveFacts cu fT.vl (pid := u.readU64 a.stackSp) (slot := slot)
      (by
        rw [c0, r0]
        exact own) sz (hMagic.trans magic)
      (hL1Fields.1.symm ▸ sideNe) (hL1Fields.2.1.symm ▸ risk) hL1Fields.2.2.2.1
      hL1Fields.2.2.2.2.1 hL1Fields.2.2.2.2.2.1
      (by
        rw [hSlot, hStale]
        exact fresh) hL1Fields.2.2.2.2.2.2.2 hfitT
    exact ⟨suppliedOf mkt nonzero factsT (c16.trans r2) (c8.trans r1) cHead (by
      rw [mkey]
      have hmk := congrArg Leg.market cu.rl
      rw [hL1Fields.2.2.1] at hmk
      exact hmk.symm)⟩
  obtain ⟨b, freshRun, cb, hb, roomB⟩ := checkAllLegsFreshLoop_multiLeg_exists pfT hi ct wO
    (roomT := roomT.mono (by omega)) (rem := 1500) hL1Fields.2.2.2.2.2.2.1 hTargetSup siblings
    (fun j hj hne hsib hmEq u hbu => by
      have aspLt : a.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        have r2' := roomA.2
        change a.stackSp.toNat ≤ 12884901888 at r2'
        exact r2'
      have wAu : MemStackOr a u (fun _ => False) := MemBelowSpOr.to_memStackOr hbu.1 aspLt
      have wU : MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
          (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) :=
        (wO.trans_same (amem.weaken fun _ => False.elim)).trans_same (wAu.weaken fun _ hf => hf.elim)
      have hcu := ca.stackOnly fT wAu
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibFacts_of_settled (M := M) pfT hi hj hne hcu wU hsib rfl hmEq
        ⟨hMagic, hKL, hKS, hSlot, hStale, hMark, hImBps, hMmBps, hMinMm, hOiL, hOiS, hRawL, hRawS⟩
        hrm mktHdr mktHdrValid hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    (fun j hj hne hsib _ => by
      have hb1 := h1Bound j hj hne
      exact multiLeg_sibTrailFit_of_settled hsib hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2)
    mktHdr mktHdrValid
  obtain ⟨eff, e, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm L sideNe risk (roomB.mono (by omega))
  have ce := cb.stackOnly fT effStep.2.1
  have eroom : StackRoom e 72 := effStep.1.room_after (roomB.mono (by omega))
  have effVal' : eff.toNat = effNat L M := by
    rw [effVal]
    unfold effNat
    simp only [hOiL, hOiS, hRawL, hRawS]
  obtain ⟨notional, v, notRun, notVal, -, notStep, notMem, -⟩ :=
    mulDiv64Ceil_succeeds_full eff M.markPrice POS_SCALE e (by decide)
      (by
        change (eff.toNat * M.markPrice.toNat + 1000000 - 1) / 1000000 < 2 ^ 64
        rw [effVal']
        exact hNotFit) (eroom.mono (by omega))
  have cv := ce.stackOnly fT (memStackOr_false_of_stack notMem)
  have vroom : StackRoom v 1008 := (effStep.1.trans notStep).room_after (roomB.mono (by omega))
  have belowAB : Below a b (TypedTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) :=
    hb.weaken fun _ => False.elim
  have belowAV := (belowAB.trans (sideEffQty_belowSp (roomB.mono (by omega)) effRun)).trans
    (mulDiv64Ceil_belowSp (eroom.mono (by omega)) notRun)
  exact ⟨b, e, v, eff, notional, nz, r0, r1, r2, r3, setup, freshRun, effRun, effVal',
    notRun, notVal, cb, cv, belowAV, vroom⟩

/-- Constructive multi-leg Mode 1 liquidation (`mode = 1`) with the explicit `QuadWall` frame. -/
theorem multiLeg_mode1_constructive_framed {input : Ptr} {s : SvmState}
    (h : MultiLegMode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1Post h sPost ∧
      MemStackOr h.sIn sPost h.Q := by
  have qf := h.frame
  have pfT := qf.pfL
  have pfK := qf.pfS
  have fT := pfT.leg h.idx
  have fK := pfK.leg h.kidx
  have kidx := h.kidx
  have sideNe : h.L.side ≠ SIDE_FLAT := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have hSingleLe := coherent_single_le_totals h.coherent h.idx
  have hMmLe : h.L.cachedMm.toNat ≤ h.H.totalMm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.1
  have hImLe : h.L.cachedIm.toNat ≤ h.H.totalIm.toNat := h.reads.rl ▸ h.reads.rh ▸ hSingleLe.2.2
  have hTargetBreach :=
    target_breach_of_portfolio_equity_lt_mm h.coherent h.idx h.sibCovered h.equityBreach
  have hPosCachedMm : 0 < h.L.cachedMm.toNat := h.reads.rl ▸ hTargetBreach.2.1
  have hnM0 : 0 < newMarginNat h.L h.M h.M.mmBps := by
    rw [← h.mmFresh]
    exact hPosCachedMm
  obtain ⟨t, nM, nI, settle, vM, vI, ct0⟩ := settleAndRefreshLeg_open_settled_exists pfT h.idx h.slot false
    h.reads (h.room.mono (by omega)) h.activeMarket h.openLeg h.risk h.entry h.noPnl h.fits
  simp only [h.noLock, h.noCapital, lockRebal_noCap] at ct0
  have ct : Ctx h.sIn t _ _ _ (legPtrAt h.pT h.i) h.D h.M (PortfolioHeader.read t h.pT)
      (Leg.read t (legPtrAt h.pT h.i)) := ⟨ct0.rd, ct0.rm, rfl, rfl, ct0.w⟩
  have eL := ct0.rl
  have eH := ct0.rh
  generalize Leg.read t (legPtrAt h.pT h.i) = L1 at ct eL
  generalize PortfolioHeader.read t h.pT = H1 at ct eH
  have st1 : StackStep h.sIn t 56 :=
    ((TypedTradeWire1.settle_idk pfT h.idx h.slot false).run (fun _ => h.room.mono (by omega)) settle).1
  have roomT : StackRoom t 1992 := st1.room_after (h.room.mono (by omega))
  let tc : UInt64 := if h.nAcc > 9 then h.nAcc - 9 else 0
  let a := freshSetupState h.mkt h.pid h.trailStart tc t
  have hfmFit : (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0).toNat +
      nM.toNat < 2 ^ 64 := by
    rw [vM]
    exact h.fits.2.2.2.2.2.1
  have hfiFit : (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0).toNat +
      nI.toNat < 2 ^ 64 := by
    rw [vI]
    exact h.fits.2.2.2.2.2.2.1
  have hfitT : SyncFits L1 h.M H1 := syncFits_after h.fits (by rw [eL]) (by rw [eL]) vM vI (by rw [eL])
    (by rw [eL]) (by rw [eH]) (by rw [eH]) (by
        rw [eL]
        exact Nat.zero_le _)
    (by
        rw [eH]
        simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2)
  have h1Bound (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ h.i) :
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤ H1.totalMm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤ H1.totalIm.toNat ∧
      (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤ H1.totalLockedMm.toNat ∧
      H1.capital.toNat + H1.totalLockedMm.toNat < 2 ^ 64 := by
    have h2 := coherent_leg_le_totals h.coherent h.idx hj hne
    have h2m : h.L.cachedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).cachedMm.toNat ≤
        h.H.totalMm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.2.1
    have h2i : h.L.cachedIm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).cachedIm.toNat ≤
        h.H.totalIm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.2.2
    have h2l : h.L.lockedMm.toNat + (Leg.read h.sIn (legPtrAt h.pT j)).lockedMm.toNat ≤
        h.H.totalLockedMm.toNat := by
      simpa only [h.reads.rl, h.reads.rh] using h2.1
    have hgm : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hgi : h.H.totalIm ≥ h.L.cachedIm := UInt64.le_iff_toNat_le.mpr (by omega)
    have hl0 : h.L.lockedMm.toNat = 0 := by
      rw [h.noLock]
      rfl
    rw [eH]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfmFit, ite_eq_left hgm, UInt64.toNat_sub_of_le _ _ hgm]
      omega
    · dsimp only
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt hfiFit, ite_eq_left hgi, UInt64.toNat_sub_of_le _ _ hgi]
      omega
    · dsimp only
      omega
    · dsimp only
      rw [UInt64.toNat_zero, Nat.zero_add]
      exact h.H.totalLockedMm.toNat_lt
  obtain ⟨b, e, v, eff, notional, nz, r0, r1, r2, r3, setup, freshRun, effRun, -, notRun, -,
    cb, cv, belowAV, vroom⟩ :=
    multiLeg_mode1_fresh_notional_exists qf h.idx h.reads.rm ct roomT h.nine
      (fun X hX => by
        obtain ⟨c1, c2, c3, -⟩ := h.guards X hX
        exact ⟨c1, c2, c3⟩)
      h.pubkeys h.nonzero h.mktHdr h.mktHdrValid
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      ⟨by rw [eL], by rw [eL], by rw [eL], by rw [eL], by
          rw [eL]
          exact h.entry,
        by rw [eL], by rw [eL], by
          rw [eL]
          exact vM⟩
      h.magic h.fresh sideNe h.risk h.fits.1 hfitT h1Bound h.siblings
  have kleg (j : UInt64) (hj : j.toNat < 8) : Leg.read v (legPtrAt h.pK j) = Leg.read h.sIn (legPtrAt h.pK j) :=
    foreign_leg qf h.idx hj (op17_wall_of_ctx fT cv)
  have wV := quadL qf h.idx (op17_wall_of_ctx fT cv)
  obtain ⟨u1, u2, u3, u4, nK, nIK, alloc, c1rl, settleK, credit, imRun, hK, hIK, c4, cT, roomU4⟩ :=
    mode1_keeper_takeover_exists qf h.idx h.kidx cv h.kreads roomT (vroom.mono (by omega))
      nz r0 r1 r2 r3 belowAV h.pubkeys h.nonzero h.keyValid h.keyDisj h.magic h.fresh sideNe h.risk
      h.kfree h.kocc h.kmiss h.kother h.kmm h.kim h.kcap h.kcnt h.kfits h.kback h.kcover
  have bm : (if H1.totalMm ≥ L1.cachedMm then H1.totalMm - L1.cachedMm else 0) =
      (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) := by
    rw [eH, eL]
    exact tot_back _ nM (by
        rw [vM]
        exact h.fits.2.2.2.2.2.1)
  have bmI : (if H1.totalIm ≥ L1.cachedIm then H1.totalIm - L1.cachedIm else 0) =
      (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) := by
    rw [eH, eL]
    exact tot_back _ nI (by
        rw [vI]
        exact h.fits.2.2.2.2.2.2.1)
  obtain ⟨f, debitRun, dexF, mktF, hdrF, legF, othF, wallF⟩ := debitFreeK_settled_exists pfT h.idx h.slot cT
    (roomU4.mono (by omega)) (by
        rw [eL]
        exact h.activeLeg) (by
        rw [eL]
        exact h.noPnl) (by rw [eL])
    (by
        simp only [bumped, UInt64.toNat_add]
        have := h.kcnt
        simp
        omega)
    (by
        rw [bm]
        exact h.mm) (by
        rw [bmI]
        exact h.im)
    (by
        rw [eH]
        simpa only [h.noCapital, UInt64.toNat_zero, Nat.zero_add] using h.fits.2.2.2.2.2.2.2.2)
  have fLr1 : L1.rawBasis = h.L.rawBasis := by rw [eL]
  have rest (oi : UInt64) (hoi : 0 < oi.toNat) : TypedLiqPhases.mode1Rest h.dex h.mkt h.victim h.kp h.L.side
      h.L.rawBasis h.slot h.M.marketId a.stackSp h.i oi v = .ok () f := by
    unfold TypedLiqPhases.mode1Rest
    refine bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr hoi))) (bind_step alloc
      (bind_step (fieldRun Leg.side c1rl) (bind_step (guard (by simp [allocLeg])) (bind_step settleK
      (bind_step credit (bind_step imRun (by
          rw [← fLr1]
          exact debitRun)))))))
  obtain ⟨cu1, cu2, -, ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩⟩ := h.guards v (op17_wall_of_ctx fT cv)
  have tail : TypedLiqPhases.liqTail h.dex h.mkt h.victim h.tokProg h.pid h.nAcc 0 1 h.L.side h.L.rawBasis
      h.slot h.M.marketId a.stackSp h.i v = .ok () f := by
    unfold TypedLiqPhases.liqTail
    simp only [beq_self_eq_true, ↓reduceIte]
    refine bind_step (guard rfl) (bind_step (guard h.nine) (bind_step cu1 (bind_step cu2 (bind_step g1
      (bind_step g2 (bind_step g3 (bind_step g4 (bind_step g5 (bind_step g6 (bind_step g7 (bind_step g8 ?_)))))))))))
    by_cases hs : h.L.side = SIDE_LONG
    · rw [ite_eq_left (by simp [hs])]
      exact bind_step (fieldRun Market.oiLong cv.rm) (rest _ (by simpa [hs] using h.liveOi))
    · rw [ite_eq_right (by simpa using hs)]
      exact bind_step (fieldRun Market.oiShort cv.rm) (rest _ (by simpa [hs] using h.liveOi))
  have hnM : 0 < nM.toNat := by
    rw [vM]
    exact hnM0
  have hnMu : (0 : UInt64) < nM := UInt64.lt_iff_toNat_lt.mpr (by simpa using hnM)
  have feeZero : mulDiv64 notional 0 BPS_DEN v = .ok 0 v := by
    simp only [mulDiv64, show (BPS_DEN != 0) = true from rfl, Bool.or_true, beq_self_eq_true, ↓reduceIte,
      SolanaM.require]
    rfl
  have run : multiLegMode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.nAcc
      h.L.rawBasis nM h.L.side h.slot h.M.marketId h.i t = .ok () f := by
    unfold multiLegMode1Next
    refine bind_step setup (bind_step freshRun ?_)
    unfold TypedLiqPhases.liqPostFresh
    refine bind_step (checkedAdd64_succeeds 0 0 b (by decide))
      (bind_step (checkedAdd64_succeeds 0 0 b (by decide)) ?_)
    simp only [UInt64.add_zero]
    refine bind_step (guard (by simp [hnMu])) (bind_step (guard rfl)
      (bind_step (fieldRun Market.markPrice cb.rm) ?_))
    refine bind_step effRun (bind_step notRun (bind_step (fieldRun Market.liqFeeBps cv.rm) ?_))
    rw [h.noFee]
    refine bind_step feeZero ?_
    simp only [↓reduceIte, (show ¬ (0 : UInt64) > 0 by decide)]
    unfold TypedLiqPhases.liqFeeThen
    simp only [(show ¬ (0 : UInt64) > 0 by decide), ↓reduceIte]
    exact tail
  have wire := multiLeg_mode1_wire_prefix h settle ct (by rw [eH]) (by rw [eL]) (by rw [eL]) (by
      rw [eL]
      exact h.noPnl) run
  have disp : Core.dispatch input s = .ok () f := by
    rw [TypedChainComposition.dispatch_eq_route h.parse h.ixLen, h.opcode]
    exact wire
  have hdr3 : PortfolioHeader.read f h.pT = { h.H with
      totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0,
      totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0 } := by
    rw [hdrF, bm, bmI, eH]
    simp only [h.noCapital]
  have klegF := (foreign_leg qf h.idx h.kidx wallF).trans c4.rl
  have ge : h.H.totalMm ≥ h.L.cachedMm := UInt64.le_iff_toNat_le.mpr hMmLe
  have sibs : ∀ j : UInt64, j.toNat < 8 → j ≠ h.i →
      Leg.read f (legPtrAt h.pT j) = Leg.read h.sIn (legPtrAt h.pT j) := fun j hj ne => by
    rw [othF j hj ne, foreign_leg qf.swap h.kidx hj (op17_wall_of_ctx fK c4),
      Ctx.other_leg pfT h.idx hj (Ne.symm ne) cv]
  have hOpenIn : legIsOpen (Leg.read h.sIn (legPtrAt h.pT h.i)) = true := by
    rw [legIsOpen_iff_parts, h.reads.rl]
    exact ⟨h.activeLeg, sideNe, h.risk⟩
  refine ⟨f, wire, disp, ⟨h.multiLeg, activeLegCount_le_8 h.sIn h.pT,
    activeLegCount_after_zero h.idx hOpenIn legF sibs, dexF, ?_, hdr3, ?_, legF, ?_, sibs,
    ⟨nK, nIK, hK, hIK, klegF⟩, fun j hj ne => ?_⟩, ?_⟩
  · rw [mktF]
    simp only [bumped, UInt64.add_sub_cancel]
  · rw [hdr3, ite_eq_left ge, UInt64.toNat_sub_of_le _ _ ge]
    omega
  · rw [legF]
    exact h.risk
  · rw [foreign_leg qf h.idx hj wallF, Ctx.other_leg pfK h.kidx hj (Ne.symm ne) c4, kleg j hj]
  · exact (wV.trans_same (quadR qf h.kidx (op17_wall_of_ctx fK c4))).trans_same (quadL qf h.idx wallF)

/-- Constructive multi-leg Mode 1 liquidation (`handleLiquidate` + `Core.dispatch`). -/
theorem multiLeg_mode1_constructive {input : Ptr} {s : SvmState}
    (h : MultiLegMode1Conditions input s) :
    ∃ sPost, Core.TradeAndLiqOps.handleLiquidate input s = .ok () sPost ∧
      Core.dispatch input s = .ok () sPost ∧ MultiLegMode1Post h sPost := by
  obtain ⟨t, handler, disp, post, _⟩ := multiLeg_mode1_constructive_framed h
  exact ⟨t, handler, disp, post⟩

/-- The keeper's taken-over leg carries the liquidated side and `rawBasis` of the victim leg. -/
theorem keeperLeg_side_raw (LK : Leg) (M : Market) (key : Pubkey) (slot : UInt64) (side : UInt8)
    (raw nM nI : UInt64) (flag : UInt8) :
    let kl := creditedLeg (keeperSettled LK M key slot) M side raw
    ({ kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := slot, bankruptMark := 0,
               postOracle := flag, lockedMm := nM } : Leg).side = side ∧
    ({ kl with cachedMm := nM, cachedIm := nI, lastRefreshSlot := slot, bankruptMark := 0,
               postOracle := flag, lockedMm := nM } : Leg).rawBasis = raw := by
  simp [creditedLeg, keeperSettled, allocLeg]

/-! ### 4. Non-Vacuity: Concrete Two-Market, Two-Leg Mode 1 Witness (Core `handleLiquidate` + `dispatch`) -/

section TwoLegWitness
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.ConstructiveChainAuto
open LeanSVM.Verify.FrameAuto (slotSize)
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain

def mwSlot : UInt64 := 100
private def mwPid : Pubkey := ⟨10, 0, 0, 0⟩
private def mwDexKey : Pubkey := ⟨1, 0, 0, 0⟩
private def mwM0Key : Pubkey := ⟨2, 0, 0, 0⟩
private def mwPflKey : Pubkey := ⟨3, 0, 0, 0⟩
private def mwLiqTokKey : Pubkey := ⟨4, 0, 0, 0⟩
private def mwMintKey : Pubkey := ⟨5, 0, 0, 0⟩
private def mwVaultKey : Pubkey := ⟨6, 0, 0, 0⟩
private def mwM1Key : Pubkey := ⟨8, 0, 0, 0⟩
private def mwOwnerKey : Pubkey := ⟨9, 0, 0, 0⟩
private def mwKpKey : Pubkey := ⟨11, 0, 0, 0⟩
private def mwKoKey : Pubkey := ⟨12, 0, 0, 0⟩

private def mwDexData : ByteArray :=
  witSparseBytes 136 (
    witU32 Dex.magicOff.toNat MAGIC_DEX ++
    witPubkey Dex.quoteMintOff.toNat mwMintKey ++
    witPubkey Dex.vaultPdaOff.toNat mwVaultKey ++
    witU64 Dex.vaultBalanceOff.toNat 1120 ++
    witU64 Dex.totalCapitalOff.toNat 1100 ++
    witU64 Dex.totalBufferOff.toNat 20)

private def mwMktData (mid : UInt64) : ByteArray :=
  witSparseBytes 464 (
    witU32 Market.magicOff.toNat MAGIC_MARKET ++
    witU64 Market.marketIdOff.toNat mid ++
    witPubkey Market.dexOff.toNat mwDexKey ++
    witU64 Market.markPriceOff.toNat 10000 ++
    witU64 Market.lastOracleSlotOff.toNat mwSlot ++
    witU64 Market.maxStalenessOff.toNat 10 ++
    witU64 Market.imBpsOff.toNat 200 ++
    witU64 Market.mmBpsOff.toNat 100 ++
    witU64 Market.oiLongOff.toNat POS_SCALE ++
    witU64 Market.oiShortOff.toNat POS_SCALE ++
    witU64 Market.rawBasisLongOff.toNat POS_SCALE ++
    witU64 Market.rawBasisShortOff.toNat POS_SCALE ++
    witU64 Market.adlLongOff.toNat ADL_ONE ++
    witU64 Market.adlShortOff.toNat ADL_ONE ++
    witU64 Market.kLongOff.toNat K_SCALE ++
    witU64 Market.kShortOff.toNat K_SCALE ++
    witU64 Market.activeLegsOff.toNat 1 ++
    witU64 Market.minMmOff.toNat 100 ++
    witU64 Market.bufferOff.toNat 10)

/-- Victim: leg 0 (market 1, long, settled, no locked margin) is the target, leg 1 (market 2, short) is a
sibling covered by its own `100` locked margin. Portfolio equity `0 + 100 + 0` is below `totalMm = 200`. -/
private def mwPflData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 2)] ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    witU64 PortfolioHeader.totalLockedMmOff.toNat 100 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwOwnerKey ++
    witU64 PortfolioHeader.capitalOff.toNat 0 ++
    witU64 PortfolioHeader.totalMmOff.toNat 200 ++
    witU64 PortfolioHeader.totalImOff.toNat 400 ++
    [(144 + Leg.activeOff.toNat, 1),
     (144 + Leg.sideOff.toNat, SIDE_LONG),
     (144 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (144 + Leg.marketIdOff.toNat) 1 ++
    witPubkey (144 + Leg.marketOff.toNat) mwM0Key ++
    witU64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (144 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (144 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (144 + Leg.cachedImOff.toNat) 200 ++
    witU64 (144 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    [(248 + Leg.activeOff.toNat, 1),
     (248 + Leg.sideOff.toNat, SIDE_SHORT),
     (248 + Leg.postOracleOff.toNat, 1)] ++
    witU64 (248 + Leg.marketIdOff.toNat) 2 ++
    witPubkey (248 + Leg.marketOff.toNat) mwM1Key ++
    witU64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    witU64 (248 + Leg.entryKOff.toNat) K_SCALE ++
    witU64 (248 + Leg.cachedMmOff.toNat) 100 ++
    witU64 (248 + Leg.cachedImOff.toNat) 200 ++
    witU64 (248 + Leg.lastRefreshSlotOff.toNat) mwSlot ++
    witU64 (248 + Leg.lockedMmOff.toNat) 100)

/-- Keeper portfolio: no legs and `1000` free capital to back the taken-over leg. -/
private def mwKpData : ByteArray :=
  witSparseBytes 976 (
    witU32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    witU64 PortfolioHeader.portfolioIdOff.toNat 2 ++
    witPubkey PortfolioHeader.dexOff.toNat mwDexKey ++
    witPubkey PortfolioHeader.ownerOff.toNat mwKoKey ++
    witU64 PortfolioHeader.capitalOff.toNat 1000)

private def mwDexAcct : ChainAcct := WitnessAuto.mkAcct mwDexKey mwPid 1 mwDexData
private def mwM0Acct : ChainAcct := WitnessAuto.mkAcct mwM0Key mwPid 1 (mwMktData 1)
private def mwM1Acct : ChainAcct := WitnessAuto.mkAcct mwM1Key mwPid 1 (mwMktData 2)
private def mwPflAcct : ChainAcct := WitnessAuto.mkAcct mwPflKey mwPid 1 mwPflData
private def mwKpAcct : ChainAcct := WitnessAuto.mkAcct mwKpKey mwPid 1 mwKpData
private def mwEmptyAcct (k : Pubkey) : ChainAcct := WitnessAuto.mkAcct k splTokenProgId 1 ByteArray.empty

abbrev mwMetas : List TxAccMeta :=
  [⟨mwDexKey, true⟩, ⟨mwM0Key, true⟩, ⟨mwPflKey, true⟩, ⟨mwLiqTokKey, true⟩, ⟨mwMintKey, false⟩,
   ⟨mwVaultKey, true⟩, ⟨splTokenProgId, false⟩, ⟨mwKpKey, true⟩, ⟨mwKoKey, false⟩, ⟨mwM1Key, false⟩]

def mwChain : Chain :=
  WitnessAuto.mkChain mwSlot
    [mwDexAcct, mwM0Acct, mwPflAcct, mwEmptyAcct mwLiqTokKey, mwEmptyAcct mwMintKey,
     mwEmptyAcct mwVaultKey, mwEmptyAcct splTokenProgId, mwKpAcct, mwEmptyAcct mwKoKey, mwM1Acct]

private theorem mwDex_size : mwDexData.size = Dex.size.toNat := by
  simp [mwDexData, witSparseBytes_size, Dex.size]
private theorem mwMkt_size (mid : UInt64) : (mwMktData mid).size = Market.size.toNat := by
  simp [mwMktData, witSparseBytes_size, Market.size]
private theorem mwPfl_size : mwPflData.size = portfolioLayout.totalSize.toNat :=
  (witSparseBytes_size 976 _).trans rfl
private theorem mwKp_size : mwKpData.size = portfolioLayout.totalSize.toNat :=
  (witSparseBytes_size 976 _).trans rfl

theorem mwSetup : LocalTxSetup mwChain mwMetas [mwKoKey] liqMode1Ix mwPid :=
  mkChain_localTxSetup (fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Nat.le_trans (Nat.le_of_eq mwDex_size) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq (mwMkt_size 1)) (by decide)
    · exact Nat.le_trans (Nat.le_of_eq mwPfl_size) (by decide)
    · decide
    · decide
    · decide
    · decide
    · exact Nat.le_trans (Nat.le_of_eq mwKp_size) (by decide)
    · decide
    · exact Nat.le_trans (Nat.le_of_eq (mwMkt_size 2)) (by decide))
    (by decide) (by decide) (by decide)

attribute [local irreducible] serializeTx

/-- A dirty-slot data footprint avoids the program-id bytes. -/
theorem dirty_disj_progId {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n}
    (hnd : b.nonDup i = true) {dirty : List Nat} {x : Ptr} (hx : inSpan b.progIdPtr 32 x) :
    ¬ b.inDirtyDataSlots dirty x :=
  bundle_dirty_disj_progId b hnd hx

/-- A field inside the 88-byte header of a slot avoids every dirty-slot data footprint. -/
theorem dirty_disj_slotField {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {k : Fin n}
    (hnd : b.nonDup k = true) {dirty : List Nat} {off w : UInt64} (hw : off.toNat + w.toNat ≤ 88)
    {x : Ptr} (hx : inSpan (b.slotPtr k.val + off) w x) : ¬ b.inDirtyDataSlots dirty x :=
  bundle_dirty_disj_slotField b hnd hw hx

/-- The data bytes of a non-dirty slot avoid every dirty-slot data footprint. -/
theorem dirty_disj_data {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n) {k : Fin n}
    (hnd : b.nonDup k = true) {dirty : List Nat} (hk : k.val ∉ dirty) {w : UInt64}
    (hw : w.toNat ≤ (b.acct k).data.size) {x : Ptr} (hx : inSpan (b.dataPtr k.val) w x) :
    ¬ b.inDirtyDataSlots dirty x :=
  bundle_dirty_disj_data b hnd hk hw hx

/-- Shared Mode-1 two-leg witness core bundling all 10-account serialization, clock, frame,
coherence, sibling-market, and guard proofs reused across concrete Mode-1 witnesses. -/
structure TwoLegMode1Core {c : Chain} {metas : List TxAccMeta} {koKey pid : Pubkey}
    (S : LocalTxSetup c metas [koKey] liqMode1Ix pid) (hml : metas.length = 10)
    (slot : UInt64) (D : Dex) (M0 M1 : Market) (H HK : PortfolioHeader) (L0 L1 : Leg) where
  clk : SvmState
  qf : TypedTradeWire3.QuadFrame (S.slots.dataPtr 0) (S.slots.dataPtr 1)
    (S.slots.dataPtr 2) (S.slots.dataPtr 7)
  clock : Core.Kernels.getClockSlot S.slots.sPre = .ok slot clk
  spClk : clk.stackSp = STACK_MEM_HI - 40
  ctx : Ctx clk clk (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
    (legPtrAt (S.slots.dataPtr 2) 0) D M0 H L0
  kctx : Ctx clk clk (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 7)
    (legPtrAt (S.slots.dataPtr 7) 0) D M0 HK zeroLeg
  leg1Eq : Leg.read clk (legPtrAt (S.slots.dataPtr 2) 1) = L1
  legZ : ∀ j : UInt64, j.toNat < 8 → 2 ≤ j.toNat →
    Leg.read clk (legPtrAt (S.slots.dataPtr 2) j) = zeroLeg
  legsK : ∀ j : UInt64, j.toNat < 8 → Leg.read clk (legPtrAt (S.slots.dataPtr 7) j) = zeroLeg
  unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO S.slots.sPre =
    .ok (S.slots.slotPtr 0, S.slots.slotPtr 1, S.slots.slotPtr 2, S.slots.slotPtr 3,
      S.slots.slotPtr 4, S.slots.slotPtr 5, S.slots.slotPtr 6, ixSlice S.slots, S.slots.progIdPtr)
      S.slots.sPre
  num : Input.numAccounts ACC_MEM_LO S.slots.sPre = .ok 10 S.slots.sPre
  mode : loadOptU8 (ixSlice S.slots).ptr (ixSlice S.slots).len 1 S.slots.sPre = .ok 1 S.slots.sPre
  qty : loadOptU64 (ixSlice S.slots).ptr (ixSlice S.slots).len 2 S.slots.sPre = .ok 0 S.slots.sPre
  checks : TypedLiqMode1.checkDMP (S.slots.slotPtr 0) (S.slots.slotPtr 1)
    (S.slots.slotPtr 2) S.slots.progIdPtr S.slots.sPre = .ok () S.slots.sPre
  marketDex : Market.require_dex (S.slots.dataPtr 1) (AccountView.keyPtr (S.slots.slotPtr 0))
    PErr.dexMismatch S.slots.sPre = .ok () S.slots.sPre
  victimDex : PortfolioHeader.require_dex (S.slots.dataPtr 2)
    (AccountView.keyPtr (S.slots.slotPtr 0)) PErr.dexMismatch S.slots.sPre = .ok () S.slots.sPre
  vaultMint : checkDexVaultAndMint (S.slots.dataPtr 0) (S.slots.slotPtr 4) (S.slots.slotPtr 5)
    (S.slots.slotPtr 6) S.slots.sPre = .ok () S.slots.sPre
  distinct : requireKeyNe (AccountView.keyPtr (S.slots.slotPtr 3))
    (AccountView.keyPtr (S.slots.slotPtr 5)) PErr.aliasedAccounts S.slots.sPre = .ok () S.slots.sPre
  statusRead : Market.get_status (S.slots.dataPtr 1) S.slots.sPre = .ok STATUS_ACTIVE S.slots.sPre
  oracle : checkOracleFresh (S.slots.dataPtr 1) slot clk = .ok () clk
  scan : findLegLoop (S.slots.dataPtr 2) M0.marketId 0 clk = .ok 0 clk
  marketKey : Leg.require_market (legPtrAt (S.slots.dataPtr 2) 0)
    (AccountView.keyPtr (S.slots.slotPtr 1)) PErr.marketMismatch clk = .ok () clk
  guards : ∀ u, MemStackOr clk u (Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1)
      (S.slots.dataPtr 2) (legPtrAt (S.slots.dataPtr 2) 0)) →
    AccountView.nextCursor (S.slots.slotPtr 6) u = .ok (S.slots.slotPtr 7) u ∧
    AccountView.nextCursor (S.slots.slotPtr 7) u = .ok (S.slots.slotPtr 8) u ∧
    (if (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) > 0
      then AccountView.nextCursor (S.slots.slotPtr 8) else pure 0) u = .ok (S.slots.slotPtr 9) u ∧
    TypedLiqMode1.TakerGuards (S.slots.slotPtr 0) (S.slots.slotPtr 2) (S.slots.slotPtr 7)
      (S.slots.slotPtr 8) S.slots.progIdPtr u
  pubkeys : ∀ u, MemStackOr clk u (TypedTradeWire3.QuadWall (S.slots.dataPtr 0)
      (S.slots.dataPtr 1) (S.slots.dataPtr 2) (S.slots.dataPtr 7)) →
    readPubkey u (AccountView.ownerPtr (S.slots.slotPtr 1)) = readPubkey u S.slots.progIdPtr ∧
    u.readU64 (S.slots.slotPtr 1 + ABI.accDataLenOffset) = Market.size ∧
    readPubkey u (AccountView.keyPtr (S.slots.slotPtr 1)) = L0.market
  nonzero : S.slots.slotPtr 1 ≠ 0
  keyValid : SpanValid (AccountView.keyPtr (S.slots.slotPtr 1)) 32
  keyDisj : spansDisjoint (AccountView.keyPtr (S.slots.slotPtr 1)) 32 (S.slots.dataPtr 7) PflOff.size
  mktHdr : ∀ x, (inSpan (AccountView.keyPtr (S.slots.slotPtr 1)) 32 x ∨
      inSpan (AccountView.ownerPtr (S.slots.slotPtr 1)) 32 x ∨
      inSpan (S.slots.slotPtr 1 + ABI.accDataLenOffset) 8 x ∨
      inSpan S.slots.progIdPtr 32 x) →
    ¬ Op17Wall (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2)
      (legPtrAt (S.slots.dataPtr 2) 0) x
  mktHdrValid : SpanValid (AccountView.keyPtr (S.slots.slotPtr 1)) 32 ∧
    SpanValid (AccountView.ownerPtr (S.slots.slotPtr 1)) 32 ∧
    SpanValid (S.slots.slotPtr 1 + ABI.accDataLenOffset) 8 ∧
    SpanValid S.slots.progIdPtr 32
  coherent : PortfolioMarginCoherent clk (S.slots.dataPtr 2)
  equityBreach : portfolioEquityNat clk (S.slots.dataPtr 2) < portfolioMmNat clk (S.slots.dataPtr 2)
  cnt : activeLegCount clk (S.slots.dataPtr 2) = 2
  siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
    let lj := Leg.read clk (legPtrAt (S.slots.dataPtr 2) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (S.slots.dataPtr 0) (S.slots.dataPtr 1) (S.slots.dataPtr 2) (S.slots.slotPtr 1)
      S.slots.progIdPtr slot (S.slots.slotPtr 9)
      (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) 0 j clk
  hkLegs : ∀ j : UInt64, j.toNat < 8 → (Leg.read clk (legPtrAt (S.slots.dataPtr 7) j)).active = 0 ∨
    (Leg.read clk (legPtrAt (S.slots.dataPtr 7) j)).side = SIDE_FLAT
  parse : Input.parseIxOnly ACC_MEM_LO S.slots.sPre =
    .ok (10, S.slots.slotPtr 0, ixSlice S.slots, S.slots.progIdPtr) S.slots.sPre
  ixLen : 1 ≤ (ixSlice S.slots).len.toNat
  opcode : S.slots.sPre.readU8 (ixSlice S.slots).ptr = 12

/-- Construct `TwoLegMode1Core` once for any 10-account two-leg Mode-1 fixture. -/
noncomputable def mkTwoLegMode1Core {c : Chain} {metas : List TxAccMeta} {koKey pid : Pubkey}
    (S : LocalTxSetup c metas [koKey] liqMode1Ix pid) (hml : metas.length = 10)
    (hSlot : c.slot = slot)
    {D : Dex} {M0 M1 : Market} {H HK : PortfolioHeader} {L0 L1 : Leg}
    {dexAcct m0Acct pflAcct kpAcct m1Acct : ChainAcct}
    (hd : c.accts (S.slots.key ⟨0, by omega⟩) = some dexAcct)
    (hm : c.accts (S.slots.key ⟨1, by omega⟩) = some m0Acct)
    (hf : c.accts (S.slots.key ⟨2, by omega⟩) = some pflAcct)
    (hkp : c.accts (S.slots.key ⟨7, by omega⟩) = some kpAcct)
    (hm1 : c.accts (S.slots.key ⟨9, by omega⟩) = some m1Acct)
    (hKoKey : S.slots.key ⟨8, by omega⟩ = koKey)
    (hWr : ∀ j : Fin metas.length, j.val ∈ [0, 1, 2, 3, 5, 7] →
      (metas[j.val]'j.isLt).isWritable = true)
    (hOwn : dexAcct.owner = pid ∧ m0Acct.owner = pid ∧ pflAcct.owner = pid ∧
      kpAcct.owner = pid ∧ m1Acct.owner = pid)
    (hSz : dexAcct.data.size = Dex.size.toNat ∧ m0Acct.data.size = Market.size.toNat ∧
      pflAcct.data.size = portfolioLayout.totalSize.toNat ∧
      kpAcct.data.size = portfolioLayout.totalSize.toNat ∧
      m1Acct.data.size = Market.size.toNat)
    (hRdD : Dex.readBytes dexAcct.data = D)
    (hRdM0 : Market.readBytes m0Acct.data = M0)
    (hRdM1 : Market.readBytes m1Acct.data = M1)
    (hRdH : PortfolioHeader.readBytes pflAcct.data = H)
    (hRdHK : PortfolioHeader.readBytes kpAcct.data = HK)
    (hRdL0 : portfolioLayout.readSlotBytes pflAcct.data 0 = L0)
    (hRdL1 : portfolioLayout.readSlotBytes pflAcct.data 1 = L1)
    (hRdLZ : ∀ j : Nat, j < 8 → 2 ≤ j → portfolioLayout.readSlotBytes pflAcct.data j = zeroLeg)
    (hRdKZ : ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes kpAcct.data j = zeroLeg)
    (hMagic : byteArrayReadU32 dexAcct.data 0 = MAGIC_DEX ∧
      byteArrayReadU32 m0Acct.data 0 = MAGIC_MARKET ∧
      byteArrayReadU32 pflAcct.data 0 = MAGIC_PORTFOLIO ∧
      byteArrayReadU32 kpAcct.data 0 = MAGIC_PORTFOLIO)
    (hVault : D.quoteMint = S.slots.key ⟨4, by omega⟩ ∧ D.vaultPda = S.slots.key ⟨5, by omega⟩ ∧
      S.slots.key ⟨6, by omega⟩ = splTokenProgId ∧
      (S.slots.acct ⟨4, by omega⟩).owner = S.slots.key ⟨6, by omega⟩ ∧
      (S.slots.acct ⟨5, by omega⟩).owner = S.slots.key ⟨6, by omega⟩)
    (hLinks : M0.dex = S.slots.key ⟨0, by omega⟩ ∧ H.dex = S.slots.key ⟨0, by omega⟩ ∧
      HK.dex = S.slots.key ⟨0, by omega⟩ ∧ HK.owner = S.slots.key ⟨8, by omega⟩ ∧
      L0.market = S.slots.key ⟨1, by omega⟩ ∧ L1.market = S.slots.key ⟨9, by omega⟩)
    (hM0Facts : M0.status = STATUS_ACTIVE ∧ M0.lastOracleSlot.toNat ≤ slot.toNat ∧
      slot.toNat - M0.lastOracleSlot.toNat ≤ M0.maxStaleness.toNat ∧
      L0.active ≠ 0 ∧ L0.marketId = M0.marketId)
    (hCohFacts : H.totalLockedMm.toNat = L0.lockedMm.toNat + L1.lockedMm.toNat ∧
      H.totalMm.toNat = L0.cachedMm.toNat + L1.cachedMm.toNat ∧
      H.totalIm.toNat = L0.cachedIm.toNat + L1.cachedIm.toNat ∧
      ¬ (L0.active = 0 ∨ L0.side = SIDE_FLAT ∨ L0.rawBasis = 0) ∧
      ¬ (L1.active = 0 ∨ L1.side = SIDE_FLAT ∨ L1.rawBasis = 0) ∧
      H.capital.toNat + H.totalLockedMm.toNat + L0.posPnl.toNat + L1.posPnl.toNat <
        H.totalMm.toNat ∧
      legIsOpen L0 = true ∧ legIsOpen L1 = true)
    (hSibFacts : L1.side ≠ SIDE_FLAT ∧
      M1.magic = MAGIC_MARKET ∧ L1.bankruptMark = 0 ∧
      (if slot ≥ M1.lastOracleSlot then slot - M1.lastOracleSlot else 0) ≤ M1.maxStaleness ∧
      L1.lastRefreshSlot = slot ∧
      L1.entryK = TypedGeneralLiveness.kSideOf L1 M1 ∧
      L1.postOracle = (if M1.lastOracleSlot == slot then 1 else 0) ∧ 0 < L1.rawBasis.toNat ∧
      L1.cachedMm.toNat = newMarginNat L1 M1 M1.mmBps ∧
      L1.cachedIm.toNat = newMarginNat L1 M1 M1.imBps ∧
      SyncFits L1 M1 H) :
    TwoLegMode1Core S hml slot D M0 M1 H HK L0 L1 := by
  let b := S.slots
  let b7 : TxSlotBundle c metas [koKey] liqMode1Ix pid 7 :=
    mkCanonBundle (k := 7) S.bounds (by omega)
  have nd : ∀ j : Fin metas.length, b.nonDup j = true := fun j => S.nonDup j
  have nd7 : ∀ j : Fin 7, b7.nonDup j = true := fun j => by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c _ [koKey] S.keys j.val (by omega)
  have ad := slot_acct b (i := ⟨0, by omega⟩) hd
  have am := slot_acct b (i := ⟨1, by omega⟩) hm
  have af := slot_acct b (i := ⟨2, by omega⟩) hf
  have ak := slot_acct b (i := ⟨7, by omega⟩) hkp
  have am1 := slot_acct b (i := ⟨9, by omega⟩) hm1
  have ds : Dex.size.toNat ≤ (b.acct ⟨0, by omega⟩).data.size := by
    rw [ad, hSz.1]
    exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.acct ⟨1, by omega⟩).data.size := by
    rw [am, hSz.2.1]
    exact Nat.le_refl _
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨2, by omega⟩).data.size := by
    rw [af, hSz.2.2.1]
    exact Nat.le_refl _
  have ks : portfolioLayout.totalSize.toNat ≤ (b.acct ⟨7, by omega⟩).data.size := by
    rw [ak, hSz.2.2.2.1]
    exact Nat.le_refl _
  have ms1 : Market.size.toNat ≤ (b.acct ⟨9, by omega⟩).data.size := by
    rw [am1, hSz.2.2.2.2]
    exact Nat.le_refl _
  have fs' : PflOff.size.toNat ≤ (b.acct ⟨7, by omega⟩).data.size := portfolioLayout_totalSize ▸ ks
  have fs2 : PflOff.size.toNat ≤ (b.acct ⟨2, by omega⟩).data.size := portfolioLayout_totalSize ▸ fs
  have hd7 : c.accts (b7.key 0) = some dexAcct := hd
  have hm7 : c.accts (b7.key 1) = some m0Acct := hm
  have hf7 : c.accts (b7.key 2) = some pflAcct := hf
  have ds7 : Dex.size.toNat ≤ (b7.acct 0).data.size := by
    rw [slot_acct b7 (i := 0) hd7, hSz.1]
    exact Nat.le_refl _
  have ms7 : Market.size.toNat ≤ (b7.acct 1).data.size := by
    rw [slot_acct b7 (i := 1) hm7, hSz.2.1]
    exact Nat.le_refl _
  have fs7 : portfolioLayout.totalSize.toNat ≤ (b7.acct 2).data.size := by
    rw [slot_acct b7 (i := 2) hf7, hSz.2.2.1]
    exact Nat.le_refl _
  have pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) := mode0_bundle_frame b7 nd7 ds7 ms7 fs7
  have facts (j : Fin metas.length) := S.facts j.val j.isLt
  have pfK : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) :=
    ⟨pf.vd, pf.vm, (facts ⟨7, by omega⟩).spanValid fs', pf.dm,
      b.lift_disj_data (i := ⟨0, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
        (nd ⟨0, by omega⟩) (nd ⟨7, by omega⟩) ds fs',
      b.lift_disj_data (i := ⟨1, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
        (nd ⟨1, by omega⟩) (nd ⟨7, by omega⟩) ms fs'⟩
  have qf : TypedTradeWire3.QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) :=
    ⟨pf, pfK, b.lift_disj_data (i := ⟨2, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
      (nd ⟨2, by omega⟩) (nd ⟨7, by omega⟩) fs2 fs'⟩
  have rd : Dex.read b.sPre (b.dataPtr 0) = D :=
    (show Dex.read b.sPre (b.dataPtr 0) = Dex.readBytes (b.acct ⟨0, by omega⟩).data from
      (facts ⟨0, by omega⟩).readStruct (svm_codec Dex) ds).trans (ad.symm ▸ hRdD)
  have rm : Market.read b.sPre (b.dataPtr 1) = M0 :=
    (show Market.read b.sPre (b.dataPtr 1) = Market.readBytes (b.acct ⟨1, by omega⟩).data from
      (facts ⟨1, by omega⟩).readStruct (svm_codec Market) ms).trans (am.symm ▸ hRdM0)
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = H :=
    (show PortfolioHeader.read b.sPre (b.dataPtr 2) =
      PortfolioHeader.readBytes (b.acct ⟨2, by omega⟩).data from
      (facts ⟨2, by omega⟩).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans
      (af.symm ▸ hRdH)
  have rk : PortfolioHeader.read b.sPre (b.dataPtr 7) = HK :=
    (show PortfolioHeader.read b.sPre (b.dataPtr 7) =
      PortfolioHeader.readBytes (b.acct ⟨7, by omega⟩).data from
      (facts ⟨7, by omega⟩).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) ks)).trans
      (ak.symm ▸ hRdHK)
  have rm1 : Market.read b.sPre (b.dataPtr 9) = M1 :=
    (show Market.read b.sPre (b.dataPtr 9) = Market.readBytes (b.acct ⟨9, by omega⟩).data from
      (facts ⟨9, by omega⟩).readStruct (svm_codec Market) ms1).trans (am1.symm ▸ hRdM1)
  have legPre (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes pflAcct.data j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
        portfolioLayout.elem b (nd ⟨2, by omega⟩) fs (by decide) hj
  have legPreK (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 7) j) =
      portfolioLayout.readSlotBytes kpAcct.data j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, ak] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout)
        portfolioLayout.elem b (nd ⟨7, by omega⟩) ks (by decide) hj
  let clkRes := clock_sample b
  let clk := Classical.choose clkRes
  have hClkAll := Classical.choose_spec clkRes
  have clock : Core.Kernels.getClockSlot b.sPre = .ok slot clk := hSlot ▸ hClkAll.1
  have clockFrame : MemStackOr b.sPre clk (fun _ => False) := hClkAll.2.1
  have spClk : clk.stackSp = STACK_MEM_HI - 40 := hClkAll.2.2
  have legs (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes pflAcct.data j.toNat :=
    (leg_read_of_frame pf.vp hj clockFrame).trans (legPre j hj)
  have legsK (j : UInt64) (hj : j.toNat < 8) : Leg.read clk (legPtrAt (b.dataPtr 7) j) = zeroLeg :=
    ((leg_read_of_frame pfK.vp hj clockFrame).trans (legPreK j hj)).trans (hRdKZ j.toNat hj)
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) D M0 H L0 :=
    let c0 : Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
        (legPtrAt (b.dataPtr 2) 0) D M0 H L0 :=
      ⟨rd, rm, rh, (legPre 0 (by decide)).trans hRdL0, MemStackOr.refl _ _⟩
    let c1 := c0.stackOnly (pf.leg (by decide)) clockFrame
    ⟨c1.rd, c1.rm, c1.rh, c1.rl, MemStackOr.refl clk _⟩
  have kctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7)
      (legPtrAt (b.dataPtr 7) 0) D M0 HK zeroLeg :=
    let c0 : Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7)
        (legPtrAt (b.dataPtr 7) 0) D M0 HK zeroLeg :=
      ⟨rd, rm, rk, (legPreK 0 (by decide)).trans (hRdKZ 0 (by decide)), MemStackOr.refl _ _⟩
    let c1 := c0.stackOnly (pfK.leg (by decide)) clockFrame
    ⟨c1.rd, c1.rm, c1.rh, c1.rl, MemStackOr.refl clk _⟩
  have leg0Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 0) = L0 := ctx.rl
  have leg1Eq : Leg.read clk (legPtrAt (b.dataPtr 2) 1) = L1 := (legs 1 (by decide)).trans hRdL1
  have legZ (j : UInt64) (hj : j.toNat < 8) (h2 : 2 ≤ j.toNat) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = zeroLeg :=
    (legs j hj).trans (hRdLZ j.toNat hj h2)
  have hSz9 : (b.acct ⟨9, by omega⟩).data.size = Market.size.toNat :=
    (congrArg (fun a => a.data.size) am1).trans hSz.2.2.2.2
  have spM1 : SpanValid (b.dataPtr 9) Market.size := (facts ⟨9, by omega⟩).dataSpan.mono (by
    change Market.size.toNat ≤ (UInt64.ofNat (b.acct ⟨9, by omega⟩).data.size).toNat
    rw [hSz9, show Market.size.toNat = 464 from rfl]
    decide)
  have mkt1Clk : Market.read clk (b.dataPtr 9) = M1 :=
    (Market.read_eq_of_memStackOr spM1 clockFrame (by simp)).trans rm1
  have wr (j : Fin metas.length) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) :
      metaIsWritable metas (b.key j) = true :=
    ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen) (hWr j hj)
  have wr7 : ∀ j : Fin 7, j.val < 3 → metaIsWritable metas (b7.key j) = true := fun j hj =>
    ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b7.hLen)
      (hWr ⟨j.val, by omega⟩ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega))
  have key (j : Fin metas.length) := b.lift_read_keyPtr (i := j) (nd j)
  have hchecks7 := mode0_bundle_checks b7 nd7 wr7 hd7 hm7 hf7
    ⟨hOwn.1, hOwn.2.1, hOwn.2.2.1⟩ ⟨hSz.1, hSz.2.1, hSz.2.2.1⟩
    ⟨hMagic.1, hMagic.2.1, hMagic.2.2.1⟩
  have hvault7 := mode0_bundle_vault b7 nd7 rd hVault.1 hVault.2.1 hVault.2.2.1
    hVault.2.2.2.1 hVault.2.2.2.2
  have wallSlots : ∀ x, TypedTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (b.dataPtr 7) x → b.inDirtyDataSlots [0, 1, 2, 7] x := by
    intro x hx
    have mk (j : Fin metas.length) (hj : j.val ∈ [0, 1, 2, 7]) {w : UInt64}
        (hw : w.toNat ≤ (b.acct j).data.size) (hin : inSpan (b.dataPtr j.val) w x) :
        b.inDirtyDataSlots [0, 1, 2, 7] x :=
      ⟨j, hj, nd j, hin.1,
        Nat.lt_of_lt_of_le hin.2 (Nat.add_le_add_left (Nat.le_trans hw (Nat.le_add_right ..)) _)⟩
    rcases hx with hx | hx | hx | hx
    · exact mk ⟨0, by omega⟩ (by simp) ds hx
    · exact mk ⟨1, by omega⟩ (by simp) ms hx
    · exact mk ⟨2, by omega⟩ (by simp) fs2 hx
    · exact mk ⟨7, by omega⟩ (by simp) fs' hx
  have wall012 : ∀ {x}, Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
      (legPtrAt (b.dataPtr 2) 0) x → b.inDirtyDataSlots [0, 1, 2] x :=
    fun hx => op17Wall_sub_dirty012 b (by omega) (nd ⟨0, by omega⟩) (nd ⟨1, by omega⟩)
      (nd ⟨2, by omega⟩) pf ds ms fs hx
  have lift {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0) (b.dataPtr 1)
      (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :
      MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame (hu.weaken fun _ hx => wall012 hx)
  have hdrI (j : Fin metas.length) {u : SvmState} (hu : MemStackOr clk u (Op17Wall (b.dataPtr 0)
      (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :=
    b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots (lift hu) (nd j))
  have hcoh : PortfolioMarginCoherent clk (b.dataPtr 2) :=
    portfolioMarginCoherent_two ctx.rh leg0Eq leg1Eq legZ hCohFacts.1 hCohFacts.2.1 hCohFacts.2.2.1
      hCohFacts.2.2.2.1 hCohFacts.2.2.2.2.1
  have hbreach : portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) := by
    unfold portfolioEquityNat portfolioMmNat sumPosPnl Specs.legSum
    rw [ctx.rh, legSum_two leg0Eq leg1Eq legZ (fun L => L.posPnl.toNat)]
    have hz : zeroLeg.posPnl.toNat = 0 := rfl
    have := hCohFacts.2.2.2.2.2.1
    omega
  have hcnt : activeLegCount clk (b.dataPtr 2) = 2 := by
    unfold activeLegCount
    rw [legSum_two leg0Eq leg1Eq legZ (fun L => if legIsOpen L then 1 else 0)]
    have hz : legIsOpen zeroLeg = false := rfl
    rw [hCohFacts.2.2.2.2.2.2.1, hCohFacts.2.2.2.2.2.2.2, hz]
    decide
  have hKeyNe91 : b.key ⟨9, by omega⟩ ≠ b.key ⟨1, by omega⟩ :=
    b.key_ne (i := ⟨9, by omega⟩) (j := ⟨1, by omega⟩) (by simp) (nd ⟨9, by omega⟩) (nd ⟨1, by omega⟩)
  have hsib := twoLeg_siblingMarketAt b nd facts ⟨9, by omega⟩ (by simp) (by omega) (slot := slot)
    pf clockFrame wall012 ctx.rd ctx.rh leg1Eq legZ mkt1Clk ms1 hSz9 (am1.symm ▸ hOwn.2.2.2.2)
    hLinks.2.2.2.2.2 hKeyNe91 hSibFacts.1 hSibFacts.2.1 hSibFacts.2.2.1
    hSibFacts.2.2.2.1 hSibFacts.2.2.2.2.1 hSibFacts.2.2.2.2.2.1
    hSibFacts.2.2.2.2.2.2.1 hSibFacts.2.2.2.2.2.2.2.1 hSibFacts.2.2.2.2.2.2.2.2.1
    hSibFacts.2.2.2.2.2.2.2.2.2.1 hSibFacts.2.2.2.2.2.2.2.2.2.2
  have hNum : b.sPre.readU64 ACC_MEM_LO = 10 := by
    have h0 := b.validInput.numAccsEq
    have hlen : b.specs.length = 10 := by
      simp only [TxSlotBundle.specs, txAccSpecs_length, hml]
    rw [hlen] at h0
    exact h0
  have hOp : b.sPre.readU8 (ixSlice b).ptr = 12 := by
    have hb0 := readIxByte b 0 (by decide)
    have hr0 : byteArrayRead liqMode1Ix 0 = 12 := rfl
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hr0] at hb0
    exact hb0
  have keySpan : FrameAuto.WithinSlot b ⟨1, by omega⟩ (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    FrameAuto.slot_subspan (off := 8) (nd ⟨1, by omega⟩) (by
      change 40 ≤ 88 + (b.acct ⟨1, by omega⟩).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  have takerSpan : FrameAuto.WithinSlot b ⟨7, by omega⟩ (b.dataPtr 7) PflOff.size :=
    FrameAuto.slot_data_span (nd ⟨7, by omega⟩) (Nat.le_trans fs' (Nat.le_add_right _ _))
  have disj7 : ∀ x, inSpan (b.dataPtr 7) PflOff.size x →
      ¬ Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0) x :=
    fun x hx hw => dirty_disj_data b (nd ⟨7, by omega⟩) (dirty := [0, 1, 2]) (by simp) fs' hx
      (wall012 hw)
  have hSpecs : 10 ≤ b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    omega
  exact {
    clk := clk, qf := qf, clock := clock, spClk := spClk, ctx := ctx, kctx := kctx
    leg1Eq := leg1Eq, legZ := legZ, legsK := legsK
    unpack := bind_step (fwd_unpack7 b PErr.aliasedAccounts (by omega)
      (fun j hj => nd ⟨j, by omega⟩)).run rfl
    num := congrArg (fun x => SvmStep.ok x b.sPre) hNum
    mode := congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    qty := congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    checks := hchecks7
    marketDex := (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans (hLinks.1.trans (key ⟨0, by omega⟩).symm), rfl⟩
    victimDex := (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans (hLinks.2.1.trans (key ⟨0, by omega⟩).symm), rfl⟩
    vaultMint := hvault7
    distinct := (requireKeyNe_ok_iff ..).mpr
      ⟨fun eq => b.key_ne (i := ⟨3, by omega⟩) (j := ⟨5, by omega⟩) (by simp)
        (nd ⟨3, by omega⟩) (nd ⟨5, by omega⟩)
        ((key ⟨3, by omega⟩).symm.trans (eq.trans (key ⟨5, by omega⟩))), rfl⟩
    statusRead := hM0Facts.1 ▸ fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))
    oracle := by
      unfold checkOracleFresh
      refine bind_step (fieldRun Market.lastOracleSlot ctx.rm)
        (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard ?_))
      have hge : slot ≥ M0.lastOracleSlot := UInt64.le_iff_toNat_le.mpr hM0Facts.2.1
      rw [ite_eq_left hge, decide_eq_true_eq, UInt64.le_iff_toNat_le,
        UInt64.toNat_sub_of_le _ _ hge]
      exact hM0Facts.2.2.1
    scan := find_leg_from_slots (by decide : (0 : UInt64).toNat < 8) legs
      (fun j hj => absurd hj (Nat.not_lt_zero j))
      ⟨by
        simp only [show (0 : UInt64).toNat = 0 from rfl, hRdL0]
        exact hM0Facts.2.2.2.1,
       by
        simp only [show (0 : UInt64).toNat = 0 from rfl, hRdL0]
        exact hM0Facts.2.2.2.2⟩
    marketKey := (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market ctx.rl).trans
        (hLinks.2.2.2.2.1.trans ((hdrI ⟨1, by omega⟩ (MemStackOr.refl clk _)).1).symm), rfl⟩
    guards := fun t hW => by
      have w0 : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2]) := lift hW
      have hu (j : Fin metas.length) := b.hdr_unchanged_of_inDirtyDataSlots w0 (nd j)
      have info (j : Fin metas.length) := b.slot_hdr_info_of_unchanged (nd j) (hu j)
      have hv88 (j : Fin metas.length) : SpanValid (b.slotPtr j.val) 88 := by
        have hI := b.slot_info (nd j)
        have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        have h88 : (88 : UInt64).toNat = 88 := rfl
        exact ⟨by omega, by omega⟩
      have hdN (j : Fin metas.length) (hj : j.val < b.specs.length) :
          ∀ x, inSpan (nthCursorAt ACC_MEM_LO b.specs j.val)
            (accHeaderSize (b.specs[j.val]'hj)) x → ¬ b.inDirtyDataSlots [0, 1, 2] x := by
        have hs : accHeaderSize (b.specs[j.val]'hj) = 88 := by
          have hndj : (b.specs[j.val]'hj).isDup = false := b.hNonDup j (nd j)
          simp only [accHeaderSize, hndj, Bool.false_eq_true, ↓reduceIte]
        intro x hx
        rw [hs] at hx
        exact hdr_disj_dirty b (nd j) [0, 1, 2] x hx
      have c6 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 6) (by omega)
        (hdN ⟨6, by omega⟩ (by omega))
      have c7 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 7) (by omega)
        (hdN ⟨7, by omega⟩ (by omega))
      have c8 := MemStackOr.validInput_cursor_readback b.validInput w0 (idx := 8) (by omega)
        (hdN ⟨8, by omega⟩ (by omega))
      have hrT : PortfolioHeader.read t (b.dataPtr 7) = HK :=
        (Percolator.Verify.TypedLiqId.pfl_read_frame pfK hW disj7).1.trans kctx.rh
      have prog7 := bundle_progId_stable b w0 (nd ⟨7, by omega⟩)
      have inf7 := info ⟨7, by omega⟩
      rw [ak] at inf7
      have un7 := (b.slot_unchanged_of_memStackOr
        (w0.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (nd ⟨7, by omega⟩) (by simp)).2
      have mag7 : t.readU32 (AccountView.dataPtr (b.slotPtr 7)) = MAGIC_PORTFOLIO := by
        have e := un7.readU32 (off := 0) (b.slot_spanValid (nd ⟨7, by omega⟩)).1 (by
          change 0 + 4 ≤ (UInt64.ofNat (b.acct ⟨7, by omega⟩).data.size).toNat
          rw [ak, hSz.2.2.2.1, show portfolioLayout.totalSize.toNat = 976 from rfl]
          decide)
        have m0 := (facts ⟨7, by omega⟩).readU32 0
          (Nat.le_trans (by decide : (0 : UInt64).toNat + 4 ≤ portfolioLayout.totalSize.toNat) ks)
        have hmag7 : byteArrayReadU32 (b.acct ⟨7, by omega⟩).data 0 = MAGIC_PORTFOLIO := by
          rw [ak]
          exact hMagic.2.2.2
        rw [u64_add_0] at e m0
        exact e.symm.trans (m0.trans hmag7)
      have hif : (if (if (10 : UInt64) > 9 then (10 : UInt64) - 9 else 0) > 0
          then AccountView.nextCursor (b.slotPtr 8) else pure 0) =
          AccountView.nextCursor (b.slotPtr 8) := rfl
      refine ⟨c6.1, c7.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hif]
        exact c8.1
      · exact (requireNonDup_ok_iff ..).mpr ⟨c7.2.2.2.1.mpr (b.hNonDup ⟨7, by omega⟩ (nd ⟨7, by omega⟩)), rfl⟩
      · exact (requireNonDup_ok_iff ..).mpr ⟨c8.2.2.2.1.mpr (b.hNonDup ⟨8, by omega⟩ (nd ⟨8, by omega⟩)), rfl⟩
      · refine (requireSigner_ok_iff ..).mpr ⟨?_, rfl⟩
        have e := (hu ⟨8, by omega⟩).readU8 (off := ABI.accIsSignerOffset) (hv88 ⟨8, by omega⟩)
          (by decide)
        exact fun hz => (facts ⟨8, by omega⟩).signer_ne (List.mem_singleton.mpr hKoKey) (e.trans hz)
      · refine (requireWritable_ok_iff ..).mpr ⟨?_, rfl⟩
        have e := (hu ⟨7, by omega⟩).readU8 (off := ABI.accIsWritableOffset) (hv88 ⟨7, by omega⟩)
          (by decide)
        exact fun hz => (facts ⟨7, by omega⟩).writable_ne (wr ⟨7, by omega⟩ (by simp)) (e.trans hz)
      · exact (requireKeyNe_ok_iff ..).mpr
          ⟨fun eq => b.key_ne (i := ⟨2, by omega⟩) (j := ⟨7, by omega⟩) (by simp)
            (nd ⟨2, by omega⟩) (nd ⟨7, by omega⟩)
            ((info ⟨2, by omega⟩).1.symm.trans (eq.trans (info ⟨7, by omega⟩).1)), rfl⟩
      · exact bind_step (fwd_checkOwned _ _ _ _
          (inf7.2.1.trans (hOwn.2.2.2.1.trans prog7.symm))
          (inf7.2.2.1.trans (by rw [hSz.2.2.2.1, portfolioLayout_totalSize, UInt64.ofNat_toNat]))).run
          (fwd_checkMagic _ _ _ _ mag7).run
      · exact (PortfolioHeader.require_dex_ok_iff ..).mpr
          ⟨(congrArg PortfolioHeader.dex hrT).trans
            (hLinks.2.2.1.trans (info ⟨0, by omega⟩).1.symm), rfl⟩
      · exact (PortfolioHeader.require_owner_ok_iff ..).mpr
          ⟨(congrArg PortfolioHeader.owner hrT).trans
            (hLinks.2.2.2.1.trans (info ⟨8, by omega⟩).1.symm), rfl⟩
    pubkeys := fun t hW => by
      have writes : MemStackOr b.sPre t (b.inDirtyDataSlots [0, 1, 2, 7]) :=
        MemStackOr.stack_then clockFrame (hW.weaken fun _ hx => wallSlots _ hx)
      have hdr := b.slot_hdr_info_of_unchanged (nd ⟨1, by omega⟩)
        (b.hdr_unchanged_of_inDirtyDataSlots writes (nd ⟨1, by omega⟩))
      have prog := bundle_progId_stable b writes (nd ⟨1, by omega⟩)
      rw [am] at hdr
      exact ⟨hdr.2.1.trans (hOwn.2.1.trans prog.symm),
        hdr.2.2.1.trans (by rw [hSz.2.1, UInt64.ofNat_toNat]),
        hdr.1.trans hLinks.2.2.2.2.1.symm⟩
    nonzero := fun e => by
      have ha : STACK_MEM_HI.toNat ≤ (b.slotPtr 1).toNat := (facts ⟨1, by omega⟩).above
      have hs0 : (0 : UInt64).toNat < STACK_MEM_HI.toNat := by decide
      rw [e] at ha
      omega
    keyValid := (facts ⟨1, by omega⟩).keySpan
    keyDisj := FrameAuto.slots_disjoint keySpan takerSpan (by simp)
      (nd ⟨1, by omega⟩) (nd ⟨7, by omega⟩)
    mktHdr := fun _ hx hwl => by
      rcases hx with hk1 | ho1 | hl1 | hp
      · exact dirty_disj_slotField b (nd ⟨1, by omega⟩) (dirty := [0, 1, 2])
          (off := ABI.accKeyOffset) (w := 32) (by decide) hk1 (wall012 hwl)
      · exact dirty_disj_slotField b (nd ⟨1, by omega⟩) (dirty := [0, 1, 2])
          (off := ABI.accOwnerOffset) (w := 32) (by decide) ho1 (wall012 hwl)
      · exact dirty_disj_slotField b (nd ⟨1, by omega⟩) (dirty := [0, 1, 2])
          (off := ABI.accDataLenOffset) (w := 8) (by decide) hl1 (wall012 hwl)
      · exact dirty_disj_progId b (nd ⟨0, by omega⟩) (dirty := [0, 1, 2]) hp (wall012 hwl)
    mktHdrValid := ⟨slotHdrSpan b facts ⟨1, by omega⟩ (off := ABI.accKeyOffset) (w := 32) (by decide),
      slotHdrSpan b facts ⟨1, by omega⟩ (off := ABI.accOwnerOffset) (w := 32) (by decide),
      slotHdrSpan b facts ⟨1, by omega⟩ (off := ABI.accDataLenOffset) (w := 8) (by decide),
      ⟨by
        have hds := (S.slots.disj_stack (nd ⟨0, by omega⟩)).1
        have hdp := (S.slots.disj_progId (nd ⟨0, by omega⟩)).1
        omega, (S.slots.disj_progId (nd ⟨0, by omega⟩)).2⟩⟩
    coherent := hcoh, equityBreach := hbreach, cnt := hcnt, siblings := hsib
    hkLegs := fun j hj => by
      rw [legsK j hj]
      exact Or.inl rfl
    parse := by
      have hp := parseIxOnly_ok S.slots
      simpa only [hml, show UInt64.ofNat 10 = 10 from rfl] using hp
    ixLen := S.ixLen.symm ▸ by decide
    opcode := hOp }

private def mwDVal : Dex :=
  { magic := MAGIC_DEX, version := 0, vaultBump := 0, decimals := 0, allowFreeze := 0,
    quoteMint := mwMintKey, vaultPda := mwVaultKey, nextMarketId := 0, nextPortfolioId := 0,
    vaultBalance := 1120, totalCapital := 1100, totalInsurance := 0, totalResidual := 0,
    totalRewards := 0, totalBuffer := 20 }

private def mwMVal (mid : UInt64) : Market :=
  { magic := MAGIC_MARKET, status := STATUS_ACTIVE, maxFrontBps := 0, marketId := mid,
    dex := mwDexKey, oracleAuth := ⟨0, 0, 0, 0⟩, markPrice := 10000, lastOracleSlot := mwSlot,
    windDownSlot := 0, exitWindow := 0, maxStaleness := 10, imBps := 200, mmBps := 100,
    liqFeeBps := 0, tradeFeeBps := 0, maxMoveBps := 0, maxOi := 0, realizedPool := 0,
    insurance := 0, totalPosPnl := 0, totalInsShares := 0, oiLong := POS_SCALE,
    oiShort := POS_SCALE, rawBasisLong := POS_SCALE, rawBasisShort := POS_SCALE,
    adlLong := ADL_ONE, adlShort := ADL_ONE, kLong := K_SCALE, kShort := K_SCALE,
    resolvedNum := 0, resolvedDen := 0, activeLegs := 1, minMm := 100, rewardAccrued := 0,
    rewardRecipient := ⟨0, 0, 0, 0⟩, fundingCfg := 0, premiumEwma := 0, insFronted := 0,
    insuranceAuth := ⟨0, 0, 0, 0⟩, buffer := 10, bufferAuth := ⟨0, 0, 0, 0⟩,
    cumFronted := 0, cumRepaid := 0, cumBadDebtPaid := 0 }

private def mwHVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 2, portfolioId := 1, totalLockedMm := 100,
    dex := mwDexKey, owner := mwOwnerKey, capital := 0, totalMm := 200, totalIm := 400,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def mwHKVal : PortfolioHeader :=
  { magic := MAGIC_PORTFOLIO, legCount := 0, portfolioId := 2, totalLockedMm := 0,
    dex := mwDexKey, owner := mwKoKey, capital := 1000, totalMm := 0, totalIm := 0,
    matcherCtx := ⟨0, 0, 0, 0⟩ }

private def mwL0Val : Leg :=
  { active := 1, side := SIDE_LONG, bankruptMark := 0, postOracle := 1, marketId := 1,
    market := mwM0Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := mwSlot, lockedMm := 0 }

private def mwL1Val : Leg :=
  { active := 1, side := SIDE_SHORT, bankruptMark := 0, postOracle := 1, marketId := 2,
    market := mwM1Key, rawBasis := POS_SCALE, entryK := K_SCALE, posPnl := 0,
    cachedMm := 100, cachedIm := 200, lastRefreshSlot := mwSlot, lockedMm := 100 }

private theorem mwDex_read_eq : Dex.readBytes mwDexData = mwDVal := by decide +kernel
private theorem mwM0_read_eq : Market.readBytes (mwMktData 1) = mwMVal 1 := by decide +kernel
private theorem mwM1_read_eq : Market.readBytes (mwMktData 2) = mwMVal 2 := by decide +kernel
private theorem mwH_read_eq : PortfolioHeader.readBytes mwPflData = mwHVal := by decide +kernel
private theorem mwHK_read_eq : PortfolioHeader.readBytes mwKpData = mwHKVal := by decide +kernel
private theorem mwL0_read_eq : portfolioLayout.readSlotBytes mwPflData 0 = mwL0Val := by decide +kernel
private theorem mwL1_read_eq : portfolioLayout.readSlotBytes mwPflData 1 = mwL1Val := by decide +kernel
private theorem mwLZ_read_eq : ∀ j : Nat, j < 8 → 2 ≤ j →
    portfolioLayout.readSlotBytes mwPflData j = zeroLeg := by decide +kernel
private theorem mwKZ_read_eq : ∀ j : Nat, j < 8 →
    portfolioLayout.readSlotBytes mwKpData j = zeroLeg := by decide +kernel
private theorem mwKp_magic : byteArrayReadU32 mwKpData 0 = MAGIC_PORTFOLIO := by decide +kernel

/-- End-to-end Mode 1 non-vacuity witness: a concrete 2-market, 2-leg cross-margined portfolio
(`activeLegCount = 2`, `equity = 100 < 200 = totalMm`) satisfying every `MultiLegMode1Conditions` field and
`DexBucketsConserved`, on which compiled `Core.TradeAndLiqOps.handleLiquidate` and `Core.dispatch` succeed:
the target leg on market 1 is cleared (`activeLegCount` drops from `2` to `1`, `totalMm` and the target
`rawBasis` strictly drop), the sibling leg on the trailing market 2 is untouched, the keeper holds the
taken-over long leg, and the DEX buckets stay conserved. -/
theorem multiLeg_two_leg_mode1_witness :
    Nonempty (MultiLegMode1Conditions ACC_MEM_LO mwSetup.slots.sPre) ∧
    ∃ (clk sPost : SvmState),
      let b := mwSetup.slots
      Core.Kernels.getClockSlot b.sPre = .ok mwSlot clk ∧
      activeLegCount clk (b.dataPtr 2) = 2 ∧
      PortfolioMarginCoherent clk (b.dataPtr 2) ∧
      portfolioEquityNat clk (b.dataPtr 2) < portfolioMmNat clk (b.dataPtr 2) ∧
      DexBucketsConserved (Dex.read clk (b.dataPtr 0)) ∧
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO b.sPre = .ok () sPost ∧
      DexBucketsConserved (Dex.read sPost (b.dataPtr 0)) ∧
      activeLegCount sPost (b.dataPtr 2) = 1 ∧
      (PortfolioHeader.read sPost (b.dataPtr 2)).totalMm.toNat <
        (PortfolioHeader.read clk (b.dataPtr 2)).totalMm.toNat ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat <
        (Leg.read clk (legPtrAt (b.dataPtr 2) 0)).rawBasis.toNat ∧
      (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
        Leg.read sPost (legPtrAt (b.dataPtr 2) j) = Leg.read clk (legPtrAt (b.dataPtr 2) j)) ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).rawBasis = POS_SCALE ∧
      (Leg.read sPost (legPtrAt (b.dataPtr 7) 0)).side = SIDE_LONG := by
  let S := mwSetup
  let b := S.slots
  let C := mkTwoLegMode1Core S rfl rfl (D := mwDVal) (M0 := mwMVal 1) (M1 := mwMVal 2)
    (H := mwHVal) (HK := mwHKVal) (L0 := mwL0Val) (L1 := mwL1Val)
    (dexAcct := mwDexAcct) (m0Acct := mwM0Acct) (pflAcct := mwPflAcct)
    (kpAcct := mwKpAcct) (m1Acct := mwM1Acct)
    rfl rfl rfl rfl rfl rfl
    (fun j hj => by
      match j with
      | 0 | 1 | 2 | 3 | 5 | 7 => rfl
      | 4 | 6 | 8 | 9 => exact absurd hj (by decide))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨mwDex_size, mwMkt_size 1, mwPfl_size, mwKp_size, mwMkt_size 2⟩
    mwDex_read_eq mwM0_read_eq mwM1_read_eq mwH_read_eq mwHK_read_eq
    mwL0_read_eq mwL1_read_eq mwLZ_read_eq mwKZ_read_eq
    ⟨by decide +kernel, by decide +kernel, by decide +kernel, mwKp_magic⟩
    ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨rfl, by decide, by decide, by decide, rfl⟩
    ⟨rfl, rfl, rfl, by decide, by decide, by decide, rfl, rfl⟩
    ⟨by decide, rfl, rfl, by decide, rfl,
      by unfold TypedGeneralLiveness.kSideOf
         decide,
      by decide, by decide,
      by unfold newMarginNat effNat marginAdlFloorNat
         decide,
      by unfold newMarginNat effNat marginAdlFloorNat
         decide,
      by unfold SyncFits effNat newMarginNat marginAdlFloorNat
         decide⟩
  let hCond : MultiLegMode1Conditions ACC_MEM_LO b.sPre := {
    dex := b.slotPtr 0, mkt := b.slotPtr 1, victim := b.slotPtr 2, liqTok := b.slotPtr 3
    mint := b.slotPtr 4, vault := b.slotPtr 5, tokProg := b.slotPtr 6, kp := b.slotPtr 7
    ko := b.slotPtr 8, ix := ixSlice b, pid := b.progIdPtr, sIn := C.clk, nAcc := 10
    trailStart := b.slotPtr 9, D := mwDVal, M := mwMVal 1, H := mwHVal, L := mwL0Val
    HK := mwHKVal, LK := zeroLeg, i := 0, k := 0, slot := mwSlot
    unpack := C.unpack, num := C.num, nine := by decide, mode := C.mode, qty := C.qty
    checks := C.checks, marketDex := C.marketDex, victimDex := C.victimDex
    vaultMint := C.vaultMint, distinct := C.distinct, statusRead := C.statusRead
    clock := C.clock, oracle := C.oracle, scan := C.scan, marketKey := C.marketKey
    frame := C.qf, idx := by decide, kidx := by decide, reads := C.ctx, kreads := C.kctx
    room := ⟨C.spClk.symm ▸ by decide, C.spClk.symm ▸ by decide⟩
    guards := C.guards, pubkeys := C.pubkeys, nonzero := C.nonzero, keyValid := C.keyValid
    keyDisj := C.keyDisj, mktHdr := C.mktHdr, mktHdrValid := C.mktHdrValid
    activeMarket := rfl, magic := rfl, fresh := by decide, activeLeg := by decide
    openLeg := Or.inl rfl, risk := by decide, liveOi := by decide
    entry := by
      unfold TypedGeneralLiveness.kSideOf
      decide
    noPnl := rfl, noCapital := rfl, noLock := rfl, noFee := rfl
    fits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat
      decide
    mmFresh := by
      unfold newMarginNat effNat marginAdlFloorNat
      decide
    coherent := C.coherent, equityBreach := C.equityBreach
    sibCovered := fun j hj hne => by
      change (Leg.read C.clk (legPtrAt (b.dataPtr 2) j)).cachedMm.toNat ≤
        (Leg.read C.clk (legPtrAt (b.dataPtr 2) j)).lockedMm.toNat +
          (Leg.read C.clk (legPtrAt (b.dataPtr 2) j)).posPnl.toNat
      rcases u64_cases8 hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · rw [C.leg1Eq]
        decide
      all_goals
        rw [C.legZ _ (by decide) (by decide)]
        decide
    multiLeg := by
      have hcnt : activeLegCount C.clk (b.dataPtr 2) = 2 := C.cnt
      change 2 ≤ activeLegCount C.clk (b.dataPtr 2)
      omega
    count := by decide, mm := by decide, im := by decide, siblings := C.siblings
    kfree := rfl
    kocc := fun _ hj => by
      have h0 : (0 : UInt64).toNat = 0 := rfl
      omega
    kmiss := fun j hj => by
      change (Leg.read C.clk (legPtrAt (b.dataPtr 7) j)).active = 0 ∨
        (Leg.read C.clk (legPtrAt (b.dataPtr 7) j)).marketId ≠ (mwMVal 1).marketId
      rw [C.legsK j hj]
      exact Or.inl rfl
    kother := fun j hj _ => C.hkLegs j hj
    kmm := by decide, kim := by decide, kcap := by decide, kcnt := by decide
    kfits := by
      unfold SyncFits effNat newMarginNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    kback := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    kcover := by
      unfold newMarginNat effNat marginAdlFloorNat creditedLeg keeperSettled allocLeg bumped
      decide
    parse := C.parse, ixLen := C.ixLen, opcode := C.opcode }
  obtain ⟨sPost, hHandler, hDisp, hPost⟩ := multiLeg_mode1_constructive hCond
  obtain ⟨_, _, hCntDrop, hDexPost, _, _, hMmDrop, _, hRawDrop, hSibs,
    ⟨_, _, _, _, hKeep⟩, _⟩ := hPost
  have hcDrop : activeLegCount sPost (b.dataPtr 2) + 1 = activeLegCount C.clk (b.dataPtr 2) := hCntDrop
  have hDexClk : DexBucketsConserved (Dex.read C.clk (b.dataPtr 0)) := by
    rw [C.ctx.rd]
    unfold DexBucketsConserved
    decide
  have hDexPost' : Dex.read sPost (b.dataPtr 0) = mwDVal := hDexPost
  have hcPost : activeLegCount sPost (b.dataPtr 2) = 1 := by
    have hcnt : activeLegCount C.clk (b.dataPtr 2) = 2 := C.cnt
    omega
  refine ⟨⟨hCond⟩, C.clk, sPost, C.clock, C.cnt, C.coherent, C.equityBreach, hDexClk, hHandler,
    hDisp, ?_, hcPost, ?_, ?_, hSibs,
    (congrArg Leg.rawBasis hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).2,
    (congrArg Leg.side hKeep).trans (keeperLeg_side_raw _ _ _ _ _ _ _ _ _).1⟩
  · rw [hDexPost']
    unfold DexBucketsConserved
    decide
  · rw [C.ctx.rh]
    exact hMmDrop
  · rw [C.ctx.rl]
    exact hRawDrop

end TwoLegWitness

end Percolator.Verify.TypedLiqMultiLegMode1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqMultiLegMode1."
