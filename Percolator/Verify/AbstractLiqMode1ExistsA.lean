import Percolator.Verify.AbstractLiqMode1StackFrame
namespace Percolator.Verify.AbstractLiqMode1ExistsA
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward Percolator.Core.Kernels
  Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
  Percolator.Verify.TypedGeneralLiveness Percolator.Verify.AbstractLiqForwardHelpers
  Percolator.Verify.AbstractLiqMode1HelpersA Percolator.Verify.AbstractLiqMode1HelpersB
  Percolator.Verify.AbstractLiqMode1StackFrame LeanSVM.Verify.DoStep LeanSVM.Verify.ChainLiveness LeanSVM.Input
  LeanSVM.Verify.WireAuto LeanSVM.Verify.HandlerAuto LeanSVM.Verify.WireAuto.CpiBufAuto
theorem mulDiv64Ceil_belowSp {a b d r : UInt64} {s t : SvmState} {W : Ptr → Prop} (room : StackRoom s 8)
    (run : LeanSVM.Math.mulDiv64Ceil a b d s = .ok r t) : MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  obtain ⟨-, -, stk, mem⟩ := LeanSVM.Math.mulDiv64Ceil_ok_spec a b d r s t room.1 run
  refine ⟨fun x hx => mem x (Or.inr (UInt64.le_iff_toNat_le.mpr (by omega))), ?_⟩
  rcases stk with h | h
  · exact Nat.le_of_eq (congrArg _ h)
  · rw [h, u64_sub_toNat_noWrap (a := s.stackSp) (b := 8) room.1]
    omega
theorem effQtyCeil_belowSp {rawB oi raw q : UInt64} {s t : SvmState} {W : Ptr → Prop} (room : StackRoom s 8)
    (run : effQtyCeil rawB oi raw s = .ok q t) : MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  unfold effQtyCeil at run
  split at run
  · exact ((pure_ok_iff ..).mp run).2 ▸ ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩
  split at run
  · exact ((pure_ok_iff ..).mp run).2 ▸ ⟨MemBelowSpOr.refl _ _, Nat.le_refl _⟩
  exact mulDiv64Ceil_belowSp room run
theorem sideEffQty_belowSp {m : Ptr} {side : UInt8} {rawB q : UInt64} {s t : SvmState} {W : Ptr → Prop}
    (room : StackRoom s 8) (run : sideEffQty m side rawB s = .ok q t) :
    MemBelowSpOr s t W ∧ t.stackSp.toNat ≤ s.stackSp.toNat := by
  unfold sideEffQty at run
  replace run := bind_loadU64_ok run
  split at run
  all_goals exact effQtyCeil_belowSp room (bind_loadU64_ok run)
theorem hdr_pfl {p x : Ptr} (h : inSpan p PortfolioHeader.size x) : inSpan p PflOff.size x :=
  inSpan_mono (Nat.le_refl _) (Nat.add_le_add_left (by decide) _) h
open AbstractTradeWire3 in
theorem foreign_gone {d m pA pB : Ptr} {ia : UInt64} (qf : QuadFrame d m pA pB) (ha : ia.toNat < 8) {x : Ptr}
    (hx : inSpan pB PflOff.size x) (hW : Op17Wall d m pA (legPtrAt pA ia) x) : False :=
  hW.elim (not_inSpan_of_spansDisjoint qf.pfS.dp hx) fun h => h.elim (not_inSpan_of_spansDisjoint qf.pfS.mp hx)
    fun h => h.elim (fun h => not_inSpan_of_spansDisjoint qf.disjLS hx (hdr_pfl h))
      fun h => not_inSpan_of_spansDisjoint qf.disjLS hx (legPtrAt_inSpan_pfl qf.pfL ha h)
open AbstractTradeWire3 in
/-- A portfolio disjoint from the writer's `Dex`, `Market`, portfolio and leg keeps its header and legs. -/
theorem Ctx.foreign {d m pA pB : Ptr} {ia ib : UInt64} (qf : QuadFrame d m pA pB) (ha : ia.toNat < 8)
    (hb : ib.toNat < 8) {s0 s : SvmState} {D D0 : Dex} {M M0 : Market} {HA HB : PortfolioHeader} {LA LB : Leg}
    (cA : Ctx s0 s d m pA (legPtrAt pA ia) D M HA LA)
    (cB : Ctx s0 s0 d m pB (legPtrAt pB ib) D0 M0 HB LB) : Ctx s s d m pB (legPtrAt pB ib) D M HB LB := by
  have wall := op17_wall_of_ctx (qf.pfL.leg ha) cA
  exact ⟨cA.rd, cA.rm, (PortfolioHeader.read_eq_of_memStackOr (qf.pfS.leg hb).vp wall fun _ hx hW =>
    foreign_gone qf ha (hdr_pfl hx) hW).trans cB.rh, (Leg.read_eq_of_memStackOr (qf.pfS.leg hb).vl wall fun _ hx hW =>
      foreign_gone qf ha (legPtrAt_inSpan_pfl qf.pfS hb hx) hW).trans cB.rl, MemStackOr.refl _ _⟩
open AbstractTradeWire3 in
theorem foreign_leg {d m pA pB : Ptr} {ia j : UInt64} (qf : QuadFrame d m pA pB) (ha : ia.toNat < 8)
    (hj : j.toNat < 8) {s0 s : SvmState} (w : MemStackOr s0 s (Op17Wall d m pA (legPtrAt pA ia))) :
    Leg.read s (legPtrAt pB j) = Leg.read s0 (legPtrAt pB j) :=
  Leg.read_eq_of_memStackOr (qf.pfS.leg hj).vl w fun _ hx => foreign_gone qf ha (legPtrAt_inSpan_pfl qf.pfS hj hx)
/-- Margin lock rebalancing from an empty lock with enough free capital. -/
theorem lockRebal_zero (n cap tl : UInt64) (le : n.toNat ≤ cap.toNat) (fit : cap.toNat + tl.toNat < 2 ^ 64) :
    (lockRebal 0 n cap tl).1 = n ∧ (lockRebal 0 n cap tl).2.1.toNat + n.toNat = cap.toNat ∧
      (lockRebal 0 n cap tl).2.2.toNat = tl.toNat + n.toNat := by
  have m' : minU n cap = n := UInt64.toNat_inj.mp (by
    rw [minU_toNat]
    omega)
  by_cases hz : n = 0
  · subst hz
    simp [lockRebal]
  · have pos : (0 : UInt64) < n := UInt64.pos_iff_ne_zero.mpr hz
    have ne' : ¬ n < 0 := fun h => UInt64.lt_asymm pos h
    simp only [lockRebal, UInt64.sub_zero, gt_iff_lt, ne', pos, ↓reduceIte, m', UInt64.zero_add]
    refine ⟨trivial, ?_, by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]
    omega
/-- The market after one more active leg. -/
def bumped (M : Market) : Market := { M with activeLegs := M.activeLegs + 1 }
/-- The keeper's freshly allocated and settled flat leg. -/
def keeperSettled (LK : Leg) (M : Market) (key : Pubkey) (slot : UInt64) : Leg :=
  { allocLeg LK M.marketId key with lastRefreshSlot := slot, bankruptMark := 0,
                                     postOracle := if M.lastOracleSlot == slot then 1 else 0 }
structure Mode1Conditions (input : Ptr) (s : SvmState) where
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
  num : Input.numAccounts input s = .ok 9 s
  mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s
  qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s
  checks : AbstractLiqMode1Base.checkDMP dex mkt victim pid s = .ok () s
  marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s
  victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s
  vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s
  distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s
  statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s
  clock : Core.Kernels.getClockSlot s = .ok slot sIn
  oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn
  scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn
  marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn
  frame : AbstractTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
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
    AbstractLiqMode1Base.TakerGuards dex victim kp ko pid t
  pubkeys : ∀ t, MemStackOr sIn t (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey t (AccountView.ownerPtr mkt) = readPubkey t pid ∧
    t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey t (AccountView.keyPtr mkt) = L.market
  nonzero : mkt ≠ 0
  keyValid : SpanValid (AccountView.keyPtr mkt) 32
  keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size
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
  unhealthy : 0 < newMarginNat L M M.mmBps
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  dropMm : 0 < L.cachedMm.toNat ∧ L.cachedMm.toNat ≤ H.totalMm.toNat
  dropIm : 0 < L.cachedIm.toNat ∧ L.cachedIm.toNat ≤ H.totalIm.toNat
  other : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).side = SIDE_FLAT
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
  kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) HK
  kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat
  kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat
abbrev Mode1Conditions.d {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr := AccountView.dataPtr h.dex
abbrev Mode1Conditions.m {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr := AccountView.dataPtr h.mkt
abbrev Mode1Conditions.pK {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr := AccountView.dataPtr h.kp
abbrev Mode1Conditions.pT {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.victim
abbrev Mode1Conditions.Q {input : Ptr} {s : SvmState} (h : Mode1Conditions input s) : Ptr → Prop :=
  AbstractTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) h.pT h.pK
/-- The Mode 1 remainder after the target settle: freshness context (with the two cursor advances),
target freshness scan, fee stage, taker guards and keeper steps. -/
def mode1Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView) : SolanaM Ptr := do
  let arr ← stackAlloc 8
  storeU64 arr 0 mkt
  SolanaM.require true Err.notEnoughAccountKeys
  let lpTmp ← AccountView.nextCursor tokProg
  let _ ← AccountView.nextCursor lpTmp
  let ctx ← stackAlloc 40
  storeU64 ctx 0 pid
  storeU64 ctx 8 arr
  storeU64 ctx 16 1
  storeU64 ctx 24 0
  storeU64 ctx 32 0
  pure ctx
def mode1Next (dex mkt victim liqTok mint vault tokProg : AccountView) (pid : Ptr)
    (rawB nM : UInt64) (side : UInt8) (slot mid i : UInt64) : SolanaM Unit := do
  let ctx ← mode1Setup mkt pid tokProg
  checkAllLegsFreshLoop (AccountView.dataPtr victim) ctx slot 0 false
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg
    (legPtrAt (AccountView.dataPtr victim) i) 0 rawB 0 0 0 nM 0 1 side
    (TypedLiqPhases.liqTail dex mkt victim tokProg pid 9 0 1 side rawB slot mid ctx i)
private theorem run_congr {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α}
    (eq : f = g) (run : g s = .ok a t) : f s = .ok a t := eq ▸ run
theorem alloc_ok (t : SvmState) (size n : UInt64) (h : (size + 7) &&& 0xFFFFFFFFFFFFFFF8 = n) :
    stackAlloc size t = .ok (t.stackSp - n) { t with stackSp := t.stackSp - n } :=
  (stackAlloc_ok_iff ..).mpr ⟨by rw [h], rfl⟩
/-- The freshness-context setup, with the two (pure) cursor advances between its allocations. -/
theorem mode1_setup {mkt : AccountView} {pid : Ptr} {tp kp ko : AccountView} {t : SvmState} (room : StackRoom t 49)
    (cur : ∀ X, MemStackOr t X (fun _ => False) → AccountView.nextCursor tp X = .ok kp X ∧
      AccountView.nextCursor kp X = .ok ko X) :
    mode1Setup mkt pid tp t = .ok (freshSetupState mkt pid 0 0 t).stackSp (freshSetupState mkt pid 0 0 t) := by
  have lo := room.1
  have hi : t.stackSp.toNat ≤ 12884901888 := room.2
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (show 8 ≤ _ by omega)
  obtain ⟨c1, c2⟩ := cur (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt) (stackOnly_writeU64
    (s := t) (a := t.stackSp - 8) mkt (show (t.stackSp - 8).toNat + 8 ≤ 12884901888 by omega))
  unfold mode1Setup
  have st (s : SvmState) (p o v : UInt64) : storeU64 p o v s = .ok () (s.writeU64 (p + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step (alloc_ok t 8 8 (by decide)) (bind_step (st _ _ 0 _) (bind_step (guard rfl) (bind_step
    (by simpa only [u64_add_0] using c1) (bind_step (by simpa only [u64_add_0] using c2)
      (bind_step (alloc_ok _ 40 40 (by decide)) ?_)))))
  simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0, writeU64_stackSp]
theorem mode1_wire_prefix {input : Ptr} {s : SvmState} (h : Mode1Conditions input s)
    {t post : SvmState} {nM : UInt64} {H' : PortfolioHeader} {L' : Leg}
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot false h.sIn = .ok 0 t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D h.M H' L')
    (hc : H'.capital = 0) (hl : L'.lockedMm = 0) (hm : L'.cachedMm = nM) (hp : L'.posPnl = 0)
    (next : mode1Next h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg h.pid h.L.rawBasis nM h.L.side
      h.slot h.M.marketId h.i t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side Market.oiLongOff
    Market.oiShortOff h.M.oiLong h.M.oiShort (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  unfold Core.TradeAndLiqOps.handleLiquidate
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode (bind_step (guard (by decide)) (bind_step h.qty
    (bind_step h.checks (bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct
    (bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle (bind_step (fieldRun
    Market.marketId h.reads.rm) (bind_step h.scan (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx)))
    (bind_step h.marketKey (bind_step (fieldRun Leg.side h.reads.rl) (bind_step (fieldRun Leg.rawBasis h.reads.rl)
    (bind_step (guard (by simp [sideBool, rawBool])) (bind_step oiRun (bind_step (guard (decide_eq_true
    (UInt64.lt_iff_toNat_lt.mpr h.liveOi))) (bind_step settle (bind_step (fieldRun PortfolioHeader.capital ct.rh)
    (bind_step (fieldRun Leg.lockedMm ct.rl) (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl
    ct.rl) ?_)))))))))))))))))))))))))))
  rw [hc, hl, hm, hp]
  refine run_congr ?_ next
  simp (config := {decide := true}) only [mode1Next, mode1Setup, TypedLiqPhases.liqPostFresh,
    TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind, beq_self_eq_true, ↓reduceIte,
    Bool.true_or, Bool.or_true, Bool.false_or, decide_true, decide_false, UInt64.sub_self, Bool.or_self,
    Bool.and_self, ge_iff_le, gt_iff_lt]
  all_goals rfl
/-- Assemble a supplied market from a one-element array, a live leg and the stack-cell readbacks. -/
def suppliedOf {p lp ctx slot arr : Ptr} {u : SvmState} (mkt : AccountView) (nz : mkt ≠ 0)
    (facts : LiveMarketFacts p lp mkt (u.readU64 ctx) slot u) (count : u.readU64 (ctx + 16) = 1)
    (array : u.readU64 (ctx + 8) = arr) (head : u.readU64 arr = mkt)
    (key : readPubkey u (AccountView.keyPtr mkt) = readPubkey u (lp + Leg.marketOff)) :
    SuppliedLiveLeg p lp ctx slot u :=
  ⟨mkt, mkt, by
    rw [count, array, ite_eq_left (by decide), findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    refine bind_step (a := mkt) (t := u) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using congrArg (fun x => SvmStep.ok x u) head
    · exact bind_step (fwd_pubkeyEq_true _ _ u key).run rfl, Or.inl ⟨nz, rfl⟩, nz, facts⟩
/-- Live-market facts for a leg whose record is known through a `Ctx`. -/
theorem liveFacts {s0 u : SvmState} {d p lp pid slot : Ptr} {mkt : AccountView} {D : Dex} {M : Market}
    {H : PortfolioHeader} {L : Leg} (c : Ctx s0 u d (AccountView.dataPtr mkt) p lp D M H L)
    (vl : SpanValid lp Leg.size) (owner : readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid)
    (size : u.readU64 (mkt + ABI.accDataLenOffset) = Market.size) (magic : M.magic = MAGIC_MARKET)
    (side : L.side ≠ SIDE_FLAT) (raw : 0 < L.rawBasis.toNat) (bk : L.bankruptMark = 0)
    (entry : L.entryK = kSideOf L M) (post : L.postOracle = if M.lastOracleSlot == slot then 1 else 0)
    (fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
    (mm : L.cachedMm.toNat = newMarginNat L M M.mmBps) (fits : SyncFits L M H) :
    LiveMarketFacts p lp mkt pid slot u := by
  refine ⟨vl, owner, size, c.rm ▸ magic, c.rl ▸ side, c.rl ▸ raw, c.rl ▸ bk, c.rl ▸ c.rm ▸ entry, c.rm ▸ fresh, ?_,
    c.rl ▸ c.rm ▸ mm, c.rl ▸ c.rm ▸ c.rh ▸ fits⟩
  simp only [c.rl, c.rm, post]
  by_cases e : M.lastOracleSlot = slot
  all_goals simp [e]
theorem lockRebal_noCap (nM tlm : UInt64) : lockRebal 0 nM 0 tlm = (0, 0, tlm) := by
  unfold lockRebal minU
  by_cases h : nM > 0
  all_goals simp [h]
end Percolator.Verify.AbstractLiqMode1ExistsA
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMode1ExistsA."
