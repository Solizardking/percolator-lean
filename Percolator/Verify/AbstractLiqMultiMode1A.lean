import Percolator.Verify.AbstractLiqMultiExistsL
import Percolator.Verify.AbstractLiqMode1ChainA
/- Percolator.Verify.AbstractLiqMultiMode1A. Closes Issue #103 (Part 2): constructive multi-leg Mode 1
  (keeper-takeover) liquidation existence from portfolio `equity < maintenance margin` across all 8 leg slots, with
  sibling legs on the target market and on trailing markets preserved, and a concrete two-market two-leg witness. -/
namespace Percolator.Verify.AbstractLiqMultiMode1A
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractLiqMode1HelpersA
  AbstractLiqMode1HelpersB AbstractLiqMode1ExistsA AbstractLiqMode1ExistsB AbstractLiqMultiExistsA
  AbstractLiqMultiExistsB LeanSVM.Input LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
/-! ### 1. Mode 1 Freshness Prefix With Trailing Markets After the Keeper Accounts -/
/-- Mode 1 freshness prefix: the keeper portfolio and owner cursors, then `nAcc - 9` trailing markets. -/
def multiLegMode1Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView) (nAcc : UInt64) : SolanaM Ptr := do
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
  TypedLiqPhases.liqPostFresh dex mkt victim liqTok mint vault tokProg (legPtrAt (AccountView.dataPtr victim) i)
    0 rawB 0 0 0 nM 0 1 side (TypedLiqPhases.liqTail dex mkt victim tokProg pid nAcc 0 1 side rawB slot mid ctx i)
theorem multiLeg_mode1_setup {mkt : AccountView} {pid : Ptr} {tp kp ko : AccountView}
    {nAcc trailStart : UInt64} {t : SvmState} (room : StackRoom t 49) (hn : decide (nAcc ≥ 9) = true)
    (cur : ∀ X, MemStackOr t X (fun _ => False) → AccountView.nextCursor tp X = .ok kp X ∧
      AccountView.nextCursor kp X = .ok ko X ∧
      (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) X = .ok trailStart X) :
    multiLegMode1Setup mkt pid tp nAcc t =
      .ok (freshSetupState mkt pid trailStart (if nAcc > 9 then nAcc - 9 else 0) t).stackSp
        (freshSetupState mkt pid trailStart (if nAcc > 9 then nAcc - 9 else 0) t) := by
  have hi : t.stackSp.toNat ≤ 12884901888 := room.2
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (Nat.le_trans (by decide) room.1)
  obtain ⟨c1, c2, c3⟩ := cur (({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt)
    (stackOnly_writeU64 (s := t) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega))
  have st (s : SvmState) (q o v : UInt64) : storeU64 q o v s = .ok () (s.writeU64 (q + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step (alloc_ok t 8 8 (by decide)) (bind_step (st _ _ 0 _) (bind_step (guard hn)
    (bind_step (by simpa only [u64_add_0] using c1) (bind_step (by simpa only [u64_add_0] using c2) ?_))))
  rw [← TypedLiqPhases.ite_bind_solana]
  refine bind_step c3 (bind_step (alloc_ok _ 40 40 (by decide)) ?_)
  simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, u64_add_0, writeU64_stackSp]
/-! ### 2. Multi-Leg Mode 1 Conditions and Exact Postcondition -/
/-- Wire, read, frame, freshness and keeper premises shared by both multi-leg Mode 1 forms. -/
structure MultiLegMode1Wire (input : Ptr) (s : SvmState) where
  (dex mkt victim liqTok mint vault tokProg kp ko : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr)
  (sIn : SvmState) (nAcc trailStart : UInt64) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg)
  (HK : PortfolioHeader) (LK : Leg) (i k slot : UInt64)
  (unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s =
    .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, ix, pid) s)
  (num : Input.numAccounts input s = .ok nAcc s) (nine : decide (nAcc ≥ 9) = true)
  (mode : loadOptU8 ix.ptr ix.len 1 s = .ok 1 s) (qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s)
  (checks : AbstractLiqMode1Base.checkDMP dex mkt victim pid s = .ok () s)
  (marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s)
  (victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
    PErr.dexMismatch s = .ok () s)
  (vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s)
  (distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s)
  (statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s)
  (clock : Core.Kernels.getClockSlot s = .ok slot sIn)
  (oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn)
  (scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn)
  (marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt)
    PErr.marketMismatch sIn = .ok () sIn)
  (frame : AbstractTradeWire3.QuadFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (AccountView.dataPtr kp))
  (idx : i.toNat < 8) (kidx : k.toNat < 8)
  (reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
    (legPtrAt (AccountView.dataPtr victim) i) D M H L)
  (kreads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr kp)
    (legPtrAt (AccountView.dataPtr kp) k) D M HK LK)
  (room : StackRoom sIn 2048)
  (guards : ∀ t, MemStackOr sIn t (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
      (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i)) →
    AccountView.nextCursor tokProg t = .ok kp t ∧ AccountView.nextCursor kp t = .ok ko t ∧
    (if (if nAcc > 9 then nAcc - 9 else 0) > 0 then AccountView.nextCursor ko else pure 0) t =
      .ok trailStart t ∧ AbstractLiqMode1Base.TakerGuards dex victim kp ko pid t)
  (pubkeys : ∀ t, MemStackOr sIn t (AbstractTradeWire3.QuadWall (AccountView.dataPtr dex)
      (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (AccountView.dataPtr kp)) →
    readPubkey t (AccountView.ownerPtr mkt) = readPubkey t pid ∧
    t.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey t (AccountView.keyPtr mkt) = L.market)
  (nonzero : mkt ≠ 0) (keyValid : SpanValid (AccountView.keyPtr mkt) 32)
  (keyDisj : spansDisjoint (AccountView.keyPtr mkt) 32 (AccountView.dataPtr kp) PflOff.size)
  (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨
    inSpan (mkt + ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) →
    ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      (legPtrAt (AccountView.dataPtr victim) i) x)
  (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧
    SpanValid (mkt + ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
  (activeMarket : M.status = STATUS_ACTIVE) (magic : M.magic = MAGIC_MARKET)
  (fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness)
  (activeLeg : L.active ≠ 0) (openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) (risk : 0 < L.rawBasis.toNat)
  (liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat) (fits : SyncFits L M H)
  (mmFresh : L.cachedMm.toNat = newMarginNat L M M.mmBps)
  (coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim))
  (equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) < portfolioMmNat sIn (AccountView.dataPtr victim))
  (multiLeg : 2 ≤ activeLegCount sIn (AccountView.dataPtr victim)) (count : 1 ≤ M.activeLegs.toNat)
  (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
  (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
  (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT →
    SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)
      mkt pid slot trailStart (if nAcc > 9 then nAcc - 9 else 0) i j sIn)
  (kfree : LK.active = 0)
  (kocc : ∀ j : UInt64, j.toNat < k.toNat → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active ≠ 0)
  (kmiss : ∀ j : UInt64, j.toNat < 8 → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).marketId ≠ M.marketId)
  (kother : ∀ j : UInt64, j.toNat < 8 → j ≠ k → (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).active = 0 ∨
    (Leg.read sIn (legPtrAt (AccountView.dataPtr kp) j)).side = SIDE_FLAT)
  (kmm : HK.totalMm.toNat + M.minMm.toNat < 2 ^ 64) (kim : HK.totalIm.toNat + M.minMm.toNat < 2 ^ 64)
  (kcap : HK.capital.toNat + HK.totalLockedMm.toNat < 2 ^ 64) (kcnt : M.activeLegs.toNat + 1 < 2 ^ 64)
  (parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s) (ixLen : 1 ≤ ix.len.toNat)
  (opcode : s.readU8 ix.ptr = 12)
/-- Multi-leg Mode 1 (keeper takeover) preconditions tied to Core's `equity < mm` (`portfolioEquityNat <
portfolioMmNat` across all 8 leg slots) under `PortfolioMarginCoherent`. The victim holds `2 ≤ activeLegCount` open
legs: the liquidated target leg `i` and sibling legs that cover their own cached maintenance margin (`sibCovered`)
and are fresh on the target market or on `nAcc - 9` trailing markets (Core's Mode 1 layout needs `nAcc ≥ 9`: the
nine base accounts, then the trailing markets). Liquidatability is derived from `equityBreach` alone. -/
structure MultiLegMode1Conditions (input : Ptr) (s : SvmState) extends MultiLegMode1Wire input s where
  (entry : L.entryK = kSideOf L M) (noPnl : L.posPnl = 0) (noCapital : H.capital = 0) (noLock : L.lockedMm = 0)
  (noFee : M.liqFeeBps = 0)
  (sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).posPnl.toNat)
  (kfits : SyncFits (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis) (bumped M) HK)
  (kback : newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side L.rawBasis)
    (bumped M) M.mmBps ≤ HK.capital.toNat)
  (kcover : HK.totalIm.toNat + newMarginNat (creditedLeg (keeperSettled LK M L.market slot) M L.side
    L.rawBasis) (bumped M) M.imBps ≤ HK.capital.toNat + HK.totalLockedMm.toNat)
abbrev MultiLegMode1Conditions.d {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.dex
abbrev MultiLegMode1Conditions.m {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.mkt
abbrev MultiLegMode1Conditions.pK {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.kp
abbrev MultiLegMode1Conditions.pT {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr :=
  AccountView.dataPtr h.victim
abbrev MultiLegMode1Conditions.Q {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) : Ptr → Prop :=
  AbstractTradeWire3.QuadWall (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) h.pT h.pK
/-- Exact multi-leg Mode 1 outcome: the target leg is cleared (its `rawBasis` and the portfolio `totalMm`
strictly drop, `activeLegCount` drops by one), every sibling leg is untouched, the market and DEX are
unchanged, and the keeper holds the taken-over leg. -/
def MultiLegMode1Post {input : Ptr} {s : SvmState} (h : MultiLegMode1Conditions input s) (post : SvmState) : Prop :=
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
theorem run_congr' {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α} (eq : f = g) (run : g s = .ok a t) :
    f s = .ok a t := eq ▸ run
end Percolator.Verify.AbstractLiqMultiMode1A
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiMode1A."
