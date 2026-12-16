import Percolator.Verify.AbstractLiqMultiExistsG

namespace Percolator.Verify.AbstractLiqMultiExistsH

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
  AbstractWindDownAndLiveness TypedGeneralLiveness AbstractLiqForwardHelpers AbstractLiqMode1ExistsA
  AbstractLiqMode1ExistsB LeanSVM.Input LeanSVM.Verify.WireAuto AbstractLiqMultiExistsA AbstractLiqMultiExistsB
  AbstractLiqMultiExistsD AbstractLiqMultiExistsF LeanSVM.Math
theorem multiLeg_sibTrailFit_of_settled {d m p : Ptr} {mkt : AccountView} {pid slot trailStart trailCnt i j : UInt64}
    {sIn : SvmState} {H' : PortfolioHeader} (hsib : SiblingMarketAt d m p mkt pid slot trailStart trailCnt i j sIn)
    (hMmB : (Leg.read sIn (legPtrAt p j)).cachedMm.toNat ≤ H'.totalMm.toNat)
    (hImB : (Leg.read sIn (legPtrAt p j)).cachedIm.toNat ≤ H'.totalIm.toNat)
    (hLkB : (Leg.read sIn (legPtrAt p j)).lockedMm.toNat ≤ H'.totalLockedMm.toNat)
    (hCapB : H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64) :
    let Lj := Leg.read sIn (legPtrAt p j)
    let Mj := Market.read sIn (AccountView.dataPtr hsib.mkt_j)
    (if H'.totalMm ≥ Lj.cachedMm then H'.totalMm - Lj.cachedMm else 0).toNat + newMarginNat Lj Mj Mj.mmBps < 2 ^ 64 ∧
    (if H'.totalIm ≥ Lj.cachedIm then H'.totalIm - Lj.cachedIm else 0).toNat + newMarginNat Lj Mj Mj.imBps < 2 ^ 64 ∧
    Lj.lockedMm.toNat ≤ H'.totalLockedMm.toNat ∧ H'.capital.toNat + H'.totalLockedMm.toNat < 2 ^ 64 := by
  have hgeM : H'.totalMm ≥ (Leg.read sIn (legPtrAt p j)).cachedMm := UInt64.le_iff_toNat_le.mpr hMmB
  have hgeI : H'.totalIm ≥ (Leg.read sIn (legPtrAt p j)).cachedIm := UInt64.le_iff_toNat_le.mpr hImB
  refine ⟨Nat.lt_of_le_of_lt ?_ H'.totalMm.toNat_lt, Nat.lt_of_le_of_lt ?_ H'.totalIm.toNat_lt, hLkB, hCapB⟩
  · rw [ite_eq_left hgeM, UInt64.toNat_sub_of_le _ _ hgeM, ← hsib.facts.mm]
    omega
  · rw [ite_eq_left hgeI, UInt64.toNat_sub_of_le _ _ hgeI, ← hsib.cachedImEq]
    omega
/-- Mode 0 freshness prefix with arbitrary trailing accounts (`nAcc ≥ 7`). -/
def multiLegMode0Setup (mkt : AccountView) (pid : Ptr) (tokProg : AccountView) (nAcc : UInt64) : SolanaM Ptr := do
  let mktArr ← stackAlloc 8
  storeU64 mktArr 0 mkt
  let tc := if nAcc > 7 then nAcc - 7 else 0
  let ts ← if tc > 0 then AccountView.nextCursor tokProg else pure 0
  let freshCtx ← stackAlloc 40
  storeU64 freshCtx 0 pid
  storeU64 freshCtx 8 mktArr
  storeU64 freshCtx 16 1
  storeU64 freshCtx 24 ts
  storeU64 freshCtx 32 tc
  pure freshCtx
theorem multiLeg_mode0_setup {mkt : AccountView} {pid : Ptr} {tp : AccountView} {nAcc trailStart : UInt64}
    {t : SvmState} (room : StackRoom t 49) (hcur : ∀ X, MemStackOr t X (fun _ => False) →
      (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then AccountView.nextCursor tp else pure 0) X = .ok trailStart X) :
    multiLegMode0Setup mkt pid tp nAcc t =
      .ok (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t).stackSp
        (freshSetupState mkt pid trailStart (if nAcc > 7 then nAcc - 7 else 0) t) := by
  have lo := room.1
  have hi : t.stackSp.toNat ≤ 12884901888 := room.2
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have an : (t.stackSp - 8).toNat = t.stackSp.toNat - 8 := u64_sub_toNat_noWrap (by omega)
  let t1 : SvmState := ({ t with stackSp := t.stackSp - 8 }).writeU64 (t.stackSp - 8) mkt
  have c1 := hcur t1 (fun p hp => LeanSVM.Verify.WireAuto.CpiBufAuto.stackOnly_writeU64
    (s := { t with stackSp := t.stackSp - 8 }) (a := t.stackSp - 8) mkt (by
      change (t.stackSp - 8).toNat + 8 ≤ 12884901888
      omega) p hp)
  have st (s : SvmState) (q o v : UInt64) : storeU64 q o v s = .ok () (s.writeU64 (q + o) v) :=
    (storeU64_ok_iff ..).mpr rfl
  refine bind_step (AbstractLiqMode1ExistsA.alloc_ok t 8 8 (by decide)) (bind_step (st _ _ 0 _) ?_)
  rw [u64_add_0]
  by_cases htc : (if nAcc > 7 then nAcc - 7 else 0) > 0
  all_goals
    simp only [htc, ↓reduceIte] at c1 ⊢
    refine bind_step c1 (bind_step (AbstractLiqMode1ExistsA.alloc_ok _ 40 40 (by decide)) ?_)
    simp only [st, Bind.bind, SolanaM.bind, pure, SolanaM.pure, freshSetupState, t1, u64_add_0, writeU64_stackSp]
/-- Wire, read, frame, freshness and arithmetic premises shared by every multi-leg Mode 0 form. -/
structure MultiLegMode0Wire (input : Ptr) (s : SvmState) where
  (dex mkt victim liqTok mint vault tokProg : AccountView) (ix : LeanSVM.ByteSlice) (pid : Ptr) (sIn : SvmState)
  (nAcc trailStart : UInt64) (D : Dex) (M : Market) (H : PortfolioHeader) (L : Leg) (i slot : UInt64)
  (unpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack input s = .ok (dex, mkt, victim, liqTok, mint, vault, tokProg,
    ix, pid) s)
  (num : Input.numAccounts input s = .ok nAcc s) (mode : loadOptU8 ix.ptr ix.len 1 s = .ok 0 s)
  (qty : loadOptU64 ix.ptr ix.len 2 s = .ok 0 s)
  (checks : AbstractLiqMode1Base.checkDMP dex mkt victim pid s = .ok () s)
  (marketDex : Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch s = .ok () s)
  (victimDex : PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex) PErr.dexMismatch s =
    .ok () s)
  (vaultMint : checkDexVaultAndMint (AccountView.dataPtr dex) mint vault tokProg s = .ok () s)
  (distinct : requireKeyNe (AccountView.keyPtr liqTok) (AccountView.keyPtr vault) PErr.aliasedAccounts s = .ok () s)
  (statusRead : Market.get_status (AccountView.dataPtr mkt) s = .ok STATUS_ACTIVE s)
  (clock : Core.Kernels.getClockSlot s = .ok slot sIn)
  (oracle : checkOracleFresh (AccountView.dataPtr mkt) slot sIn = .ok () sIn)
  (scan : findLegLoop (AccountView.dataPtr victim) M.marketId 0 sIn = .ok i sIn)
  (marketKey : Leg.require_market (legPtrAt (AccountView.dataPtr victim) i) (AccountView.keyPtr mkt) PErr.marketMismatch
    sIn = .ok () sIn)
  (frame : PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim)) (idx : i.toNat < 8)
  (reads : Ctx sIn sIn (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) (legPtrAt
    (AccountView.dataPtr victim) i) D M H L)
  (room : StackRoom sIn 512)
  (trailRun : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr
    victim) (legPtrAt (AccountView.dataPtr victim) i)) → (if (if nAcc > 7 then nAcc - 7 else 0) > 0 then
    AccountView.nextCursor tokProg else pure 0) u = .ok trailStart u)
  (pubkeys : ∀ u, MemStackOr sIn u (Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr
    victim) (legPtrAt (AccountView.dataPtr victim) i)) → readPubkey u (AccountView.ownerPtr mkt) = readPubkey u pid ∧
    u.readU64 (mkt + ABI.accDataLenOffset) = Market.size ∧ readPubkey u (AccountView.keyPtr mkt) = L.market)
  (nonzero : mkt ≠ 0)
  (mktHdr : ∀ x, (inSpan (AccountView.keyPtr mkt) 32 x ∨ inSpan (AccountView.ownerPtr mkt) 32 x ∨ inSpan (mkt +
    ABI.accDataLenOffset) 8 x ∨ inSpan pid 32 x) → ¬ Op17Wall (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) (legPtrAt (AccountView.dataPtr victim) i) x)
  (mktHdrValid : SpanValid (AccountView.keyPtr mkt) 32 ∧ SpanValid (AccountView.ownerPtr mkt) 32 ∧ SpanValid (mkt +
    ABI.accDataLenOffset) 8 ∧ SpanValid pid 32)
  (activeMarket : M.status = STATUS_ACTIVE) (magic : M.magic = MAGIC_MARKET)
  (fresh : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness) (activeLeg : L.active ≠ 0)
  (openLeg : L.side = SIDE_LONG ∨ L.side = SIDE_SHORT) (risk : 0 < L.rawBasis.toNat)
  (liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat)
  (coherent : PortfolioMarginCoherent sIn (AccountView.dataPtr victim)) (fits : SyncFits L M H)
  (totPnl : L.posPnl.toNat ≤ M.totalPosPnl.toNat) (capDex : H.capital.toNat + L.lockedMm.toNat ≤ D.totalCapital.toNat)
  (bufDex : M.buffer.toNat ≤ D.totalBuffer.toNat)
  (insMktFit : M.insurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
  (insDexFit : D.totalInsurance.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
  (realMktFit : M.realizedPool.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
  (resDexFit : D.totalResidual.toNat + M.buffer.toNat + H.capital.toNat + L.lockedMm.toNat < 2 ^ 64)
  (feeLe : M.liqFeeBps.toNat ≤ BPS_DEN.toNat)
  (rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat)
  (balOi : M.oiLong = M.oiShort) (oiLongLe : M.oiLong.toNat ≤ M.rawBasisLong.toNat)
  (oiShortLe : M.oiShort.toNat ≤ M.rawBasisShort.toNat) (count : 1 ≤ M.activeLegs.toNat)
  (mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64)
  (im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64)
  (siblings : ∀ j : UInt64, j.toNat < 8 → j ≠ i → let lj := Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)
    lj.active ≠ 0 → lj.side ≠ SIDE_FLAT → SiblingMarketAt (AccountView.dataPtr dex) (AccountView.dataPtr mkt)
    (AccountView.dataPtr victim) mkt pid slot trailStart (if nAcc > 7 then nAcc - 7 else 0) i j sIn)
  (parse : Input.parseIxOnly input s = .ok (nAcc, dex, ix, pid) s) (ixLen : 1 ≤ ix.len.toNat)
  (opcode : s.readU8 ix.ptr = 12)
/-- Multi-leg Mode 0 liquidation preconditions directly tied to Core's `equity < mm`
(`portfolioEquityNat < portfolioMmNat` across all 8 leg slots) under `PortfolioMarginCoherent`.
Supports arbitrary active legs (`1 ≤ activeLegCount ≤ 8`), trailing markets (`nAcc ≥ 7`),
pending PnL, capital, locked margin, market buffer, and liquidation fee bps. -/
structure MultiLegMode0Conditions (input : Ptr) (s : SvmState) extends MultiLegMode0Wire input s where
  equityBreach : portfolioEquityNat sIn (AccountView.dataPtr victim) < portfolioMmNat sIn (AccountView.dataPtr victim)
  sibCovered : ∀ j : UInt64, j.toNat < 8 → j ≠ i →
    (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).cachedMm.toNat ≤
      (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).lockedMm.toNat +
        (Leg.read sIn (legPtrAt (AccountView.dataPtr victim) j)).posPnl.toNat
  loss : kSideOf L M < L.entryK
  lossCoversMm : L.cachedMm.toNat ≤ legLossNat L M
/-- Exact multi-leg Mode 0 outcome, including strict reduction of `rawBasis` and portfolio
`totalMm`, exact DEX/market/header updates, and preservation of all 7 sibling leg slots. -/
def MultiLegMode0WirePost {input : Ptr} {s : SvmState} (h : MultiLegMode0Wire input s) (t : SvmState) : Prop :=
  let p := AccountView.dataPtr h.victim
  let sf := UInt64.ofNat (legLossNat h.L h.M - (h.L.posPnl.toNat + h.H.capital.toNat + h.L.lockedMm.toNat))
  let chg := minU sf h.M.buffer
  let capDeb := h.H.capital + h.L.lockedMm
  let toWd := decide (h.M.buffer.toNat ≤ sf.toNat)
  let mSettled := lossMkt h.M h.L.posPnl chg capDeb toWd
  1 ≤ activeLegCount h.sIn p ∧ activeLegCount h.sIn p ≤ 8 ∧ activeLegCount t p + 1 = activeLegCount h.sIn p ∧
  Dex.read t (AccountView.dataPtr h.dex) = lossDex h.D h.M chg capDeb ∧
  (∃ eff, Market.read t (AccountView.dataPtr h.mkt) =
    { (if toWd then closeWdM mSettled h.L.side h.L.rawBasis else adlActiveM mSettled h.L.side h.L.rawBasis eff) with
      activeLegs := h.M.activeLegs - 1 }) ∧
  PortfolioHeader.read t p =
    { h.H with totalMm := if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0
               totalIm := if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0
               capital := 0, totalLockedMm := h.H.totalLockedMm - h.L.lockedMm } ∧
  (PortfolioHeader.read t p).totalMm.toNat < h.H.totalMm.toNat ∧ Leg.read t (legPtrAt p h.i) = zeroLeg ∧
  (Leg.read t (legPtrAt p h.i)).rawBasis.toNat < h.L.rawBasis.toNat ∧
  (∀ j : UInt64, j.toNat < 8 → j ≠ h.i → Leg.read t (legPtrAt p j) = Leg.read h.sIn (legPtrAt p j))
/-- `MultiLegMode0WirePost` for the sibling-covered Mode 0 premises. -/
def MultiLegMode0Post {input : Ptr} {s : SvmState} (h : MultiLegMode0Conditions input s) (t : SvmState) : Prop :=
  MultiLegMode0WirePost h.toMultiLegMode0Wire t
/-- Core multi-leg Mode 0 preconditions keyed directly to positive target `cachedMm` and positive
live settlement shortfall (`L.posPnl + H.capital + L.lockedMm < legLossNat L M`). Shared between
`AbstractLiqMultiExistsI.multiLeg_mode0_constructive_framed` and
`AbstractLiqMultiCompleteA.multiLeg_mode0_constructive_framed`. -/
structure MultiLegMode0Core (input : Ptr) (s : SvmState) extends MultiLegMode0Wire input s where
  cachedPositive : 0 < L.cachedMm.toNat
  shortfallPos : L.posPnl.toNat + H.capital.toNat + L.lockedMm.toNat < legLossNat L M
def MultiLegMode0CorePost {input : Ptr} {s : SvmState} (h : MultiLegMode0Core input s) (t : SvmState) : Prop :=
  MultiLegMode0WirePost h.toMultiLegMode0Wire t
theorem multiLeg_mode0_core_wire_prefix {input : Ptr} {s : SvmState} (h : MultiLegMode0Core input s)
    {sf : UInt64} {t post : SvmState} {D' : Dex} {M' : Market} {nM nI : UInt64} (positive : sf > 0)
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
      h.i h.slot true h.sIn = .ok sf t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
      (legPtrAt (AccountView.dataPtr h.victim) h.i) D' M'
      { h.H with totalMm := (if h.H.totalMm ≥ h.L.cachedMm then h.H.totalMm - h.L.cachedMm else 0) + nM
                 totalIm := (if h.H.totalIm ≥ h.L.cachedIm then h.H.totalIm - h.L.cachedIm else 0) + nI
                 capital := 0, totalLockedMm := h.H.totalLockedMm - h.L.lockedMm }
      { h.L with entryK := kSideOf h.L h.M, posPnl := 0, cachedMm := nM, cachedIm := nI, lockedMm := 0,
                 lastRefreshSlot := h.slot, bankruptMark := 0,
                 postOracle := if h.M.lastOracleSlot == h.slot then 1 else 0 })
    (next : (do
      let ctx ← multiLegMode0Setup h.mkt h.pid h.tokProg h.nAcc
      checkAllLegsFreshLoop (AccountView.dataPtr h.victim) ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt (AccountView.dataPtr h.victim) h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim) h.i h.L.side
          h.L.rawBasis h.slot)) t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sfBool := decide_eq_true positive
  have sideBool : (h.L.side != SIDE_FLAT) = true := by
    rcases h.openLeg with e | e
    all_goals simp [e, SIDE_LONG, SIDE_SHORT, SIDE_FLAT]
  have rawBool : decide (h.L.rawBasis > 0) = true := decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.risk)
  have oiRun := TypedMultiMarketOutageExit.load_sideSel h.sIn (AccountView.dataPtr h.mkt) h.L.side Market.oiLongOff
    Market.oiShortOff h.M.oiLong h.M.oiShort (congrArg Market.oiLong h.reads.rm) (congrArg Market.oiShort h.reads.rm)
  refine bind_step h.unpack (bind_step h.num (bind_step h.mode (bind_step (guard (by decide)) (bind_step h.qty
    (bind_step h.checks (bind_step h.marketDex (bind_step h.victimDex (bind_step h.vaultMint (bind_step h.distinct
    (bind_step h.statusRead (bind_step (guard (by decide)) (bind_step h.clock (bind_step h.oracle
    (bind_step (fieldRun Market.marketId h.reads.rm) (bind_step h.scan
    (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.idx))) (bind_step h.marketKey
    (bind_step (fieldRun Leg.side h.reads.rl) (bind_step (fieldRun Leg.rawBasis h.reads.rl)
    (bind_step (guard (by simp [sideBool, rawBool])) (bind_step oiRun
    (bind_step (guard (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr h.liveOi))) (bind_step settle
    (bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))))))))))))))))))))))))))
  simp only [sfBool, Bool.true_or, ↓reduceIte, UInt64.sub_self, (show ((0 : UInt8) == 1) = false from rfl),
    Bool.false_eq_true]
  refine (Eq.mp ?_ next)
  simp only [multiLegMode0Setup, TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen, TypedLiqPhases.mode0Phase,
    TypedLiqPhases.adlActive, bind_assoc, pure_bind, sfBool, Bool.true_or, ↓reduceIte,
    (show ((0 : UInt8) == 1) = false from rfl), (show ¬ (0 : UInt64) > 0 by decide), TypedLiqPhases.ite_bind_solana]

end Percolator.Verify.AbstractLiqMultiExistsH

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqMultiExistsH."
