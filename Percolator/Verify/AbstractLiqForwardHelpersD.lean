import Percolator.Verify.AbstractLiqForwardHelpersC
namespace Percolator.Verify.AbstractLiqForwardHelpers
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedGeneralLiveness
open LeanSVM.Verify.TxForward LeanSVM.Verify.WireAuto
open LeanSVM.Verify.TxCommitFrame
private theorem run_congr {α : Type} {f g : SolanaM α} {s t : SvmState} {a : α}
    (eq : f = g) (run : g s = .ok a t) : f s = .ok a t := eq ▸ run
/-- Forward ABI/settlement prefix. This is a composition rule: callers construct the settlement
and the remaining phases separately, so neither a handler nor a dispatch result is a hypothesis. -/
theorem mode0_wire_prefix {input : Ptr} {s : SvmState} (h : Mode0Conditions input s)
    {sf : UInt64} {t post : SvmState} {nM nI : UInt64} (positive : sf > 0)
    (settle : settleAndRefreshLeg (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) h.i h.slot true h.sIn = .ok sf t)
    (ct : Ctx h.sIn t (AccountView.dataPtr h.dex) (AccountView.dataPtr h.mkt)
      (AccountView.dataPtr h.victim) (legPtrAt (AccountView.dataPtr h.victim) h.i) h.D
      { h.M with status := STATUS_WINDDOWN } (settledHeader h.H h.L nM nI) (settledLeg h.L h.M h.slot nM nI))
    (next : (do
      let ctx ← freshSetup h.mkt h.pid 0 0
      checkAllLegsFreshLoop (AccountView.dataPtr h.victim) ctx h.slot 0 false
      TypedLiqPhases.liqPostFresh h.dex h.mkt h.victim h.liqTok h.mint h.vault h.tokProg
        (legPtrAt (AccountView.dataPtr h.victim) h.i) 0 h.L.rawBasis 0 0 0 nM sf 0 h.L.side
        (TypedLiqPhases.mode0Phase (AccountView.dataPtr h.mkt) (AccountView.dataPtr h.victim)
          h.i h.L.side h.L.rawBasis h.slot)) t = .ok () post) :
    Core.TradeAndLiqOps.handleLiquidate input s = .ok () post := by
  have sfBool := decide_eq_true positive
  have sideBool := bne_iff_ne.mpr h.openLeg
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
  simp only [sfBool, Bool.true_or, ↓reduceIte, UInt64.sub_self,
    (show ((0 : UInt8) == 1) = false from rfl), Bool.false_eq_true, (show ¬ (7 : UInt64) > 7 by decide)]
  refine run_congr ?_ next
  simp only [freshSetup, TypedLiqPhases.liqPostFresh, TypedLiqPhases.liqFeeThen,
    TypedLiqPhases.mode0Phase, TypedLiqPhases.adlActive, bind_assoc, pure_bind, sfBool,
    Bool.true_or, ↓reduceIte, (show ((0 : UInt8) == 1) = false from rfl),
    (show ¬ (0 : UInt64) > 0 by decide), settledHeader, settledLeg,
    TypedLiqPhases.ite_bind_solana]
  all_goals rfl
/-- Data-only hypotheses of the constructive, unsigned Op 13 exit. -/
structure DeadConditions (c : Chain) (pid dexKey mktKey pflKey : Pubkey) where
  d : ChainAcct
  m : ChainAcct
  f : ChainAcct
  bounds : AgaveTxBounds c (op17Metas dexKey mktKey pflKey) [] clearDeadIx
  distinct : [dexKey, mktKey, pflKey].Nodup
  hd : c.accts dexKey = some d
  hm : c.accts mktKey = some m
  hf : c.accts pflKey = some f
  owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid
  size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat
  magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧
      (Market.readBytes m.data).magic = MAGIC_MARKET ∧ (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO
  linked : (Market.readBytes m.data).dex = dexKey ∧ (PortfolioHeader.readBytes f.data).dex = dexKey
  live : (Market.readBytes m.data).status = STATUS_ACTIVE ∨ (Market.readBytes m.data).status = STATUS_WINDDOWN
  idx : UInt64
  idxLt : idx.toNat < 8
  first : ∀ j < idx.toNat, let l := portfolioLayout.readSlotBytes f.data j
      l.active = 0 ∨ l.marketId ≠ (Market.readBytes m.data).marketId
  target : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.active ≠ 0 ∧ l.marketId = (Market.readBytes m.data).marketId ∧ l.market = mktKey ∧
        l.side ≠ SIDE_FLAT ∧ 0 < l.rawBasis.toNat
  settled : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.entryK = (if l.side = SIDE_LONG then (Market.readBytes m.data).kLong
        else (Market.readBytes m.data).kShort) ∧ l.posPnl = 0
  zeroOi : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      (if l.side = SIDE_LONG then (Market.readBytes m.data).oiLong
        else (Market.readBytes m.data).oiShort) = 0
  rawFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      l.rawBasis.toNat ≤ (if l.side = SIDE_LONG then (Market.readBytes m.data).rawBasisLong
        else (Market.readBytes m.data).rawBasisShort).toNat
  legsLeft : 0 < (Market.readBytes m.data).activeLegs.toNat
  mmFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalMm ≥ l.cachedMm then h.totalMm - l.cachedMm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64
  imFits : let l := portfolioLayout.readSlotBytes f.data idx.toNat
      let h := PortfolioHeader.readBytes f.data
      (if h.totalIm ≥ l.cachedIm then h.totalIm - l.cachedIm else 0).toNat +
        (Market.readBytes m.data).minMm.toNat < 2 ^ 64
  lockFits : (portfolioLayout.readSlotBytes f.data idx.toNat).lockedMm.toNat ≤
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat
  capFits : (PortfolioHeader.readBytes f.data).capital.toNat +
      (PortfolioHeader.readBytes f.data).totalLockedMm.toNat < 2 ^ 64
/-- Pure economic premises, independent of transaction memory. -/
structure Mode0Data (M : Market) (H : PortfolioHeader) (L : Leg) (slot : UInt64) : Prop where
  activeMarket : M.status = STATUS_ACTIVE
  activeLeg : L.active ≠ 0
  openLeg : L.side ≠ SIDE_FLAT
  risk : 0 < L.rawBasis.toNat
  liveOi : 0 < (if L.side = SIDE_LONG then M.oiLong else M.oiShort).toNat
  loss : kSideOf L M < L.entryK
  noPnl : L.posPnl = 0
  noCapital : H.capital = 0
  noLock : L.lockedMm = 0
  noBuffer : M.buffer = 0
  noFee : M.liqFeeBps = 0
  fits : SyncFits L M H
  positiveLoss : 0 < min (2 ^ 64 - 1)
    ((L.rawBasis.toNat * (L.entryK - kSideOf L M).toNat +
      (POS_SCALE * K_SCALE).toNat - 1) / (POS_SCALE * K_SCALE).toNat)
  rawFits : L.rawBasis.toNat ≤ (if L.side = SIDE_LONG then M.rawBasisLong else M.rawBasisShort).toNat
  count : 1 ≤ M.activeLegs.toNat
  mm : (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0).toNat + M.minMm.toNat < 2 ^ 64
  im : (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0).toNat + M.minMm.toNat < 2 ^ 64
  oracle : (if slot ≥ M.lastOracleSlot then slot - M.lastOracleSlot else 0) ≤ M.maxStaleness
/-- Program-id bytes lie beyond every account data allocation. -/
theorem bundle_progId_stable {c metas sg ix pid n} (b : TxSlotBundle c metas sg ix pid n)
    {s : SvmState} {dirty : List Nat} (fr : MemStackOr b.sPre s (b.inDirtyDataSlots dirty))
    {i : Fin n} (nd : b.nonDup i = true) : readPubkey s b.progIdPtr = pid := by
  have bounds := b.disj_progId nd
  have info := b.slot_info nd
  have vp : SpanValid b.progIdPtr 32 := ⟨by
    have : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    omega, by change b.progIdPtr.toNat + 32 < 2 ^ 64
              omega⟩
  have eq := fr.readPubkey_outside vp (off := 0) (by decide) (by
    rintro x hx ⟨j, _, nj, hj⟩
    have bj := b.disj_progId nj
    have ij := b.slot_info nj
    have dp := dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
    simp only [u64_add_0] at hx
    change b.progIdPtr.toNat ≤ x.toNat ∧ x.toNat < b.progIdPtr.toNat + 32 at hx
    change (b.dataPtr j.val).toNat ≤ x.toNat ∧ x.toNat < _ at hj
    change (b.dataPtr j.val).toNat = _ at dp
    omega)
  rw [u64_add_0] at eq
  exact eq.trans b.lift_progId
/-- The three typed data regions inherit the canonical bundle's account separation. -/
theorem mode0_bundle_frame {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (ds : Dex.size.toNat ≤ (b.acct 0).data.size)
    (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size) :
    PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) :=
  ⟨(ConstructiveChainAuto.slotFacts b (by decide) (nd 0)).spanValid ds,
    (ConstructiveChainAuto.slotFacts b (by decide) (nd 1)).spanValid ms,
    (ConstructiveChainAuto.slotFacts b (by decide) (nd 2)).spanValid fs,
    b.lift_disj_data (i := 0) (j := 1) (by decide) (nd 0) (nd 1) ds ms,
    b.lift_disj_data (i := 0) (j := 2) (by decide) (nd 0) (nd 2) ds fs,
    b.lift_disj_data (i := 1) (j := 2) (by decide) (nd 1) (nd 2) ms fs⟩
/-- Account checks for the three typed records, without requiring any signature. -/
theorem mode0_bundle_checks {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (wr : ∀ j : Fin 7, j.val < 3 → metaIsWritable metas (b.key j) = true)
    {d m f : ChainAcct} (hd : c.accts (b.key 0) = some d) (hm : c.accts (b.key 1) = some m)
    (hf : c.accts (b.key 2) = some f) (owner : d.owner = pid ∧ m.owner = pid ∧ f.owner = pid)
    (size : d.data.size = Dex.size.toNat ∧ m.data.size = Market.size.toNat ∧
      f.data.size = portfolioLayout.totalSize.toNat)
    (magic : (Dex.readBytes d.data).magic = MAGIC_DEX ∧ (Market.readBytes m.data).magic = MAGIC_MARKET ∧
      (PortfolioHeader.readBytes f.data).magic = MAGIC_PORTFOLIO) :
    AbstractLiqMode1Base.checkDMP (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) b.progIdPtr b.sPre = .ok () b.sPre := by
  unfold AbstractLiqMode1Base.checkDMP AbstractTradeWire1.DMPChecks
  exact bind_step (writable b (i := 0) (nd 0) (wr 0 (by decide)))
    (bind_step (writable b (i := 1) (nd 1) (wr 1 (by decide)))
    (bind_step (writable b (i := 2) (nd 2) (wr 2 (by decide)))
    (bind_step (owned_magic b (i := 0) (nd 0) hd owner.1 size.1 (by decide) magic.1)
    (bind_step (owned_magic b (i := 1) (nd 1) hm owner.2.1 size.2.1 (by decide) magic.2.1)
      (owned_magic b (i := 2) (nd 2) hf owner.2.2 size.2.2 (by decide) magic.2.2)))))
/-- Vault validation uses only the three canonical keys and the DEX's immutable links. -/
theorem mode0_bundle_vault {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) {D : Dex} (rd : Dex.read b.sPre (b.dataPtr 0) = D)
    (mint : D.quoteMint = b.key 4) (vault : D.vaultPda = b.key 5)
    (token : b.key 6 = LeanSVM.Verify.splTokenProgId)
    (mintOwner : (b.acct 4).owner = b.key 6) (vaultOwner : (b.acct 5).owner = b.key 6) :
    checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6) b.sPre = .ok () b.sPre := by
  have key (j : Fin 7) := b.lift_read_keyPtr (i := j) (nd j)
  unfold checkDexVaultAndMint
  refine bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (nd 6)).2.2.1, rfl⟩) ?_
  refine bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (nd 4)).2.2.1, rfl⟩) ?_
  refine bind_step ((AccountView.requireNonDup_ok_iff ..).mpr ⟨(b.slot_info (nd 5)).2.2.1, rfl⟩) ?_
  refine bind_step ((AbstractVaultSpecs.kernel_checkToken_iff ..).mpr ⟨Or.inl ((key 6).trans token), rfl⟩) ?_
  refine bind_step ((requireKeyEq_ok_iff ..).mpr
    ⟨(key 4).trans (mint.symm.trans (congrArg Dex.quoteMint rd).symm), rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr
      ⟨(key 5).trans (vault.symm.trans (congrArg Dex.vaultPda rd).symm), rfl⟩) ?_)
  exact bind_step ((requireKeyEq_ok_iff ..).mpr
    ⟨(b.slot_info (nd 4)).2.2.2.2.1.trans (mintOwner.trans (key 6).symm), rfl⟩)
    ((requireKeyEq_ok_iff ..).mpr
      ⟨(b.slot_info (nd 5)).2.2.2.2.1.trans (vaultOwner.trans (key 6).symm), rfl⟩)
/-- Lift the liquidation footprint into the three changed data slots of a seven-account bundle. -/
theorem mode0_wall_slots {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat ≤ (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size) {idx : UInt64} (hi : idx.toNat < 8)
    {x : Ptr} (hx : Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) idx) x) :
    b.inDirtyDataSlots [0, 1, 2] x := by
  change dirtyData b [0, 1, 2] x
  rcases hx with hd | hm | hp | hl
  · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hd
  · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hm
  · exact in_dirtyData_base (i := 2) (by decide) (nd 2)
      (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) hp
  · apply in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs (Nat.le_add_right ..))
    change (legPtrAt (b.dataPtr 2) idx).toNat ≤ x.toNat ∧
      x.toNat < (legPtrAt (b.dataPtr 2) idx).toNat + 104 at hl
    rw [legPtrAt_toNat pf hi] at hl
    change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
    omega
/-- A seven-slot bundle supplies the settled live leg from its one-element stack array. -/
theorem mode0_bundle_supplied {c metas sg ix pid} (b : TxSlotBundle c metas sg ix pid 7)
    (nd : ∀ j, b.nonDup j = true) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (ds : Dex.size.toNat ≤ (b.acct 0).data.size) (ms : Market.size.toNat = (b.acct 1).data.size)
    (fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size)
    (own : (b.acct 1).owner = pid) {sIn : SvmState}
    (clock : MemStackOr b.sPre sIn (fun _ => False)) {D M H L i slot}
    (hi : i.toNat < 8) (key : L.market = b.key 1) (magic : M.magic = MAGIC_MARKET)
    (h : Mode0Data M H L slot) (t : SvmState) (nM nI : UInt64) (room : StackRoom t 208)
    (ct : Ctx sIn t (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i)
      D { M with status := STATUS_WINDDOWN } (settledHeader H L nM nI) (settledLeg L M slot nM nI))
    (mm : nM.toNat = newMarginNat L M M.mmBps) (im : nI.toNat = newMarginNat L M M.imBps) :
    let a := freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t
    Nonempty (SuppliedLiveLeg (b.dataPtr 2) (legPtrAt (b.dataPtr 2) i) a.stackSp slot a) := by
  obtain ⟨_, _, _, amem⟩ := freshSetup_exists (b.slotPtr 1) b.progIdPtr 0 0 t (room.mono (by omega))
  obtain ⟨rpid, rarr, rcount, rmarket⟩ := freshSetup_reads (b.slotPtr 1) b.progIdPtr t room
  dsimp only
  generalize freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t = a at amem rpid rarr rcount rmarket ⊢
  have ca := ct.stackOnly (s' := a) (pf.leg hi) amem
  have writes : MemStackOr b.sPre a (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clock ((op17_wall_of_ctx (pf.leg hi) ca).weaken fun _ =>
      mode0_wall_slots b nd pf ds (Nat.le_of_eq ms) fs hi)
  have hdr := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots writes (nd 1))
  have prog := bundle_progId_stable b writes (nd 1)
  have nz : b.slotPtr 1 ≠ 0 := fun hz =>
    absurd (hz ▸ (b.slot_info (nd 1)).1 : ACC_MEM_LO.toNat ≤ (0 : UInt64).toNat) (by decide)
  have rM : Market.read a (AccountView.dataPtr (b.slotPtr 1)) = { M with status := STATUS_WINDDOWN } := ca.rm
  have fits : SyncFits (settledLeg L M slot nM nI) { M with status := STATUS_WINDDOWN }
      (settledHeader H L nM nI) := by
    have bm := tot_back (if H.totalMm ≥ L.cachedMm then H.totalMm - L.cachedMm else 0) nM
      (mm ▸ h.fits.2.2.2.2.2.1)
    have bi := tot_back (if H.totalIm ≥ L.cachedIm then H.totalIm - L.cachedIm else 0) nI
      (im ▸ h.fits.2.2.2.2.2.2.1)
    refine ⟨h.fits.1, h.fits.2.1, h.fits.2.2.1, h.fits.2.2.2.1, h.fits.2.2.2.2.1,
      bm.symm ▸ h.fits.2.2.2.2.2.1, bi.symm ▸ h.fits.2.2.2.2.2.2.1, Nat.zero_le _, ?_⟩
    simpa only [settledHeader, UInt64.toNat_zero, Nat.zero_add, h.noCapital] using h.fits.2.2.2.2.2.2.2.2
  refine ⟨⟨b.slotPtr 1, b.slotPtr 1, ?_, Or.inl ⟨nz, rfl⟩, nz, (pf.leg hi).vl,
    rpid ▸ hdr.2.1.trans (own.trans prog.symm), hdr.2.2.1.trans (ms ▸ UInt64.ofNat_toNat),
    (congrArg Market.magic rM).trans magic, ca.rl ▸ h.openLeg, ca.rl ▸ h.risk, ca.rl ▸ rfl, ca.rl ▸ rM ▸ rfl,
    rM ▸ h.oracle, ?_, ca.rl ▸ rM ▸ mm, ca.rl ▸ rM ▸ ca.rh ▸ fits⟩⟩
  · rw [rcount, rarr, ite_eq_left (by decide), findMktInArrLoop]
    simp only [show (0 : UInt64) < 1 from by decide, ↓reduceDIte]
    refine bind_step (a := b.slotPtr 1) (t := a) ?_ ?_
    · simpa only [loadU64, rawLoadU64, UInt64.zero_mul, u64_add_0] using congrArg (fun x => SvmStep.ok x a) rmarket
    · exact bind_step (fwd_pubkeyEq_true _ _ a
        (hdr.1.trans (key.symm.trans (congrArg Leg.market ca.rl).symm))).run rfl
  · simp only [ca.rl, rM, settledLeg]
    by_cases eq : M.lastOracleSlot = slot
    · simp only [eq, beq_self_eq_true, ↓reduceIte, Bool.or_true]
    · simp only [beq_false_of_ne eq, bne_iff_ne.mpr eq, Bool.true_or]
end Percolator.Verify.AbstractLiqForwardHelpers
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLiqForwardHelpers."
