/-
  Issue #161 (Constructive Tx 2 Execution Step, `defaultCpiHandler`):
  Proves Bob's opposite-side mode-0 bankruptcy execution (`oiLong: 800_000 -> 600_000`,
  `buffer: 1000 -> 900`, `status = STATUS_ACTIVE`) symbolically on an abstract chain `c1`.
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx2Prep
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx2Step

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedLiqMode1Chain Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessDecode
open Percolator.Verify.TypedLiqSameMktWitnessTx1Prep Percolator.Verify.TypedLiqSameMktWitnessTx1
open Percolator.Verify.TypedLiqSameMktWitnessTx2Prep

attribute [local irreducible] serializeTx

def mkB2 (c1 : Chain) (hB2 : AgaveTxBounds c1 wMetas2 wSg2 wIx2) :
    TxSlotBundle c1 wMetas2 wSg2 wIx2 wProgId 7 :=
  mkCanonBundle (k := 7) hB2 (by decide)

theorem mkB2_nonDup (c1 : Chain) (hB2 : AgaveTxBounds c1 wMetas2 wSg2 wIx2) (j : Fin 7) :
    (mkB2 c1 hB2).nonDup j = true := by
  have keysN : (wMetas2.map TxAccMeta.key).Nodup := by decide
  simp only [mkB2, mkCanonBundle, Bool.not_eq_true']
  exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c1 _ _ keysN j.val (Nat.lt_of_lt_of_le j.isLt (by decide))

theorem mkB2_writable (c1 : Chain) (hB2 : AgaveTxBounds c1 wMetas2 wSg2 wIx2)
    (j : Fin 7) (hj : j.val ∈ [0, 1, 2, 3, 5]) :
    metaIsWritable wMetas2 ((mkB2 c1 hB2).key j) = true := by
  apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt (mkB2 c1 hB2).hLen)
  match j with
  | 0 | 1 | 2 | 3 | 5 => rfl
  | 4 | 6 => exact absurd hj (by decide)

private theorem freshSetup_bind {α : Type} (mkt pid ts tc : Ptr) (k : Ptr → SolanaM α) (s : SvmState) :
    (do let mktArr ← stackAlloc 8
        storeU64 mktArr 0 mkt
        let freshCtx ← stackAlloc 40
        storeU64 freshCtx 0 pid
        storeU64 freshCtx 8 mktArr
        storeU64 freshCtx 16 1
        storeU64 freshCtx 24 ts
        storeU64 freshCtx 32 tc
        k freshCtx) s = (freshSetup mkt pid ts tc >>= k) s := by
  simp only [freshSetup, bind_assoc, pure_bind]

private theorem adlActiveK_eq_bind (mData : Ptr) (side : UInt8) (rawClose : UInt64) (k : SolanaM Unit) :
    TypedLiqPhases.adlActiveK mData side rawClose k =
      (TypedLiqPhases.adlActive mData side rawClose >>= fun _ => k) := by
  unfold TypedLiqPhases.adlActiveK TypedLiqPhases.adlActive
  simp only [bind_assoc, TypedLiqPhases.ite_bind_solana]

theorem tx2_exec_on_chain (c1 : Chain)
    (hB2 : AgaveTxBounds c1 wMetas2 wSg2 wIx2) (hSlot1 : c1.slot = 100)
    (hDex1 : c1.accts wDexKey = some ⟨wDexKey, wProgId, 1000000, wDexData, false⟩)
    {m1 : ChainAcct} (hm1 : c1.accts wMktKey = some m1) (hm1Own : m1.owner = wProgId)
    (hm1Sz : m1.data.size = Market.size.toNat) (hm1Rd : Market.readBytes m1.data = bumped wM1Val)
    (hBob1 : c1.accts wBobKey = some ⟨wBobKey, wProgId, 1000000, wBobData, false⟩)
    (hVault1 : c1.accts wVaultKey = some ⟨wVaultKey, splTokenProgId, 1000000, wZeros 165, false⟩)
    (hMint1 : c1.accts wMintKey = some ⟨wMintKey, splTokenProgId, 1000000, wZeros 82, false⟩) :
    ∃ sPost,
      Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
        (serializeTxWithCpi c1 wMetas2 wSg2 wIx2 wProgId defaultCpiHandler) = .ok () sPost ∧
      MemStackOr (mkB2 c1 hB2).sPre sPost ((mkB2 c1 hB2).inDirtyDataSlots [0, 1, 2]) ∧
      Dex.read sPost ((mkB2 c1 hB2).dataPtr 0) = wD2Val ∧
      Market.read sPost ((mkB2 c1 hB2).dataPtr 1) = wM2Post := by
  have hD := wDecode0
  let b := mkB2 c1 hB2
  have nd := mkB2_nonDup c1 hB2
  have wr := mkB2_writable c1 hB2
  have ad := slot_acct b (i := 0) hDex1
  have am := slot_acct b (i := 1) hm1
  have af := slot_acct b (i := 2) hBob1
  have hSz0 : wDexData.size = Dex.size.toNat ∧ wBobData.size = portfolioLayout.totalSize.toNat :=
    ⟨by decide +kernel, by decide +kernel⟩
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by
    rw [ad, hSz0.1]
    exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by
    rw [am, hm1Sz]
    exact Nat.le_refl _
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    rw [af, hSz0.2]
    exact Nat.le_refl _
  have facts (j : Fin 7) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have pf := mode0_bundle_frame b nd ds ms fs
  have rd : Dex.read b.sPre (b.dataPtr 0) = wD1Val :=
    ((facts 0).readStruct (svm_codec Dex) ds).trans (by
      rw [ad]
      exact hD.1)
  have rm : Market.read b.sPre (b.dataPtr 1) = bumped wM1Val :=
    ((facts 1).readStruct (svm_codec Market) ms).trans (by
      rw [am]
      exact hm1Rd)
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = wB1Val :=
    ((facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans (by
      rw [af]
      exact hD.2.2.2.2.2.1)
  have leg (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes wBobData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      wD1Val (bumped wM1Val) wB1Val wBL1Val :=
    let c0 := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      wD1Val (bumped wM1Val) wB1Val wBL1Val from ⟨rd, rm, rh, (leg 0 (by decide)).trans hD.2.2.2.2.2.2.1,
      MemStackOr.refl _ _⟩).stackOnly (pf.leg (by decide)) clockFrame
    ⟨c0.rd, c0.rm, c0.rh, c0.rl, MemStackOr.refl _ _⟩
  have legs (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = default := by
    have h0 : 0 < j.toNat := Nat.pos_of_ne_zero fun h => hne (UInt64.toNat_inj.mp h)
    exact ((leg_read_of_frame pf.vp hj clockFrame).trans (leg j hj)).trans
      (by simpa [Nat.sub_add_cancel h0] using hD.2.2.2.2.2.2.2.2.2 ⟨j.toNat - 1, by omega⟩)
  have key (j : Fin 7) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val)) = b.key j :=
    b.lift_read_keyPtr (i := j) (nd j)
  have f0 := pf.leg (by decide : (0 : UInt64).toNat < 8)
  have roomClk : StackRoom clk 1024 := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
  obtain ⟨t, settle, ct, stSet⟩ := bob_settle_ok pf ctx (roomClk.mono (by omega))
  have roomT : StackRoom t 968 := stSet.room_after roomClk
  obtain ⟨_, nz, ast, amem⟩ := freshSetup_exists (b.slotPtr 1) b.progIdPtr 0 0 t (roomT.mono (by omega))
  have ca := ct.stackOnly f0 amem
  have aroom : StackRoom (freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t) 920 := ast.room_after roomT
  obtain ⟨r0, r1, r2, r3⟩ := freshSetup_reads (b.slotPtr 1) b.progIdPtr t (roomT.mono (by omega))
  have wall012 {u : SvmState} (hW : MemStackOr clk u
      (Op17Wall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0))) :
      MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2]) :=
    MemStackOr.stack_then clockFrame (hW.weaken fun x hx => by
      change dirtyData b [0, 1, 2] x
      rcases hx with hd | hm | hp | hl
      · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hd
      · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hm
      · exact in_dirtyData_base (i := 2) (by decide) (nd 2)
          (Nat.le_trans (by decide) (Nat.le_trans fs (Nat.le_add_right ..))) hp
      · apply in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs (Nat.le_add_right ..))
        change (legPtrAt (b.dataPtr 2) 0).toNat ≤ x.toNat ∧ x.toNat < (legPtrAt (b.dataPtr 2) 0).toNat + 104 at hl
        rw [legPtrAt_toNat pf (by decide)] at hl
        have h0 : (0 : UInt64).toNat = 0 := rfl
        change (b.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 2).toNat + 976
        omega)
  have hLca := wall012 (op17_wall_of_ctx f0 ca)
  have hdr1 := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots hLca (nd 1))
  have prog1 := bundle_progId_stable b hLca (nd 1)
  rw [am] at hdr1
  have hMktNz : b.slotPtr 1 ≠ 0 := fun h0 => by
    have hLo := (b.slot_info (nd 1)).1
    change ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat at hLo
    rw [h0] at hLo
    exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) hLo
  have factsT := liveFacts ca f0.vl (pid := (freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t).readU64
      (freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t).stackSp) (slot := 100)
    (by
      rw [r0]
      exact hdr1.2.1.trans (hm1Own.trans prog1.symm))
    (hdr1.2.2.1.trans (by rw [hm1Sz, UInt64.ofNat_toNat])) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide) (by decide)
  have suppliedT := suppliedOf (b.slotPtr 1) hMktNz factsT r2 r1 r3 (hdr1.1.trans (congrArg Leg.market ca.rl).symm)
  obtain ⟨sB, fresh, cb, broom⟩ := checkAllLegsFreshLoop_single_live_exists pf (by decide) ca _ 100 nz
    (aroom.mono (by omega)) rfl (fun j hj ne => by
      rw [legs j hj ne]
      decide) suppliedT
  obtain ⟨eff, sE, effRun, effVal, effStep⟩ := sideEffQty_exists cb.rm { wBL1Val with entryK := K_ZERO }
    (by decide) (by decide) (broom.mono (by omega))
  have ce := cb.stackOnly f0 effStep.2.1
  have eroom : StackRoom sE 72 := effStep.1.room_after (broom.mono (by omega))
  have hEff200 : eff = 200000 := UInt64.toNat_inj.mp (effVal.trans (by decide))
  subst hEff200
  obtain ⟨notional, sV, notRun, _, _, notStep, notMem, _⟩ :=
    mulDiv64Ceil_succeeds_full 200000 wM2Settle.markPrice POS_SCALE sE (by decide) (by decide) (eroom.mono (by omega))
  have cv := ce.stackOnly f0 (memStackOr_false_of_stack notMem)
  have bstep := TypedTradeWire3.checkAllLegsFreshLoop_stepB pf _ 100 0 false (aroom.mono (by decide)) fresh
  have b192 : StackStep (freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t) sB 192 := bstep.1.1
  have vroom : StackRoom sV 640 := (b192.trans (effStep.1.trans notStep)).room_after (aroom.mono (by decide))
  obtain ⟨sA, hAdl, cA, stA⟩ := bob_adl_ok pf cv (vroom.mono (by omega))
  have aroom2 : StackRoom sA 592 := stA.room_after vroom
  obtain ⟨sPost, hDeb, hDexPost, hMktPost, _, _, _, hWallDeb⟩ :=
    debitFreeK_settled_exists pf (by decide) 100 cA (aroom2.mono (by omega)) (by decide) rfl rfl (by decide)
      (by decide) (by decide) (by decide)
  refine ⟨sPost, ?_, wall012 hWallDeb, hDexPost, hMktPost⟩
  rw [serializeTxWithCpi_default]
  change Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost
  unfold Core.TradeAndLiqOps.handleLiquidate
  have hUnpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ixSlice b, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.LiquidateBaseAccs.unpack
    exact bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
  have hNum : Input.numAccounts ACC_MEM_LO b.sPre = .ok 7 b.sPre :=
    congrArg (fun x => SvmStep.ok x b.sPre)
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, show wMetas2.length = 7 from rfl,
          show UInt64.ofNat 7 = 7 from rfl] using b.validInput.numAccsEq)
  have hMode : loadOptU8 (ixSlice b).ptr (ixSlice b).len 1 b.sPre = .ok 0 b.sPre := by
    unfold loadOptU8
    exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
  have hQty : loadOptU64 (ixSlice b).ptr (ixSlice b).len 2 b.sPre = .ok 0 b.sPre := by
    unfold loadOptU64
    exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
  have hChk := mode0_bundle_checks b nd (fun j hj => wr j (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false]
      omega))
    hDex1 hm1 hBob1 ⟨rfl, hm1Own, rfl⟩ ⟨hSz0.1, hm1Sz, hSz0.2⟩
    ⟨hD.1 ▸ rfl, hm1Rd ▸ rfl, hD.2.2.2.2.2.1 ▸ rfl⟩
  have hMDex : Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch b.sPre =
      .ok () b.sPre :=
    (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans ((show (bumped wM1Val).dex = b.key 0 from rfl).trans (key 0).symm), rfl⟩
  have hVDex : PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0))
      PErr.dexMismatch b.sPre = .ok () b.sPre :=
    (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans ((show wB1Val.dex = b.key 0 from rfl).trans (key 0).symm), rfl⟩
  have hVault := mode0_bundle_vault b nd rd rfl rfl rfl
    (by
      change (c1.acctOrEmpty wMintKey).owner = splTokenProgId
      unfold Chain.acctOrEmpty
      rw [hMint1])
    ((slot_acct b (i := 5) hVault1) ▸ rfl)
  have hDist : requireKeyNe (AccountView.keyPtr (b.slotPtr 3)) (AccountView.keyPtr (b.slotPtr 5))
      PErr.aliasedAccounts b.sPre = .ok () b.sPre :=
    (requireKeyNe_ok_iff ..).mpr ⟨fun eq => b.key_ne (by decide : (3 : Fin 7) ≠ 5) (nd 3) (nd 5)
      ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
  have hStat : Market.get_status (b.dataPtr 1) b.sPre = .ok STATUS_ACTIVE b.sPre :=
    (fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))).trans rfl
  have hOrac : checkOracleFresh (b.dataPtr 1) 100 clk = .ok () clk := by
    unfold checkOracleFresh
    exact bind_step (fieldRun Market.lastOracleSlot ctx.rm)
      (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard (by decide)))
  have hScan : findLegLoop (b.dataPtr 2) (bumped wM1Val).marketId 0 clk = .ok 0 clk := by
    rw [findLegLoop]
    exact bind_step (fieldRun Leg.active ctx.rl) (bind_step (fieldRun Leg.marketId ctx.rl) rfl)
  have mkeyClk : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = wMktKey :=
    (b.slot_hdr_info_of_unchanged (nd 1)
      (b.hdr_unchanged_of_inDirtyDataSlots (clockFrame.weaken (w2 := b.inDirtyDataSlots []) fun _ => False.elim)
        (nd 1))).1
  have hMKey : Leg.require_market (legPtrAt (b.dataPtr 2) 0) (AccountView.keyPtr (b.slotPtr 1))
      PErr.marketMismatch clk = .ok () clk :=
    (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market ctx.rl).trans ((by decide : wBL1Val.market = wMktKey).trans mkeyClk.symm), rfl⟩
  have hOi := TypedMultiMarketOutageExit.load_sideSel clk (b.dataPtr 1) wBL1Val.side
    Market.oiLongOff Market.oiShortOff (bumped wM1Val).oiLong (bumped wM1Val).oiShort
    (congrArg Market.oiLong ctx.rm) (congrArg Market.oiShort ctx.rm)
  have hSetup := (freshSetup_exists (b.slotPtr 1) b.progIdPtr 0 0 t (roomT.mono (by omega))).1
  rw [hSlot1] at clock
  refine bind_step hUnpack (bind_step hNum (bind_step hMode (bind_step (guard (by decide))
    (bind_step hQty (bind_step hChk (bind_step hMDex (bind_step hVDex (bind_step hVault
    (bind_step hDist (bind_step hStat (bind_step (guard (by decide)) (bind_step clock
    (bind_step hOrac (bind_step (fieldRun Market.marketId ctx.rm) (bind_step hScan
    (bind_step (guard (by decide)) (bind_step hMKey (bind_step (fieldRun Leg.side ctx.rl)
    (bind_step (fieldRun Leg.rawBasis ctx.rl) (bind_step (guard (by decide))
    (bind_step hOi (bind_step (guard (by decide)) (bind_step settle
    (bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
    (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))))))))))))))))))))))))))
  simp only [show ((0 : UInt8) == 1) = false from rfl, show ¬ ((7 : UInt64) > 7) from by decide,
    show ¬ ((0 : UInt64) > 0) from by decide, Bool.false_eq_true, ↓reduceIte, pure_bind]
  refine (freshSetup_bind (b.slotPtr 1) b.progIdPtr 0 0 _ t).trans
    (bind_step hSetup (bind_step fresh (bind_step (checkedAdd64_succeeds 0 0 sB (by decide))
    (bind_step (checkedAdd64_succeeds 0 0 sB (by decide))
    (bind_step (guard (by decide)) (bind_step (guard (by decide))
    (bind_step (fieldRun Market.markPrice cb.rm) (bind_step effRun (bind_step notRun
    (bind_step (fieldRun Market.liqFeeBps cv.rm) (bind_step (by
      simp only [mulDiv64, show wM2Settle.liqFeeBps = 0 from rfl, show (BPS_DEN != 0) = true from rfl,
        Bool.or_true, beq_self_eq_true, ↓reduceIte, SolanaM.require]
      rfl) ?_)))))))))))
  simp only [show (0 + 0 : UInt64) = 0 from rfl, show ¬ ((0 : UInt64) < 0) from by decide, ↓reduceIte]
  refine bind_step (fieldRun Market.status cv.rm) ?_
  simp only [show (wM2Settle.status == STATUS_WINDDOWN) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  change TypedLiqPhases.adlActiveK (b.dataPtr 1) SIDE_SHORT 200000
    (debitLegRaw (b.dataPtr 1) (b.dataPtr 2) 0 200000 100 >>= fun _ => freeLegIfEmpty (b.dataPtr 2) 0) sV =
    .ok () sPost
  rw [adlActiveK_eq_bind]
  exact bind_step hAdl hDeb

end Percolator.Verify.TypedLiqSameMktWitnessTx2Step

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx2Step."
