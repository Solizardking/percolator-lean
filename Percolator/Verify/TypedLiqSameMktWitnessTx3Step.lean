/-
  Issue #161 (Constructive Tx 3 Error Step, `defaultCpiHandler`):
  Proves `tx3_err_on_chain`: retrying compiled `handleLiquidate` on Alice on any chain `c2`
  matching the post-Tx2 state (with `capital = 11` or `capital = 0`) reverts with
  exact error code `PErr.positionHealthy` (`116`).
-/
import Percolator.Verify.TypedLiqSameMktWitnessTx3Prep
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx3Step

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqMode1StackFrame Percolator.Verify.TypedLiqChainCommit
open Percolator.Verify.TypedLiqMode1Chain Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedLiqCrossState
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessDecode
open Percolator.Verify.TypedLiqSameMktWitnessTx1Prep Percolator.Verify.TypedLiqSameMktWitnessTx1
open Percolator.Verify.TypedLiqSameMktWitnessTx2Prep Percolator.Verify.TypedLiqSameMktWitnessTx2
open Percolator.Verify.TypedLiqSameMktWitnessTx3Prep

attribute [local irreducible] serializeTx

private theorem bind_err_left {α β : Type} {a : SolanaM α} {f : α → SolanaM β} {c : UInt64}
    {s s1 : SvmState} (h : a s = .err c s1) : (a >>= f) s = .err c s1 := by
  change (match a s with | .ok x s' => f x s' | .err c s' => .err c s') = .err c s1
  rw [h]

theorem tx3_err_on_chain (c2 : Chain) (cap : UInt64) (hCap : cap = 11 ∨ cap = 0)
    (hB3 : AgaveTxBounds c2 wMetas3 wSg1 wIx3) (hSlot2 : c2.slot = 100)
    {d2 : ChainAcct} (hd2 : c2.accts wDexKey = some d2) (hd2Own : d2.owner = wProgId)
    (hd2Sz : d2.data.size = Dex.size.toNat) (hd2Rd : Dex.readBytes d2.data = wD2Val)
    {m2 : ChainAcct} (hm2 : c2.accts wMktKey = some m2) (hm2Own : m2.owner = wProgId)
    (hm2Sz : m2.data.size = Market.size.toNat) (hm2Rd : Market.readBytes m2.data = wM2Post)
    {a2 : ChainAcct} (ha2 : c2.accts wAliceKey = some a2) (ha2Own : a2.owner = wProgId)
    (ha2Sz : a2.data.size = portfolioLayout.totalSize.toNat)
    (ha2Hdr : PortfolioHeader.readBytes a2.data = { wA1Post with capital := cap })
    (ha2L0 : portfolioLayout.readSlotBytes a2.data 0 = wAL1Post)
    (ha2LO : ∀ j : Nat, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes a2.data j = default)
    (hVault2 : c2.accts wVaultKey = some ⟨wVaultKey, splTokenProgId, 1000000, wZeros 165, false⟩)
    (hMint2 : c2.accts wMintKey = some ⟨wMintKey, splTokenProgId, 1000000, wZeros 82, false⟩) :
    ∃ st, Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi c2 wMetas3 wSg1 wIx3 wProgId defaultCpiHandler) =
      .err PErr.positionHealthy st := by
  have keysN : (wMetas3.map TxAccMeta.key).Nodup := by decide
  let b : TxSlotBundle c2 wMetas3 wSg1 wIx3 wProgId 9 := mkCanonBundle (k := 9) hB3 (by decide)
  let b7 : TxSlotBundle c2 wMetas3 wSg1 wIx3 wProgId 7 := mkCanonBundle (k := 7) hB3 (by decide)
  have nd (j : Fin 9) : b.nonDup j = true := by
    simp only [b, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c2 _ _ keysN j.val (Nat.lt_of_lt_of_le j.isLt (by decide))
  have nd7 (j : Fin 7) : b7.nonDup j = true := by
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup c2 _ _ keysN j.val (Nat.lt_of_lt_of_le j.isLt (by decide))
  have ad := slot_acct b (i := 0) hd2
  have am := slot_acct b (i := 1) hm2
  have af := slot_acct b (i := 2) ha2
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size := by
    rw [ad, hd2Sz]
    exact Nat.le_refl _
  have ms : Market.size.toNat ≤ (b.acct 1).data.size := by
    rw [am, hm2Sz]
    exact Nat.le_refl _
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size := by
    rw [af, ha2Sz]
    exact Nat.le_refl _
  have facts (j : Fin 9) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have pf := mode0_bundle_frame b7 nd7 ds ms fs
  have rd : Dex.read b.sPre (b.dataPtr 0) = wD2Val :=
    ((facts 0).readStruct (svm_codec Dex) ds).trans (by
      rw [ad]
      exact hd2Rd)
  have rm : Market.read b.sPre (b.dataPtr 1) = wM2Post :=
    ((facts 1).readStruct (svm_codec Market) ms).trans (by
      rw [am]
      exact hm2Rd)
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = { wA1Post with capital := cap } :=
    ((facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans (by
      rw [af]
      exact ha2Hdr)
  have leg (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes a2.data j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      wD2Val wM2Post { wA1Post with capital := cap } wAL1Post :=
    let c0 := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      wD2Val wM2Post { wA1Post with capital := cap } wAL1Post from
      ⟨rd, rm, rh, (leg 0 (by decide)).trans ha2L0, MemStackOr.refl _ _⟩).stackOnly
        (pf.leg (by decide)) clockFrame
    ⟨c0.rd, c0.rm, c0.rh, c0.rl, MemStackOr.refl _ _⟩
  have legs (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = default :=
    ((leg_read_of_frame pf.vp hj clockFrame).trans (leg j hj)).trans
      (ha2LO j.toNat hj (fun h => hne (UInt64.toNat_inj.mp h)))
  have roomClk : StackRoom clk 960 := ⟨spClk ▸ by decide, spClk ▸ by decide⟩
  obtain ⟨t, settle, ct, stS⟩ := alice_tx3_settle_ok pf cap hCap ctx (roomClk.mono (by omega))
  have roomT : StackRoom t 904 := stS.room_after roomClk
  have f0 := pf.leg (by decide : (0 : UInt64).toNat < 8)
  obtain ⟨_, nz, ast, amem⟩ := freshSetup_exists (b.slotPtr 1) b.progIdPtr 0 0 t (roomT.mono (by omega))
  have ca := ct.stackOnly f0 amem
  have aroom : StackRoom (freshSetupState (b.slotPtr 1) b.progIdPtr 0 0 t) 856 := ast.room_after roomT
  obtain ⟨r0, r1, r2, r3⟩ := freshSetup_reads (b.slotPtr 1) b.progIdPtr t (roomT.mono (by omega))
  have wall02 {u : SvmState} (hW : MemStackOr clk u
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
        change (legPtrAt (b7.dataPtr 2) 0).toNat ≤ x.toNat ∧
          x.toNat < (legPtrAt (b7.dataPtr 2) 0).toNat + 104 at hl
        rw [legPtrAt_toNat pf (by decide)] at hl
        have h0 : (0 : UInt64).toNat = 0 := rfl
        change (b7.dataPtr 2).toNat ≤ x.toNat ∧ x.toNat < (b7.dataPtr 2).toNat + 976
        omega)
  have hWallT := wall02 (op17_wall_of_ctx f0 ct)
  have hLca := wall02 (op17_wall_of_ctx f0 ca)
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
      exact hdr1.2.1.trans (hm2Own.trans prog1.symm))
    (hdr1.2.2.1.trans (by rw [hm2Sz, UInt64.ofNat_toNat])) rfl (by decide) (by decide) rfl rfl rfl
    (by decide) (by decide)
    (by
      rcases hCap with rfl | rfl
      · decide
      · decide)
  have suppliedT := suppliedOf (b.slotPtr 1) hMktNz factsT r2 r1 r3
    (hdr1.1.trans (congrArg Leg.market ca.rl).symm)
  obtain ⟨sB, fresh, _, _⟩ := checkAllLegsFreshLoop_single_live_exists pf (by decide) ca _ 100 nz
    (aroom.mono (by omega)) rfl (fun j hj ne => by
      change (Leg.read clk (legPtrAt (b.dataPtr 2) j)).active = 0 ∨
        (Leg.read clk (legPtrAt (b.dataPtr 2) j)).side = SIDE_FLAT
      rw [legs j hj ne]
      decide) suppliedT
  refine ⟨sB, ?_⟩
  rw [serializeTxWithCpi_default]
  change Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .err PErr.positionHealthy sB
  unfold Core.TradeAndLiqOps.handleLiquidate
  have hUnpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO b.sPre =
      .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ixSlice b, b.progIdPtr) b.sPre := by
    unfold Core.TradeAndLiqOps.LiquidateBaseAccs.unpack
    exact bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
  have hNum : Input.numAccounts ACC_MEM_LO b.sPre = .ok 9 b.sPre :=
    congrArg (fun x => SvmStep.ok x b.sPre)
      (by simpa only [TxSlotBundle.specs, txAccSpecs_length, show wMetas3.length = 9 from rfl,
          show UInt64.ofNat 9 = 9 from rfl] using b.validInput.numAccsEq)
  have hMode : loadU8 (ixSlice b).ptr 1 b.sPre = .ok 1 b.sPre := by
    unfold loadU8
    exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
  have hQty : loadOptU64 (ixSlice b).ptr (ixSlice b).len 2 b.sPre = .ok 100000 b.sPre := by
    unfold loadOptU64
    exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
  have wr (j : Fin 9) (hj : j.val ∈ [0, 1, 2, 3, 5, 7]) : metaIsWritable wMetas3 (b.key j) = true := by
    apply ChainLiveness.metaIsWritable_of_getElem _ (Nat.lt_of_lt_of_le j.isLt b.hLen)
    match j with
    | 0 | 1 | 2 | 3 | 5 | 7 => rfl
    | 4 | 6 | 8 => exact absurd hj (by decide)
  have hChk := mode0_bundle_checks b7 nd7 (fun j hj => wr ⟨j.val, by omega⟩ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega))
    hd2 hm2 ha2 ⟨hd2Own, hm2Own, ha2Own⟩ ⟨hd2Sz, hm2Sz, ha2Sz⟩
    ⟨hd2Rd ▸ rfl, hm2Rd ▸ rfl, ha2Hdr ▸ rfl⟩
  have key (j : Fin 9) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j)) = b.key j := (facts j).key
  have hMDex : Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0))
      PErr.dexMismatch b.sPre = .ok () b.sPre :=
    (Market.require_dex_ok_iff ..).mpr
      ⟨(congrArg Market.dex rm).trans ((show wM2Post.dex = b.key 0 from rfl).trans (key 0).symm), rfl⟩
  have hVDex : PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0))
      PErr.dexMismatch b.sPre = .ok () b.sPre :=
    (PortfolioHeader.require_dex_ok_iff ..).mpr
      ⟨(congrArg PortfolioHeader.dex rh).trans
        ((show wA1Post.dex = b.key 0 from rfl).trans (key 0).symm), rfl⟩
  have hVault := mode0_bundle_vault b7 nd7 rd rfl rfl rfl
    (by
      change (c2.acctOrEmpty wMintKey).owner = splTokenProgId
      unfold Chain.acctOrEmpty
      rw [hMint2])
    ((slot_acct b7 (i := 5) hVault2) ▸ rfl)
  have hDist : requireKeyNe (AccountView.keyPtr (b.slotPtr 3)) (AccountView.keyPtr (b.slotPtr 5))
      PErr.aliasedAccounts b.sPre = .ok () b.sPre :=
    (requireKeyNe_ok_iff ..).mpr ⟨fun eq => b.key_ne (by decide : (3 : Fin 9) ≠ 5) (nd 3) (nd 5)
      ((key 3).symm.trans (eq.trans (key 5))), rfl⟩
  have hStat : Market.get_status (b.dataPtr 1) b.sPre = .ok STATUS_ACTIVE b.sPre :=
    (fieldRun Market.status rm (action := Market.get_status (b.dataPtr 1))).trans rfl
  have hOrac : checkOracleFresh (b.dataPtr 1) 100 clk = .ok () clk := by
    unfold checkOracleFresh
    exact bind_step (fieldRun Market.lastOracleSlot ctx.rm)
      (bind_step (fieldRun Market.maxStaleness ctx.rm) (guard (by decide)))
  have hScan : findLegLoop (b.dataPtr 2) wM2Post.marketId 0 clk = .ok 0 clk := by
    rw [findLegLoop]
    exact bind_step (fieldRun Leg.active ctx.rl) (bind_step (fieldRun Leg.marketId ctx.rl) rfl)
  have mkeyClk : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = wMktKey :=
    (b.slot_hdr_info_of_unchanged (nd 1)
      (b.hdr_unchanged_of_inDirtyDataSlots (clockFrame.weaken (w2 := b.inDirtyDataSlots [])
        fun _ => False.elim) (nd 1))).1
  have hMKey : Leg.require_market (legPtrAt (b.dataPtr 2) 0) (AccountView.keyPtr (b.slotPtr 1))
      PErr.marketMismatch clk = .ok () clk :=
    (Leg.require_market_ok_iff ..).mpr
      ⟨(congrArg Leg.market ctx.rl).trans ((by decide : wAL1Post.market = wMktKey).trans mkeyClk.symm),
        rfl⟩
  have hOi := TypedMultiMarketOutageExit.load_sideSel clk (b.dataPtr 1) wAL1Post.side
    Market.oiLongOff Market.oiShortOff wM2Post.oiLong wM2Post.oiShort
    (congrArg Market.oiLong ctx.rm) (congrArg Market.oiShort ctx.rm)
  rw [hSlot2] at clock
  refine bind_step_any hUnpack (bind_step_any hNum (bind_step_any hMode (bind_step_any (guard (by decide))
    (bind_step_any hQty (bind_step_any hChk (bind_step_any hMDex (bind_step_any hVDex (bind_step_any hVault
    (bind_step_any hDist (bind_step_any hStat (bind_step_any (guard (by decide)) (bind_step_any clock
    (bind_step_any hOrac ?_)))))))))))))
  refine bind_step_any (fieldRun Market.marketId ctx.rm) (bind_step_any hScan
    (bind_step_any (guard (by decide)) (bind_step_any hMKey (bind_step_any (fieldRun Leg.side ctx.rl)
    (bind_step_any (fieldRun Leg.rawBasis ctx.rl) (bind_step_any (guard (by decide))
    (bind_step_any hOi (bind_step_any (guard (by decide)) (bind_step_any settle
    (bind_step_any (fieldRun PortfolioHeader.capital ct.rh) (bind_step_any (fieldRun Leg.lockedMm ct.rl)
    (bind_step_any (fieldRun Leg.cachedMm ct.rl) (bind_step_any (fieldRun Leg.posPnl ct.rl) ?_)))))))))))))
  have hSetup1 := mode1_setup (mkt := b.slotPtr 1) (pid := b.progIdPtr) (tp := b.slotPtr 6)
    (kp := b.slotPtr 7) (ko := b.slotPtr 8) (roomT.mono (by omega)) fun u hU => by
      have hW1 := hWallT.trans_same (hU.weaken fun _ => False.elim)
      have sl : 9 ≤ b.specs.length := by
        rw [TxSlotBundle.specs, txAccSpecs_length]
        decide
      have hdN (j : Fin 9) (hj : j.val < b.specs.length) : ∀ x,
          inSpan (nthCursorAt ACC_MEM_LO b.specs j.val) (accHeaderSize (b.specs[j.val]'hj)) x →
          ¬ b.inDirtyDataSlots [0, 1, 2] x := by
        have hs : accHeaderSize (b.specs[j.val]'hj) = 88 := by
          have hd : (b.specs[j.val]'hj).isDup = false := b.hNonDup j (nd j)
          simp only [accHeaderSize, hd, Bool.false_eq_true, ↓reduceIte]
        intro x hx
        rw [hs] at hx
        exact hdr_disj_dirty b (nd j) [0, 1, 2] x hx
      exact ⟨(MemStackOr.validInput_cursor_readback b.validInput hW1 (idx := 6) (by omega)
        (hdN 6 (by omega))).1,
        (MemStackOr.validInput_cursor_readback b.validInput hW1 (idx := 7) (by omega)
        (hdN 7 (by omega))).1⟩
  have hAdd1 : (cap + 12).toNat + (37 : UInt64).toNat < 2 ^ 64 := by
    rcases hCap with rfl | rfl
    · decide
    · decide
  have hAdd2 : ((cap + 12) + 37).toNat + (0 : UInt64).toNat < 2 ^ 64 := by
    rcases hCap with rfl | rfl
    · decide
    · decide
  have hReqErr : SolanaM.require (0 > 0 || ((cap + 12) + 37) + 0 < 37) PErr.positionHealthy sB =
      .err PErr.positionHealthy sB := by
    rcases hCap with rfl | rfl
    · rfl
    · rfl
  unfold mode1Setup at hSetup1
  obtain ⟨arr, s1, hA8, hSetup2⟩ := (bind_ok_iff ..).mp hSetup1
  obtain ⟨_, s2, hSt8, hSetup3⟩ := (bind_ok_iff ..).mp hSetup2
  obtain ⟨_, s3, hReq9, hSetup4⟩ := (bind_ok_iff ..).mp hSetup3
  obtain ⟨lpT, s4, hC6, hSetup5⟩ := (bind_ok_iff ..).mp hSetup4
  obtain ⟨_, s5, hC7, hSetup6⟩ := (bind_ok_iff ..).mp hSetup5
  obtain ⟨ctxP, s6, hA40, hSetup7⟩ := (bind_ok_iff ..).mp hSetup6
  obtain ⟨_, s7, hS0, hSetup8⟩ := (bind_ok_iff ..).mp hSetup7
  obtain ⟨_, s8, hS8, hSetup9⟩ := (bind_ok_iff ..).mp hSetup8
  obtain ⟨_, s9, hS16, hSetup10⟩ := (bind_ok_iff ..).mp hSetup9
  obtain ⟨_, s10, hS24, hSetup11⟩ := (bind_ok_iff ..).mp hSetup10
  obtain ⟨_, s11, hS32, hPure⟩ := (bind_ok_iff ..).mp hSetup11
  obtain ⟨hCtxEq, hS11Eq⟩ := (pure_ok_iff ..).mp hPure
  subst hCtxEq
  subst hS11Eq
  refine bind_step_any hA8 (bind_step_any hSt8 ?_)
  simp only [beq_self_eq_true, ↓reduceIte, show decide ((9 : UInt64) ≥ 9) = true from by decide,
    show ¬ ((9 : UInt64) > 9) from by decide, show ¬ ((0 : UInt64) > 0) from by decide]
  refine bind_step_any hReq9 (bind_step_any hC6 (bind_step_any hC7 ?_))
  simp only [pure_bind]
  refine bind_step_any hA40 (bind_step_any hS0 (bind_step_any hS8 (bind_step_any hS16
    (bind_step_any hS24 (bind_step_any hS32 (bind_step_any fresh
      (bind_step_any (checkedAdd64_succeeds (cap + 12) 37 sB hAdd1)
        (bind_step_any (checkedAdd64_succeeds ((cap + 12) + 37) 0 sB hAdd2)
          (bind_err_left hReqErr)))))))))

end Percolator.Verify.TypedLiqSameMktWitnessTx3Step

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx3Step."
