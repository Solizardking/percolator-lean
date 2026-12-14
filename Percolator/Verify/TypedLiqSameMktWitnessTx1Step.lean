/-
  Issue #161 (Constructive Tx 1 Execution Step, `defaultCpiHandler`):
  Proves `wStep1 = .ok () wPost1` and post-state memory/struct reads symbolically on `wB1`,
  with ZERO `decide +kernel` on `SolanaM`/`handleLiquidate`/`serializeTxWithCpi`.
-/
import Percolator.Verify.TypedLiqSameMktWitnessDecode
import Percolator.Verify.TypedLiqSameMktWitnessTx1Tail
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.TypedLiqSameMktWitnessTx1Step

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Verify.TxForward
open LeanSVM.Verify.TxBuilderAuto LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.WireAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqForwardHelpers
open Percolator.Verify.TypedLiqMode1Exists Percolator.Verify.TypedLiqMode1Helpers
open Percolator.Verify.TypedLiqChainCommit Percolator.Verify.TypedLiqMode1Chain
open Percolator.Verify.TypedLiquidationExists
open Percolator.Verify.TypedLiqSameMktWitnessData Percolator.Verify.TypedLiqSameMktWitnessDecode
open Percolator.Verify.TypedLiqSameMktWitnessTx1Prep Percolator.Verify.TypedLiqSameMktWitnessTx1Tail

attribute [local irreducible] serializeTx

theorem wStep1_exec :
    wStep1 = .ok () wPost1 ∧
    MemStackOr wB1.sPre wPost1 (wB1.inDirtyDataSlots [1, 2, 7]) ∧
    Market.read wPost1 (wB1.dataPtr 1) = bumped wM1Val ∧
    PortfolioHeader.read wPost1 (wB1.dataPtr 2) = wA1Post ∧
    Leg.read wPost1 (legPtrAt (wB1.dataPtr 2) 0) = wAL1Post ∧
    (∀ j : UInt64, j.toNat < 8 → j ≠ 0 →
      Leg.read wPost1 (legPtrAt (wB1.dataPtr 2) j) = default) := by
  let b := wB1
  let b7 : TxSlotBundle wChain0 wMetas1 wSg1 wIx1 wProgId 7 := mkCanonBundle (k := 7) wBounds0.1 (by decide)
  have nd := wB1_nonDup
  have nd7 (j : Fin 7) : b7.nonDup j = true := by
    have keysN : (wMetas1.map TxAccMeta.key).Nodup := by decide
    simp only [b7, mkCanonBundle, Bool.not_eq_true']
    exact ChainLiveness.txAccSpecs_all_nonDup_of_nodup wChain0 _ _ keysN j.val
      (Nat.lt_of_lt_of_le j.isLt (by decide))
  have hA := wChain0_accts_core
  have hD := wDecode0
  have hSz0 := wSz0_data
  have ad := slot_acct b (i := 0) hA.1
  have am := slot_acct b (i := 1) hA.2.1
  have af := slot_acct b (i := 2) hA.2.2.1
  have ak := slot_acct b (i := 7) hA.2.2.2.2.2.1
  have ds : Dex.size.toNat ≤ (b.acct 0).data.size :=
    Nat.le_of_eq (hSz0.1.symm.trans (congrArg (fun a => a.data.size) ad).symm)
  have ms : Market.size.toNat ≤ (b.acct 1).data.size :=
    Nat.le_of_eq (hSz0.2.1.symm.trans (congrArg (fun a => a.data.size) am).symm)
  have fs : portfolioLayout.totalSize.toNat ≤ (b.acct 2).data.size :=
    Nat.le_of_eq (hSz0.2.2.1.symm.trans (congrArg (fun a => a.data.size) af).symm)
  have ks : portfolioLayout.totalSize.toNat ≤ (b.acct 7).data.size :=
    Nat.le_of_eq (hSz0.2.2.2.symm.trans (congrArg (fun a => a.data.size) ak).symm)
  have facts (j : Fin 9) := ConstructiveChainAuto.slotFacts b j.isLt (nd j)
  have pf := mode0_bundle_frame b7 nd7 ds ms fs
  have fs' : PflOff.size.toNat ≤ (b.acct 7).data.size := portfolioLayout_totalSize ▸ ks
  have fs2 : PflOff.size.toNat ≤ (b.acct 2).data.size := portfolioLayout_totalSize ▸ fs
  have pf7 : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) :=
    ⟨pf.vd, pf.vm, (facts 7).spanValid fs',
      pf.dm, b.lift_disj_data (i := 0) (j := 7) (by decide) (nd 0) (nd 7) ds fs',
      b.lift_disj_data (i := 1) (j := 7) (by decide) (nd 1) (nd 7) ms fs'⟩
  have qf : TypedTradeWire3.QuadFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) :=
    ⟨pf, pf7, b.lift_disj_data (i := 2) (j := 7) (by decide) (nd 2) (nd 7) fs2 fs'⟩
  have rd : Dex.read b.sPre (b.dataPtr 0) = wD1Val :=
    ((facts 0).readStruct (svm_codec Dex) ds).trans (by
      rw [ad]
      exact hD.1)
  have rm : Market.read b.sPre (b.dataPtr 1) = wM1Val :=
    ((facts 1).readStruct (svm_codec Market) ms).trans (by
      rw [am]
      exact hD.2.1)
  have rh : PortfolioHeader.read b.sPre (b.dataPtr 2) = wA1Val :=
    ((facts 2).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) fs)).trans (by
      rw [af]
      exact hD.2.2.1)
  have rk : PortfolioHeader.read b.sPre (b.dataPtr 7) = wT1Val :=
    ((facts 7).readStruct portfolioLayout.hdr (Nat.le_trans (by decide) ks)).trans (by
      rw [ak]
      exact hD.2.2.2.2.1)
  have leg (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 2) j) =
      portfolioLayout.readSlotBytes wAliceData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, af] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 2) fs (by decide) hj
  have legK (j : UInt64) (hj : j.toNat < 8) : Leg.read b.sPre (legPtrAt (b.dataPtr 7) j) =
      portfolioLayout.readSlotBytes wTakerData j.toNat := by
    simpa only [TypedArrayAuto.ArrayLayout.elemPtr_eq_slotAddr, UInt64.ofNat_toNat, ak] using!
      TypedArrayAuto.StructArrayLens.readElem_serializeTx_codec (L := legLayout) portfolioLayout.elem b
        (nd 7) ks (by decide) hj
  obtain ⟨clk, clock, clockFrame, spClk⟩ := clock_sample b
  have ctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      wD1Val wM1Val wA1Val wAL1Val :=
    let c0 := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) 0)
      wD1Val wM1Val wA1Val wAL1Val from ⟨rd, rm, rh, (leg 0 (by decide)).trans hD.2.2.2.1,
      MemStackOr.refl _ _⟩).stackOnly (pf.leg (by decide)) clockFrame
    ⟨c0.rd, c0.rm, c0.rh, c0.rl, MemStackOr.refl _ _⟩
  have kctx : Ctx clk clk (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) (legPtrAt (b.dataPtr 7) 0)
      wD1Val wM1Val wT1Val default :=
    let c0 := (show Ctx b.sPre b.sPre (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 7) (legPtrAt (b.dataPtr 7) 0)
      wD1Val wM1Val wT1Val default from ⟨rd, rm, rk,
      (legK 0 (by decide)).trans (hD.2.2.2.2.2.2.2.2.1 ⟨0, by decide⟩),
      MemStackOr.refl _ _⟩).stackOnly (pf7.leg (by decide)) clockFrame
    ⟨c0.rd, c0.rm, c0.rh, c0.rl, MemStackOr.refl _ _⟩
  have legs (j : UInt64) (hj : j.toNat < 8) (hne : j ≠ 0) :
      Leg.read clk (legPtrAt (b.dataPtr 2) j) = default := by
    have h0 : 0 < j.toNat := Nat.pos_of_ne_zero fun h => hne (UInt64.toNat_inj.mp h)
    exact ((leg_read_of_frame pf.vp hj clockFrame).trans (leg j hj)).trans
      (by simpa [Nat.sub_add_cancel h0] using hD.2.2.2.2.2.2.2.1 ⟨j.toNat - 1, by omega⟩)
  have legsK (j : UInt64) (hj : j.toNat < 8) :
      Leg.read clk (legPtrAt (b.dataPtr 7) j) = default :=
    ((leg_read_of_frame pf7.vp hj clockFrame).trans (legK j hj)).trans (hD.2.2.2.2.2.2.2.2.1 ⟨j.toNat, hj⟩)
  have wr := wB1_writable
  have key (j : Fin 9) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr j.val)) = b.key j :=
    b.lift_read_keyPtr (i := j) (nd j)
  have wallSlots : ∀ x, TypedTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7) x →
      b.inDirtyDataSlots [0, 1, 2, 7] x := fun x hx => by
    change dirtyData b [0, 1, 2, 7] x
    rcases hx with hx | hx | hx | hx
    · exact in_dirtyData_base (i := 0) (by decide) (nd 0) (Nat.le_trans ds (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs2 (Nat.le_add_right ..)) hx
    · exact in_dirtyData_base (i := 7) (by decide) (nd 7) (Nat.le_trans fs' (Nat.le_add_right ..)) hx
  have lift {u : SvmState} (hW : MemStackOr clk u
      (TypedTradeWire3.QuadWall (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.dataPtr 7))) :
      MemStackOr b.sPre u (b.inDirtyDataSlots [0, 1, 2, 7]) :=
    MemStackOr.stack_then clockFrame (hW.weaken fun _ hx => wallSlots _ hx)
  have keySpan : FrameAuto.WithinSlot b 1 (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    FrameAuto.slot_subspan (off := 8) (nd 1) (by
      change 40 ≤ 88 + (b.acct 1).data.size + ABI.maxPermittedDataIncrease.toNat
      omega)
  have takerSpan : FrameAuto.WithinSlot b 7 (b.dataPtr 7) PflOff.size :=
    FrameAuto.slot_data_span (nd 7) (Nat.le_trans fs' (Nat.le_add_right ..))
  have keyDisj : spansDisjoint (b.dataPtr 7) PflOff.size (AccountView.keyPtr (b.slotPtr 1)) 32 :=
    (FrameAuto.slots_disjoint keySpan takerSpan (by decide) (nd 1) (nd 7)).symm
  have hv88 (j : Fin 9) : SpanValid (b.slotPtr j.val) 88 := by
    have hI := b.slot_info (nd j)
    have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    exact ⟨by omega, by omega⟩
  have hdN (j : Fin 9) (hj : j.val < b.specs.length) : ∀ x, inSpan (nthCursorAt ACC_MEM_LO b.specs j.val)
      (accHeaderSize (b.specs[j.val]'hj)) x → ¬ b.inDirtyDataSlots [0, 1, 2, 7] x := by
    have hs : accHeaderSize (b.specs[j.val]'hj) = 88 := by
      have hd : (b.specs[j.val]'hj).isDup = false := b.hNonDup j (nd j)
      simp only [accHeaderSize, hd, Bool.false_eq_true, ↓reduceIte]
    intro x hx
    rw [hs] at hx
    exact hdr_disj_dirty b (nd j) [0, 1, 2, 7] x hx
  have sl : 9 ≤ b.specs.length := by
    rw [TxSlotBundle.specs, txAccSpecs_length]
    decide
  obtain ⟨t, sPost, settle, ct, hTail, hDexPost, hMktPost, hHdrPost, hLegPost, hOthPost, hWallClk⟩ :=
    tx1_mode1_tail (dex := b.slotPtr 0) (mkt := b.slotPtr 1) (victim := b.slotPtr 2) (liqTok := b.slotPtr 3)
      (mint := b.slotPtr 4) (vault := b.slotPtr 5) (tokProg := b.slotPtr 6) (kp := b.slotPtr 7)
      (ko := b.slotPtr 8) (pid := b.progIdPtr) qf ctx kctx legs legsK
      ⟨spClk ▸ by decide, spClk ▸ by decide⟩
      (fun h0 => by
        have hLo := (b.slot_info (nd 1)).1
        change ACC_MEM_LO.toNat ≤ (b.slotPtr 1).toNat at hLo
        rw [h0] at hLo
        exact (by decide : ¬ ACC_MEM_LO.toNat ≤ 0) hLo)
      (facts 1).keySpan keyDisj
      (fun u hW => by
        have hL := lift hW
        have hdr := b.slot_hdr_info_of_unchanged (nd 1) (b.hdr_unchanged_of_inDirtyDataSlots hL (nd 1))
        have prog := bundle_progId_stable b hL (nd 1)
        rw [am] at hdr
        exact ⟨hdr.2.1.trans prog.symm, hdr.2.2.1.trans (by rw [hSz0.2.1, UInt64.ofNat_toNat]), hdr.1⟩)
      (fun u hW => by
        have hL := lift hW
        exact ⟨(MemStackOr.validInput_cursor_readback b.validInput hL (idx := 6) (by omega) (hdN 6 (by omega))).1,
          (MemStackOr.validInput_cursor_readback b.validInput hL (idx := 7) (by omega) (hdN 7 (by omega))).1⟩)
      (fun u hW hRkU => by
        have hL := lift hW
        have hu (j : Fin 9) := b.hdr_unchanged_of_inDirtyDataSlots hL (nd j)
        have info (j : Fin 9) := b.slot_hdr_info_of_unchanged (nd j) (hu j)
        have c7 := MemStackOr.validInput_cursor_readback b.validInput hL (idx := 7) (by omega) (hdN 7 (by omega))
        have c8 := MemStackOr.validInput_cursor_readback b.validInput hL (idx := 8) (by omega) (hdN 8 (by omega))
        have prog7 := bundle_progId_stable b hL (nd 7)
        have inf7 := info 7
        rw [ak] at inf7
        refine ⟨(requireNonDup_ok_iff ..).mpr ⟨c7.2.2.2.1.mpr (b.hNonDup 7 (nd 7)), rfl⟩,
          (requireNonDup_ok_iff ..).mpr ⟨c8.2.2.2.1.mpr (b.hNonDup 8 (nd 8)), rfl⟩,
          (requireSigner_ok_iff ..).mpr ⟨fun hz => (facts 8).signer_ne (List.mem_singleton.mpr rfl)
            (((hu 8).readU8 (off := ABI.accIsSignerOffset) (hv88 8) (by decide)).trans hz), rfl⟩,
          (requireWritable_ok_iff ..).mpr ⟨fun hz => (facts 7).writable_ne (wr 7 (by decide))
            (((hu 7).readU8 (off := ABI.accIsWritableOffset) (hv88 7) (by decide)).trans hz), rfl⟩,
          (requireKeyNe_ok_iff ..).mpr ⟨fun eq => b.key_ne (by decide : (2 : Fin 9) ≠ 7) (nd 2) (nd 7)
            ((info 2).1.symm.trans (eq.trans (info 7).1)), rfl⟩,
          bind_step (fwd_checkOwned _ _ _ _ (inf7.2.1.trans prog7.symm)
            (inf7.2.2.1.trans (by rw [hSz0.2.2.2, portfolioLayout_totalSize, UInt64.ofNat_toNat]))).run
            (fwd_checkMagic _ _ _ _ (by
              have := congrArg PortfolioHeader.magic hRkU
              simpa [PortfolioHeader.read, wT1Val, u64_add_0] using this)).run,
          (PortfolioHeader.require_dex_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.dex hRkU).trans
            ((by decide : wT1Val.dex = b.key 0).trans (info 0).1.symm), rfl⟩,
          (PortfolioHeader.require_owner_ok_iff ..).mpr ⟨(congrArg PortfolioHeader.owner hRkU).trans
            ((by decide : wT1Val.owner = b.key 8).trans (info 8).1.symm), rfl⟩⟩)
  have hStep1Eq : wStep1 = .ok () sPost := by
    rw [wStep1, dispatch_eq_handleLiquidate wBounds0.1 (by decide) (by decide), serializeTxWithCpi_default]
    change Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO b.sPre = .ok () sPost
    unfold Core.TradeAndLiqOps.handleLiquidate
    have hUnpack : Core.TradeAndLiqOps.LiquidateBaseAccs.unpack ACC_MEM_LO b.sPre =
        .ok (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
          ixSlice b, b.progIdPtr) b.sPre := by
      unfold Core.TradeAndLiqOps.LiquidateBaseAccs.unpack
      exact bind_step (fwd_unpack7 b PErr.aliasedAccounts (by decide) (fun j _ => nd j)).run rfl
    have hNum : Input.numAccounts ACC_MEM_LO b.sPre = .ok 9 b.sPre :=
      congrArg (fun x => SvmStep.ok x b.sPre)
        (by simpa only [TxSlotBundle.specs, txAccSpecs_length, show wMetas1.length = 9 from rfl,
            show UInt64.ofNat 9 = 9 from rfl] using b.validInput.numAccsEq)
    have hMode : loadOptU8 (ixSlice b).ptr (ixSlice b).len 1 b.sPre = .ok 1 b.sPre := by
      unfold loadOptU8
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxByte b 1 (by decide))
    have hQty : loadOptU64 (ixSlice b).ptr (ixSlice b).len 2 b.sPre = .ok 400000 b.sPre := by
      unfold loadOptU64
      exact congrArg (fun x => SvmStep.ok x b.sPre) (readIxWord b 2 (by decide))
    have hChk := mode0_bundle_checks b7 nd7 (fun j hj => wr ⟨j.val, by omega⟩ (by
        simp only [List.mem_cons, List.mem_nil_iff, or_false]
        omega))
      hA.1 hA.2.1 hA.2.2.1 ⟨rfl, rfl, rfl⟩ ⟨hSz0.1, hSz0.2.1, hSz0.2.2.1⟩
      ⟨hD.1 ▸ rfl, hD.2.1 ▸ rfl, hD.2.2.1 ▸ rfl⟩
    have hMDex : Market.require_dex (b.dataPtr 1) (AccountView.keyPtr (b.slotPtr 0)) PErr.dexMismatch b.sPre =
        .ok () b.sPre :=
      (Market.require_dex_ok_iff ..).mpr
        ⟨(congrArg Market.dex rm).trans ((by decide : wM1Val.dex = b.key 0).trans (key 0).symm), rfl⟩
    have hVDex : PortfolioHeader.require_dex (b.dataPtr 2) (AccountView.keyPtr (b.slotPtr 0))
        PErr.dexMismatch b.sPre = .ok () b.sPre :=
      (PortfolioHeader.require_dex_ok_iff ..).mpr
        ⟨(congrArg PortfolioHeader.dex rh).trans ((by decide : wA1Val.dex = b.key 0).trans (key 0).symm), rfl⟩
    have hVault := mode0_bundle_vault b7 nd7 rd (by decide) (by decide) (by decide) (by decide)
      ((slot_acct b7 (i := 5) hA.2.2.2.2.1) ▸ rfl)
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
    have hScan : findLegLoop (b.dataPtr 2) wM1Val.marketId 0 clk = .ok 0 clk := by
      rw [findLegLoop]
      exact bind_step (fieldRun Leg.active ctx.rl) (bind_step (fieldRun Leg.marketId ctx.rl) rfl)
    have mkeyClk : readPubkey clk (AccountView.keyPtr (b.slotPtr 1)) = wMktKey :=
      (b.slot_hdr_info_of_unchanged (nd 1)
        (b.hdr_unchanged_of_inDirtyDataSlots (clockFrame.weaken (w2 := b.inDirtyDataSlots []) fun _ => False.elim)
          (nd 1))).1
    have hMKey : Leg.require_market (legPtrAt (b.dataPtr 2) 0) (AccountView.keyPtr (b.slotPtr 1))
        PErr.marketMismatch clk = .ok () clk :=
      (Leg.require_market_ok_iff ..).mpr
        ⟨(congrArg Leg.market ctx.rl).trans ((by decide : wAL1Val.market = wMktKey).trans mkeyClk.symm), rfl⟩
    have hOi := TypedMultiMarketOutageExit.load_sideSel clk (b.dataPtr 1) wAL1Val.side
      Market.oiLongOff Market.oiShortOff wM1Val.oiLong wM1Val.oiShort
      (congrArg Market.oiLong ctx.rm) (congrArg Market.oiShort ctx.rm)
    refine bind_step hUnpack (bind_step hNum (bind_step hMode (bind_step (guard (by decide))
      (bind_step hQty (bind_step hChk (bind_step hMDex (bind_step hVDex (bind_step hVault
      (bind_step hDist (bind_step hStat (bind_step (guard (by decide)) (bind_step clock
      (bind_step hOrac (bind_step (fieldRun Market.marketId ctx.rm) (bind_step hScan
      (bind_step (guard (by decide)) (bind_step hMKey (bind_step (fieldRun Leg.side ctx.rl)
      (bind_step (fieldRun Leg.rawBasis ctx.rl) (bind_step (guard (by decide))
      (bind_step hOi (bind_step (guard (by decide)) (bind_step settle
      (bind_step (fieldRun PortfolioHeader.capital ct.rh) (bind_step (fieldRun Leg.lockedMm ct.rl)
      (bind_step (fieldRun Leg.cachedMm ct.rl) (bind_step (fieldRun Leg.posPnl ct.rl) ?_)))))))))))))))))))))))))))
    refine (congrFun (α := SvmState) ?_ t).trans hTail
    simp (config := { decide := true }) only [tx1PostSettle, mode1Setup, TypedLiqPhases.liqPostFresh,
      TypedLiqPhases.liqFeeThen, TypedLiqPhases.liqTail, bind_assoc, pure_bind, beq_self_eq_true, ↓reduceIte,
      Bool.true_or, Bool.false_or, decide_true, decide_false, ge_iff_le, gt_iff_lt]
    all_goals rfl
  have hp1 : wPost1 = sPost := stepState_ok hStep1Eq
  subst hp1
  have dexEq := memEq_of_dex_read pf.vd (hDexPost.trans ctx.rd.symm)
  have wall' : MemStackOr clk wPost1 (fun x => inSpan (b.dataPtr 1) Market.size x ∨
      inSpan (b.dataPtr 2) PflOff.size x ∨ inSpan (b.dataPtr 7) PflOff.size x) := fun x hx => by
    by_cases hd : inSpan (b.dataPtr 0) Dex.size x
    · exact dexEq x hd.1 hd.2
    · refine hWallClk x fun hor => hx ?_
      rcases hor with e | e | e | e | e
      · exact Or.inl e
      · exact absurd e hd
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inl e))
      · exact Or.inr (Or.inr (Or.inr e))
  have writes : MemStackOr b.sPre wPost1 (b.inDirtyDataSlots [1, 2, 7]) :=
    MemStackOr.stack_then clockFrame (wall'.weaken fun x hx => by
      change dirtyData b [1, 2, 7] x
      rcases hx with hx | hx | hx
      · exact in_dirtyData_base (i := 1) (by decide) (nd 1) (Nat.le_trans ms (Nat.le_add_right ..)) hx
      · exact in_dirtyData_base (i := 2) (by decide) (nd 2) (Nat.le_trans fs2 (Nat.le_add_right ..)) hx
      · exact in_dirtyData_base (i := 7) (by decide) (nd 7) (Nat.le_trans fs' (Nat.le_add_right ..)) hx)
  exact ⟨hStep1Eq, writes, hMktPost, hHdrPost, hLegPost, hOthPost⟩

end Percolator.Verify.TypedLiqSameMktWitnessTx1Step

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedLiqSameMktWitnessTx1Step."
