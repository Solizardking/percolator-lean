/- Percolator.Verify.TypedClearDeadLegFreshWitness (Issue #160):
   2-leg Agave witness (ETH dead leg + SOL sibling): stale 99 reverts, fresh 100 succeeds. -/
import Percolator.Verify.TypedClearDeadLegFreshTx
import Percolator.Verify.TypedVaultLpOracleAmmFastMem

set_option autoImplicit false

namespace Percolator.Verify.TypedClearDeadLegFreshWitness

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedTradeAndLiqSpecs Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedClearDeadLegFresh
open Percolator.Verify.TypedVaultLpOracleAmmFastMem Percolator.Verify.TypedVaultLpWitnessFixture

def wProgId : Pubkey := ⟨0x504552435f434f52, 0x455f313630000001, 0, 1⟩
def wDexKey : Pubkey := ⟨0x504552435f444558, 0x5f31363000000002, 0, 2⟩
def wEthMktKey : Pubkey := ⟨0x4554485f4d4b545f, 0x3136300000000003, 0, 3⟩
def wPflKey : Pubkey := ⟨0x50464c5f324c4547, 0x5f31363000000004, 0, 4⟩
def wSolMktKey : Pubkey := ⟨0x534f4c5f4d4b545f, 0x3136300000000005, 0, 5⟩
def wOwnerKey : Pubkey := ⟨0x4f574e45525f3136, 0x3000000000000006, 0, 6⟩

def wDexPs : List BufPiece :=
  [.word MAGIC_DEX.toUInt64, .zeros 64, .word 3, .word 2, .word 50, .word 50, .zeros 32]
def wEthMktPs : List BufPiece :=
  [.word MAGIC_MARKET.toUInt64, .word 1, .pub wDexKey, .zeros 32,
   .word 1000000, .word 100, .zeros 32, .word 1000, .word 500, .zeros 64,
   .word 0, .word 0, .word 1000, .word 0, .word 0, .word 0,
   .word K_ZERO, .word K_ZERO, .zeros 16, .word 1, .word 10, .zeros 160]
def wSolMktPs : List BufPiece :=
  [.word MAGIC_MARKET.toUInt64, .word 2, .pub wDexKey, .zeros 32,
   .word 1000000, .word 100, .zeros 32, .word 1000, .word 500, .zeros 64,
   .word 1000, .word 0, .word 1000, .word 0, .word ADL_ONE, .word ADL_ONE,
   .word K_ZERO, .word K_ZERO, .zeros 16, .word 1, .word 10, .zeros 160]
def wPflPs (solSlot : UInt64) : List BufPiece :=
  [.word (MAGIC_PORTFOLIO.toUInt64 ||| ((2 : UInt64) <<< 32)), .word 1, .word 50,
   .pub wDexKey, .pub wOwnerKey, .word 0, .word 60, .word 110, .zeros 32,
   .word ((1 : UInt64) ||| ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 24)),
   .word 1, .pub wEthMktKey, .word 1000, .word (K_ZERO + 100000000000000),
   .word 0, .word 10, .word 10, .word 100, .word 0,
   .word ((1 : UInt64) ||| ((1 : UInt64) <<< 8) ||| ((1 : UInt64) <<< 24)),
   .word 2, .pub wSolMktKey, .word 1000, .word K_ZERO,
   .word 0, .word 50, .word 100, .word solSlot, .word 50, .zeros 624]
def wDexAcct : ChainAcct := wAcct wDexKey wProgId 1000000 (baOfPieces wDexPs)
def wEthMktAcct : ChainAcct := wAcct wEthMktKey wProgId 1000000 (baOfPieces wEthMktPs)
def wSolMktAcct : ChainAcct := wAcct wSolMktKey wProgId 1000000 (baOfPieces wSolMktPs)
def wPflAcct (solSlot : UInt64) : ChainAcct := wAcct wPflKey wProgId 1000000 (baOfPieces (wPflPs solSlot))
def wAccts (solSlot : UInt64) : List ChainAcct := [wDexAcct, wEthMktAcct, wPflAcct solSlot, wSolMktAcct]
def wChain (solSlot : UInt64) : Chain where
  slot := 100
  accts := fun k => (wAccts solSlot).find? (fun a => a.key == k)
  keysConsistent := fun _ _ h => by simpa only [beq_iff_eq] using List.find?_some h
def wMetas : List TxAccMeta := [⟨wDexKey, true⟩, ⟨wEthMktKey, true⟩, ⟨wPflKey, true⟩, ⟨wSolMktKey, false⟩]
def wIx : ByteArray := ByteArray.mk #[IxOp.clearDeadLeg]
def wTxSpecs : List SerializedAccSpec :=
  [⟨false, 255, 0, 1, 0, wDexKey, wProgId, 1000000, 136⟩,
   ⟨false, 255, 0, 1, 0, wEthMktKey, wProgId, 1000000, 464⟩,
   ⟨false, 255, 0, 1, 0, wPflKey, wProgId, 1000000, 976⟩,
   ⟨false, 255, 0, 0, 0, wSolMktKey, wProgId, 1000000, 464⟩]
def wDPairs (solSlot : UInt64) : List (List BufPiece × Nat × SerializedAccSpec) :=
  [(wDexPs, 136, wTxSpecs[0]), (wEthMktPs, 464, wTxSpecs[1]),
   (wPflPs solSlot, 976, wTxSpecs[2]), (wSolMktPs, 464, wTxSpecs[3])]
def wCallerPrivs : UInt64 → Option (Bool × Bool) :=
  pinCpiCallerSlots fun p =>
    let idxs := List.range wTxSpecs.length
    (idxs.find? fun i => p == accPtr ACC_MEM_LO wTxSpecs i + ABI.accLamportsOffset).bind fun i =>
      match wTxSpecs[i]? with
      | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
      | none => none
def wState (solSlot : UInt64) : SvmState :=
  serializeTxWithCpi (wChain solSlot) wMetas [] wIx wProgId defaultCpiHandler
def wFastState (solSlot : UInt64) : SvmState :=
  { mem := fastSerializeMem (wDPairs solSlot) 4 43384 wIx wProgId
    stackSp := STACK_MEM_HI, slot := 100, epochStartTimestamp := 0, epoch := 0,
    leaderScheduleEpoch := 0, unixTimestamp := 0, rent := (wChain solSlot).rent,
    callerProgramId := pubkeyToBytes wProgId, txDataAllocated := 0,
    cpiHandler := defaultCpiHandler, cpiTrace := []
    callerSlotPrivileges := wCallerPrivs }

private theorem find?_key_hit {a : ChainAcct} {xs : List ChainAcct} {k : Pubkey} (h : a.key = k) :
    (a :: xs).find? (fun x => x.key == k) = some a :=
  List.find?_cons_of_pos (by
    rw [h]
    exact beq_self_eq_true k)
private theorem find?_key_miss {a : ChainAcct} {xs : List ChainAcct} {k k' : Pubkey}
    (h : a.key = k') (hne : ¬ ((k' == k) = true)) :
    (a :: xs).find? (fun x => x.key == k) = xs.find? (fun x => x.key == k) :=
  List.find?_cons_of_neg (by
    rw [h]
    exact hne)
private theorem wLk0 (solSlot : UInt64) : (wChain solSlot).accts wDexKey = some wDexAcct := by
  change (wAccts solSlot).find? (fun a => a.key == wDexKey) = some wDexAcct
  unfold wAccts
  exact find?_key_hit rfl
private theorem wLk1 (solSlot : UInt64) : (wChain solSlot).accts wEthMktKey = some wEthMktAcct := by
  change (wAccts solSlot).find? (fun a => a.key == wEthMktKey) = some wEthMktAcct
  unfold wAccts
  rw [find?_key_miss (k' := wDexKey) rfl (by decide)]
  exact find?_key_hit rfl
private theorem wLk2 (solSlot : UInt64) : (wChain solSlot).accts wPflKey = some (wPflAcct solSlot) := by
  change (wAccts solSlot).find? (fun a => a.key == wPflKey) = some (wPflAcct solSlot)
  unfold wAccts
  rw [find?_key_miss (k' := wDexKey) rfl (by decide), find?_key_miss (k' := wEthMktKey) rfl (by decide)]
  exact find?_key_hit rfl
private theorem wLk3 (solSlot : UInt64) : (wChain solSlot).accts wSolMktKey = some wSolMktAcct := by
  change (wAccts solSlot).find? (fun a => a.key == wSolMktKey) = some wSolMktAcct
  unfold wAccts
  rw [find?_key_miss (k' := wDexKey) rfl (by decide), find?_key_miss (k' := wEthMktKey) rfl (by decide),
    find?_key_miss (k' := wPflKey) rfl (by decide)]
  exact find?_key_hit rfl
private theorem wPflLen (solSlot : UInt64) : piecesLen (wPflPs solSlot) = 976 := by
  simp only [wPflPs, piecesLen, BufPiece.len]
private theorem wTxSpecs_eq (solSlot : UInt64) : txAccSpecs (wChain solSlot) wMetas [] = wTxSpecs := by
  have s0 : (baOfPieces wDexPs).size = 136 := baOfPieces_size wDexPs
  have s1 : (baOfPieces wEthMktPs).size = 464 := baOfPieces_size wEthMktPs
  have s2 : (baOfPieces (wPflPs solSlot)).size = 976 := (baOfPieces_size _).trans (wPflLen solSlot)
  have s3 : (baOfPieces wSolMktPs).size = 464 := baOfPieces_size wSolMktPs
  unfold txAccSpecs wMetas
  simp only [txAccSpecsAux, Chain.acctOrEmpty, wLk0, wLk1, wLk2, wLk3,
    wDexAcct, wEthMktAcct, wPflAcct, wSolMktAcct, wAcct, s0, s1, s2, s3]
  decide +kernel
private theorem wState_eq_fast (solSlot : UInt64) : wState solSlot = wFastState solSlot := by
  have ofLk {k : Pubkey} {a : ChainAcct} (h : (wChain solSlot).accts k = some a) :
      ((wChain solSlot).acctOrEmpty k).data = a.data := by
    unfold Chain.acctOrEmpty
    rw [h]
  have hAll : ∀ j (h1 : j < (wMetas.zip wTxSpecs).length) (h2 : j < (wDPairs solSlot).length),
      ((wChain solSlot).acctOrEmpty ((wMetas.zip wTxSpecs)[j]'h1).1.key).data =
        baOfPieces ((wDPairs solSlot)[j]'h2).1 ∧
      piecesLen ((wDPairs solSlot)[j]'h2).1 = ((wDPairs solSlot)[j]'h2).2.1 ∧
      ((wMetas.zip wTxSpecs)[j]'h1).2 = ((wDPairs solSlot)[j]'h2).2.2 := by
    intro j h1 h2
    match j with
    | 0 => exact ⟨ofLk (wLk0 solSlot), rfl, rfl⟩
    | 1 => exact ⟨ofLk (wLk1 solSlot), rfl, rfl⟩
    | 2 => exact ⟨ofLk (wLk2 solSlot), wPflLen solSlot, rfl⟩
    | 3 => exact ⟨ofLk (wLk3 solSlot), rfl, rfl⟩
    | n + 4 => exact absurd h2 (Nat.not_lt.mpr (Nat.le_add_left 4 n))
  have hMem := serializeMem_eq_fast (wChain solSlot) wMetas [] wIx wProgId wTxSpecs (wDPairs solSlot)
    4 43384 (wTxSpecs_eq solSlot) rfl hAll rfl (by decide +kernel)
  unfold wState serializeTxWithCpi serializeTx wFastState wCallerPrivs
  rw [hMem, wTxSpecs_eq solSlot]
  rfl
private theorem wBounds (solSlot : UInt64) : AgaveTxBounds (wChain solSlot) wMetas [] wIx := by
  have s0 : (baOfPieces wDexPs).size = 136 := baOfPieces_size wDexPs
  have s1 : (baOfPieces wEthMktPs).size = 464 := baOfPieces_size wEthMktPs
  have s2 : (baOfPieces (wPflPs solSlot)).size = 976 := (baOfPieces_size _).trans (wPflLen solSlot)
  have s3 : (baOfPieces wSolMktPs).size = 464 := baOfPieces_size wSolMktPs
  refine ⟨by decide, ?_, ?_⟩
  · intro m hm
    simp only [wMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    all_goals
      simp only [Chain.acctOrEmpty, wLk0, wLk1, wLk2, wLk3, wDexAcct, wEthMktAcct, wPflAcct, wSolMktAcct,
        wAcct, s0, s1, s2, s3]
      decide
  · rw [wTxSpecs_eq solSlot]
    decide +kernel
private def stepErrCode (step : SvmStep Unit) (code : UInt64) : Bool :=
  match step with | .err e _ => e == code | .ok _ _ => false
private theorem of_stepErrCode {step : SvmStep Unit} {code : UInt64} (h : stepErrCode step code = true) :
    ∃ sErr, step = .err code sErr := by
  unfold stepErrCode at h
  cases step with
  | ok _ _ => cases h
  | err e sErr => exact ⟨sErr, congrArg (SvmStep.err · sErr) (beq_iff_eq.mp h)⟩
private def stepOk (step : SvmStep Unit) : Bool :=
  match step with | .ok () _ => true | .err _ _ => false
private theorem of_stepOk {step : SvmStep Unit} (h : stepOk step = true) : ∃ sPost, step = .ok () sPost := by
  unfold stepOk at h
  cases step with
  | err _ _ => cases h
  | ok u sPost =>
    cases u
    exact ⟨sPost, rfl⟩

/-- **Issue #160 Concrete Witness:** stale SOL sibling (`99 < 100`) reverts with `PErr.stalePortfolioLeg`;
    fresh SOL sibling (`100 = 100`, trailing live SOL market) succeeds with `sf > 0` and proves pre-exec &
    post-settle `lastRefreshSlot = 100` plus `Op13ShortfallSiblingsFresh`. -/
theorem handleClearDeadLeg_shortfall_siblings_fresh_witness :
    (legAt (wState 99) (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2)) 1).lastRefreshSlot = 99 ∧
    (∃ sErr, handleClearDeadLeg ACC_MEM_LO (wState 99) = .err PErr.stalePortfolioLeg sErr) ∧
    (∃ sErr, Core.dispatch ACC_MEM_LO (wState 99) = .err PErr.stalePortfolioLeg sErr) ∧
    (∃ (sPost : SvmState) (u : DMPCtx (wChain 100) wMetas [] wIx wProgId)
      (sClk sSettle : SvmState) (curSlot slotIdx sf : UInt64),
      handleClearDeadLeg ACC_MEM_LO (wState 100) = .ok () sPost ∧
      Core.dispatch ACC_MEM_LO (wState 100) = .ok () sPost ∧
      Core.Kernels.getClockSlot (wState 100) = .ok curSlot sClk ∧
      settleAndRefreshLeg (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2) slotIdx curSlot true sClk =
        .ok sf sSettle ∧
      curSlot = 100 ∧ slotIdx = 0 ∧ sf > 0 ∧
      Op13ShortfallSiblingsFresh ACC_MEM_LO (u.b.slotPtr 1) (u.b.slotPtr 2) u.b.progIdPtr curSlot sSettle ∧
      (legAt (wState 100) (u.b.dataPtr 2) 1).lastRefreshSlot = 100 ∧
      (legAt sSettle (u.b.dataPtr 2) 1).active ≠ 0 ∧
      (legAt sSettle (u.b.dataPtr 2) 1).side ≠ SIDE_FLAT ∧
      (legAt sSettle (u.b.dataPtr 2) 1).rawBasis > 0 ∧
      (legAt sSettle (u.b.dataPtr 2) 1).lastRefreshSlot = 100) := by
  have hStaleH : stepErrCode (handleClearDeadLeg ACC_MEM_LO (wFastState 99)) PErr.stalePortfolioLeg = true := by
    decide +kernel
  have hStaleD : stepErrCode (Core.dispatch ACC_MEM_LO (wFastState 99)) PErr.stalePortfolioLeg = true := by
    decide +kernel
  have hFreshD : stepOk (Core.dispatch ACC_MEM_LO (wFastState 100)) = true := by
    decide +kernel
  obtain ⟨sPost, hRunDF⟩ := of_stepOk hFreshD
  have hRunD : Core.dispatch ACC_MEM_LO (wState 100) = .ok () sPost := wState_eq_fast 100 ▸ hRunDF
  have hRunH : handleClearDeadLeg ACC_MEM_LO (wState 100) = .ok () sPost := by
    have hD := hRunDF
    unfold Core.dispatch at hD
    have hv100 := serializeTxWithCpi_valid_input_of_bounds (wChain 100) wMetas [] wIx wProgId
      defaultCpiHandler (wBounds 100)
    have hByte : (wState 100).readU8 (afterAccsPtr ACC_MEM_LO (txAccSpecs (wChain 100) wMetas []) + 8) =
        IxOp.clearDeadLeg := by
      have h0 := serializeTx_ix_byte (wChain 100) wMetas [] wIx wProgId (wBounds 100).2.2 (i := 0) (by decide)
      rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0] at h0
      exact (congrFun (serializeTxWithCpi_mem (wChain 100) wMetas [] wIx wProgId defaultCpiHandler) _).trans h0
    rw [← wState_eq_fast 100] at hD
    svm_symexec hD
    have hIxEq : ix = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs (wChain 100) wMetas []) + 8, UInt64.ofNat wIx.size⟩ :=
      (congrArg (fun t => t.2.2.1) (SvmStep.ok.inj (hv100.parseIxOnly_valid.symm.trans hparse)).1).symm
    rw [hIxEq] at hD
    dsimp only at hD
    rw [u64_add_0, hByte] at hD
    simpa only [show (IxOp.clearDeadLeg == IxOp.initDex) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.createMarket) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.initPortfolio) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.depositCollateral) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.withdrawCollateral) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.depositInsurance) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.withdrawInsurance) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.updateOracle) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.refreshLeg) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.trade) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.liquidate) = false from rfl,
      show (IxOp.clearDeadLeg == IxOp.clearDeadLeg) = true from rfl, Bool.false_eq_true, ↓reduceIte] using hD
  have hDisp := core_dispatch_clearDeadLeg_shortfall_siblings_fresh (wBounds 100) (by decide) (by decide) hRunD
  obtain ⟨u, sClk, sSettle, curSlot, slotIdx, sf, hClk, hFind, _, hSettle, hFresh⟩ := hDisp
  have hPtr (i : Nat) : u.b.dataPtr i = AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs i) := by
    change AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs (wChain 100) wMetas []) i) = _
    rw [wTxSpecs_eq 100]
  have hEval : (match Core.Kernels.getClockSlot (wFastState 100) with
    | .ok cs sc =>
      match findLegLoop (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2))
        (Market.read (wFastState 100) (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 1))).marketId 0 sc with
      | .ok idx _ =>
        match settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2)) idx cs true sc with
        | .ok sf' ss =>
          let L1 := legAt ss (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2)) 1
          (cs == 100) && (idx == 0) && decide (sf' > 0) &&
            (L1.active != 0) && (L1.side != SIDE_FLAT) && decide (L1.rawBasis > 0)
        | .err _ _ => false
      | .err _ _ => false
    | .err _ _ => false) = true := by decide +kernel
  have hClkF : Core.Kernels.getClockSlot (wFastState 100) = .ok curSlot sClk := wState_eq_fast 100 ▸ hClk
  have hFindF : findLegLoop (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2))
      (Market.read (wFastState 100) (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 1))).marketId 0 sClk =
      .ok slotIdx sClk := by
    have h1 : findLegLoop (u.b.dataPtr 2) (Market.read (wState 100) (u.b.dataPtr 1)).marketId 0 sClk =
        .ok slotIdx sClk := hFind
    rw [wState_eq_fast 100, hPtr 1, hPtr 2] at h1
    exact h1
  have hSettleF : settleAndRefreshLeg (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2)) slotIdx curSlot true sClk = .ok sf sSettle := by
    rw [← hPtr 0, ← hPtr 1, ← hPtr 2]
    exact hSettle
  simp only [hClkF, hFindF, hSettleF, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at hEval
  obtain ⟨⟨⟨⟨⟨hClkV, hSlotV⟩, hSfPos⟩, hAct1⟩, hSide1⟩, hRaw1⟩ := hEval
  rw [← hPtr 2] at hAct1 hSide1 hRaw1
  have hStaleSlot : (legAt (wFastState 99) (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2)) 1).lastRefreshSlot =
      99 := by decide +kernel
  obtain ⟨hFreshOp, hPreSib, _⟩ := hFresh hSfPos
  have hSolSlot : (legAt sSettle (u.b.dataPtr 2) 1).lastRefreshSlot = curSlot := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hAll⟩ := hFreshOp
    exact (hAll 1 (by decide) hAct1 hSide1).1
  have hPreSol : (legAt (wState 100) (u.b.dataPtr 2) 1).lastRefreshSlot = 100 :=
    (hPreSib 1 (by decide) (hSlotV ▸ by decide) (by
      have hA0 : (legAt (wFastState 100) (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2)) 1).active ≠ 0 := by
        decide +kernel
      change (legAt (wState 100) (u.b.dataPtr 2) 1).active ≠ 0
      rw [wState_eq_fast 100, hPtr 2]
      exact hA0) (by
      have hS0 : (legAt (wFastState 100) (AccountView.dataPtr (accPtr ACC_MEM_LO wTxSpecs 2)) 1).side ≠ SIDE_FLAT := by
        decide +kernel
      change (legAt (wState 100) (u.b.dataPtr 2) 1).side ≠ SIDE_FLAT
      rw [wState_eq_fast 100, hPtr 2]
      exact hS0)).trans hClkV
  refine ⟨wState_eq_fast 99 ▸ hStaleSlot, wState_eq_fast 99 ▸ of_stepErrCode hStaleH,
    wState_eq_fast 99 ▸ of_stepErrCode hStaleD,
    sPost, u, sClk, sSettle, curSlot, slotIdx, sf, hRunH, hRunD, hClk, hSettle, hClkV, hSlotV,
    hSfPos, hFreshOp, hPreSol, hAct1, hSide1, hRaw1, hSolSlot.trans hClkV⟩

end Percolator.Verify.TypedClearDeadLegFreshWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedClearDeadLegFreshWitness."
