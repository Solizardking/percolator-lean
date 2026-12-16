import Percolator.Verify.AbstractCoreInsDust
import Percolator.Verify.TypedComposition

/-!
Compiled insurance and buffer bridges for issue 107.

The winner bridge proves the exact fronting bound from the compiled saturated NAV,
cap calculation and availability check, with no external cap or arithmetic assumptions.
The shortfall bridge derives its addition bound from the compiled senior repayment.
The settlement bridge composes the actual gain or firewall loss execution, optional
active-to-wind-down flip, winner realization and margin synchronization.

The concrete witness executes both compiled kernels with `decide +kernel` and
instantiates the unconditional bridges. Dust routing uses the compiled exhaustive spec.

The Core record adapter below is conditional on its records. It does not derive them
from dispatch. The separate compiled withdrawal theorem derives signer membership and
both market laws from serialized execution. `combinedInsStep_withdrawal_obstruction`
proves why the existing combined insurance relation cannot cover signed cash withdrawals
at unchanged zero shares. This file therefore does not establish closure of issue 107.
-/
namespace Percolator.Verify.AbstractCoreInsBufLink

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input Percolator InsuranceModule
open Percolator.Verify.AbstractInsuranceSpecs Percolator.Verify.TypedModuleMathAndIns
open Percolator.Verify.TypedInsCoreLiveOpsLaw Percolator.Verify.AbstractBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness
open Percolator.Verify.TypedChainComposition (LiveOp mktOf HandlerPres TypedWorld)
open Percolator.Core.Kernels.Specs (Frame)

/-- The buffer-state ghost starting from market buffer cash `B1`. -/
private def bufStart (b : Nat) : BufferState := ⟨b, 0, 0, 0, 0⟩

/-- Every compiled Core handler preserves the typed world on every live op:
the discharged wire obligations `simpleOpsPres`, `vaultOpsPres` and
`tradeOpsPres` assembled by `TypedComposition.waveHandlers`. -/
theorem compiled_wire_pres_all_liveOps (w : TypedWorld) (op : LiveOp) :
    HandlerPres w op :=
  Percolator.Verify.TypedChainComposition.WaveHandlers.get
    (Percolator.Verify.TypedComposition.waveHandlers w) op

private theorem buf_of_step {perc poolKey : Pubkey} {b : BufferState} {m1 m2 : ChainAcct}
    (hstep : CombinedBufStep perc poolKey (bufStart (acctMktBuffer m1).toNat) b)
    (hb : b.cash = (acctMktBuffer m2).toNat := by
      dsimp only [bufStart]
      omega) :
    ∃ a b, CombinedBufStep perc poolKey a b ∧ BufferTrace a b ∧
      a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat :=
  ⟨bufStart (acctMktBuffer m1).toNat, b, hstep,
    combinedBufStep_refines_bufferTrace hstep, rfl, hb⟩

/-- Conditional adapter from Core financial records to the step laws and traces.
`exec` binds the buffer step to dispatch, but the financial records remain hypotheses.
The no-signature premise excludes an authorized pool insurance withdrawal. -/
theorem compiled_core_dispatch_ins_buf_laws {perc poolKey : Pubkey} {sg : List Pubkey}
    (op : LiveOp) {m1 m2 : ChainAcct} (exec : CoreBufExecution op m1 m2)
    (hInsRec : CoreLiveOpRecord op sg m1 m2) (hBufRec : CoreBufLiveOpRecord op sg m1 m2)
    (hL1 : isLiveMktAcct perc m1) (hL2 : isLiveMktAcct perc m2)
    (hAuthEq : acctMktInsuranceAuth m1 = poolKey) (hPoolNZ : poolKey ≠ Pubkey.zero)
    (hNoSig : poolKey ∉ sg) :
    MktInsStepLaw perc sg m1 m2 ∧ MktBufStepLaw perc sg m1 m2 ∧
      CombinedInsStep perc poolKey (acctMktMaxFrontBps m1).toNat
        ((acctMktInsurance m1).toNat, (acctMktInsFronted m1).toNat, 0,
          decide (acctMktStatus m1 = STATUS_RESOLVED))
        ((acctMktInsurance m2).toNat, (acctMktInsFronted m2).toNat, 0,
          decide (acctMktStatus m2 = STATUS_RESOLVED)) ∧
      ∃ a b, CombinedBufStep perc poolKey a b ∧ BufferTrace a b ∧
        a.cash = (acctMktBuffer m1).toNat ∧ b.cash = (acctMktBuffer m2).toNat := by
  have hInsLaw : MktInsStepLaw perc sg m1 m2 := mktInsStepLaw_of_any_core_liveOp op hInsRec
  have hBufLaw : MktBufStepLaw perc sg m1 m2 := mktBufStepLaw_of_any_core_buf_liveOp op hBufRec
  refine ⟨hInsLaw, hBufLaw,
    CombinedInsStep.coreMktStep hInsLaw hL1 hL2 hAuthEq hPoolNZ hNoSig rfl, ?_⟩
  cases op
  all_goals simp only [CoreBufLiveOpRecord] at hBufRec
  all_goals first
    | exact buf_of_step (CombinedBufStep.coreKeep (sg := sg) exec (by simp [BufKeepOp, BufChargeOp]) hBufRec rfl)
    | (obtain ⟨chg, hnet, -, -⟩ := hBufRec.2
       exact buf_of_step (CombinedBufStep.coreCharge (sg := sg) chg exec (by simp [BufChargeOp]) hBufRec hnet rfl))
    | (have hle : (acctMktBuffer m2).toNat ≤ (acctMktBuffer m1).toNat := hBufRec.2.2.2.2.1
       exact buf_of_step (CombinedBufStep.coreCharge (sg := sg)
         ((acctMktBuffer m1).toNat - (acctMktBuffer m2).toNat) exec (by simp [BufChargeOp]) hBufRec
         (by omega) rfl))
    | (obtain ⟨amt, hnet⟩ := hBufRec.1
       exact buf_of_step (CombinedBufStep.coreDeposit (sg := sg) amt exec hBufRec hnet rfl))
    | (obtain ⟨amt, -, hnet⟩ := hBufRec.2.2.2.2.2
       exact buf_of_step (CombinedBufStep.coreWithdraw (sg := sg) amt exec hBufRec hnet rfl))

/-! ### Concrete kernel-checked witness -/

/-- Byte function for the concrete witness market accounts: buffer, insurance,
fronted, total positive PnL, realized pool and the three cumulative counters. -/
private def witKByte (buf ins front tot rpool cumF cumR cumB : UInt64) (bps : UInt16)
    (st : UInt8) (i : Nat) : UInt8 :=
  if i = 0 then 0x4D
  else if i = 1 then 0x4B
  else if i = 2 then 0x54
  else if i = 3 then 0x50
  else if i = 4 then st
  else if i = 6 then bps.toUInt8
  else if i = 7 then (bps >>> 8).toUInt8
  else if 176 ≤ i ∧ i < 184 then (rpool >>> UInt64.ofNat (8 * (i - 176))).toUInt8
  else if 184 ≤ i ∧ i < 192 then (ins >>> UInt64.ofNat (8 * (i - 184))).toUInt8
  else if 192 ≤ i ∧ i < 200 then (tot >>> UInt64.ofNat (8 * (i - 192))).toUInt8
  else if 360 ≤ i ∧ i < 368 then (front >>> UInt64.ofNat (8 * (i - 360))).toUInt8
  else if 400 ≤ i ∧ i < 408 then (buf >>> UInt64.ofNat (8 * (i - 400))).toUInt8
  else if 440 ≤ i ∧ i < 448 then (cumF >>> UInt64.ofNat (8 * (i - 440))).toUInt8
  else if 448 ≤ i ∧ i < 456 then (cumR >>> UInt64.ofNat (8 * (i - 448))).toUInt8
  else if 456 ≤ i ∧ i < 464 then (cumB >>> UInt64.ofNat (8 * (i - 456))).toUInt8
  else 0

private def witKAcct (buf ins front tot rpool cumF cumR cumB : UInt64) (bps : UInt16)
    (st : UInt8) : ChainAcct :=
  ⟨Pubkey.zero, Pubkey.zero, 0,
    ByteArray.mk (Array.ofFn fun j : Fin 464 =>
      witKByte buf ins front tot rpool cumF cumR cumB bps st j.val), false⟩

private theorem witK_read_any (buf ins front tot rpool cumF cumR cumB : UInt64)
    (bps : UInt16) (st : UInt8) (i : Nat) :
    byteArrayRead (witKAcct buf ins front tot rpool cumF cumR cumB bps st).data i =
      witKByte buf ins front tot rpool cumF cumR cumB bps st i := by
  by_cases hi : i < 464
  · unfold witKAcct byteArrayRead
    have hsz : (ByteArray.mk (Array.ofFn fun j : Fin 464 =>
        witKByte buf ins front tot rpool cumF cumR cumB bps st j.val)).size = 464 := by
      simp [ByteArray.size]
    simp only [hsz, hi, ↓reduceDIte]
    exact Array.getElem_ofFn (h := by simp [hi])
  · have h0 : witKByte buf ins front tot rpool cumF cumR cumB bps st i = 0 := by
      unfold witKByte
      repeat rw [ite_eq_right (by omega)]
    have hsz : (witKAcct buf ins front tot rpool cumF cumR cumB bps st).data.size = 464 := by
      simp [witKAcct, ByteArray.size]
    unfold byteArrayRead
    simp only [hsz, show ¬ i < 464 from hi, ↓reduceDIte, h0]

/-- Concrete dex bytes: vault balance, insurance, residual and buffer totals. -/
private def witDexByte (i : Nat) : UInt8 :=
  if 88 ≤ i ∧ i < 96 then (10000 >>> UInt64.ofNat (8 * (i - 88))).toUInt8
  else if 104 ≤ i ∧ i < 112 then (1000 >>> UInt64.ofNat (8 * (i - 104))).toUInt8
  else if 112 ≤ i ∧ i < 120 then (1000 >>> UInt64.ofNat (8 * (i - 112))).toUInt8
  else if 128 ≤ i ∧ i < 136 then (1000 >>> UInt64.ofNat (8 * (i - 128))).toUInt8
  else 0

private def witKD : Ptr := ACC_MEM_LO
private def witKM : Ptr := ACC_MEM_LO + 1000
private def witKP : Ptr := ACC_MEM_LO + 2000
private def witKLP : Ptr := ACC_MEM_LO + 2144

private def witKState (buf ins front tot rpool cumF cumR cumB : UInt64) (bps : UInt16)
    (st : UInt8) : SvmState :=
  { stackSp := STACK_MEM_HI
    cpiHandler := fun mem _ => (0, mem)
    mem := fun x =>
      let i := x.toNat - ACC_MEM_LO.toNat
      if x.toNat < ACC_MEM_LO.toNat then 0
      else if i < 136 then witDexByte i
      else if 1000 ≤ i ∧ i < 1464 then
        witKByte buf ins front tot rpool cumF cumR cumB bps st (i - 1000)
      else 0 }

private theorem witK_frame : Frame witKD witKM witKP witKLP := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (dsimp only [witKD, witKM, witKP, witKLP, Dex.size, Market.size,
         PortfolioHeader.size, Leg.size, ACC_MEM_LO]
       svm_disjoint_ptrs)
    | decide

private def witPost64 (step : SvmStep UInt64) : SvmState :=
  match step with | .ok _ s => s | .err _ s => s

private theorem wit_run64 {step : SvmStep UInt64} {v : UInt64}
    (hok : (match step with | .ok x _ => decide (x = v) | .err _ _ => false) = true) :
    step = .ok v (witPost64 step) := by
  cases step with
  | ok x s =>
    have hx : x = v := by simpa using hok
    subst hx
    rfl
  | err => cases hok

private def witK0 : SvmState := witKState 400 900 100 300 0 0 0 0 10000 STATUS_ACTIVE
private def witKBefore : ChainAcct := witKAcct 400 900 100 300 0 0 0 0 10000 STATUS_ACTIVE
private def witKAfterR : ChainAcct := witKAcct 400 800 200 200 0 100 0 0 10000 STATUS_ACTIVE
private def witKAfterW : ChainAcct := witKAcct 250 1000 0 300 50 0 100 150 10000 STATUS_ACTIVE
private def witKPostR : SvmState :=
  witPost64 (Percolator.Core.Kernels.realizeWinnerPnl witKD witKM witKP 100 witK0)
private def witKPostW : SvmState :=
  witPost64 (Percolator.Core.Kernels.writeOffShortfall witKD witKM 150 true witK0)

private theorem witK_realize_run :
    Percolator.Core.Kernels.realizeWinnerPnl witKD witKM witKP 100 witK0 = .ok 0 witKPostR :=
  wit_run64 (by decide +kernel)

private theorem witK_writeOff_run :
    Percolator.Core.Kernels.writeOffShortfall witKD witKM 150 true witK0 = .ok 150 witKPostW :=
  wit_run64 (by decide +kernel)

private theorem witK_before : Market.read witK0 witKM = mktOf witKBefore := by decide +kernel
private theorem witK_afterR : Market.read witKPostR witKM = mktOf witKAfterR := by decide +kernel
private theorem witK_afterW : Market.read witKPostW witKM = mktOf witKAfterW := by decide +kernel

/-- Concrete kernel-checked executions of compiled `realizeWinnerPnl`
(fronting `A = 100 > 0`, preserving `I + F = 1000` and the buffer `400`) and
compiled `writeOffShortfall` (charging `min(150, 400) = 150` from the buffer),
instantiating both compiled bridges to the two step laws. -/
theorem compiled_core_settle_ins_buf_witness :
    (∃ m1 m2, MktInsStepLaw Pubkey.zero [] m1 m2 ∧ MktBufStepLaw Pubkey.zero [] m1 m2 ∧
      (acctMktInsurance m1).toNat = 900 ∧ (acctMktInsurance m2).toNat = 800 ∧
      (acctMktInsFronted m1).toNat = 100 ∧ (acctMktInsFronted m2).toNat = 200 ∧
      (acctMktBuffer m1).toNat = 400 ∧ (acctMktBuffer m2).toNat = 400) ∧
    (∃ m1 m2, MktInsStepLaw Pubkey.zero [] m1 m2 ∧ MktBufStepLaw Pubkey.zero [] m1 m2 ∧
      (acctMktBuffer m1).toNat = 400 ∧ (acctMktBuffer m2).toNat = 250 ∧
      (acctMktInsurance m2).toNat = 1000 ∧ (acctMktInsFronted m2).toNat = 0) := by
  have hLawR : MktInsStepLaw Pubkey.zero [] witKBefore witKAfterR ∧
      MktBufStepLaw Pubkey.zero [] witKBefore witKAfterR :=
    compiled_realizeWinnerPnl_laws witK_frame 100 0 rfl rfl rfl rfl ⟨by decide, by decide⟩
      witK_realize_run witK_before.symm witK_afterR.symm
  have hLawW : MktInsStepLaw Pubkey.zero [] witKBefore witKAfterW ∧
      MktBufStepLaw Pubkey.zero [] witKBefore witKAfterW :=
    compiled_writeOffShortfall_laws witK_frame 150 150 true rfl rfl rfl rfl
      witK_writeOff_run witK_before.symm witK_afterW.symm
  refine ⟨⟨witKBefore, witKAfterR, hLawR.1, hLawR.2, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨witKBefore, witKAfterW, hLawW.1, hLawW.2, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [witKBefore, witKAfterR, witKAfterW, acctMktInsurance, acctMktInsFronted,
      acctMktBuffer, byteArrayReadU64, byteArrayReadU32, witK_read_any,
      show MktOff.insurance.toNat = 184 from rfl,
      show MktOff.insFronted.toNat = 360 from rfl,
      show MktOff.buffer.toNat = 400 from rfl]
    decide +kernel

end Percolator.Verify.AbstractCoreInsBufLink

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreInsBufLink."
