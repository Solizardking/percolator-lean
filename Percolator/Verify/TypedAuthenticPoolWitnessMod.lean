import Percolator.Verify.TypedAuthenticPoolWitnessCoreRun
import Percolator.Verify.AbstractAuthenticModuleDepositStage

/-!
Outer `InsuranceModule.dispatch` setup and pre-CPI symbolic forward execution for the concrete
funded deposit witness: equates `witInitState` with the O(1) flat memory state `witFlatInit`,
executes `depPreInit`, `depInitReceipt`, `depWrites`, and `cpiDepSetup` symbolically with full
`MemStackOr` frame tracking, and reduces `InsuranceModule.dispatch ACC_MEM_LO witInitState` to
`sysInvokeSignedC` followed by `sysLog64`.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessMod

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.AbstractAuthenticModuleDepositStage
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessCoreRun
open ConstructiveAuto TxForward SymExec FrameAuto

abbrev witA (k : Nat) : AccountView := accPtr ACC_MEM_LO witSpecs k
abbrev witIxPtr : Ptr := afterAccsPtr ACC_MEM_LO witSpecs + 8
abbrev witProgPtr : Ptr := afterAccsPtr ACC_MEM_LO witSpecs + 8 + 9
abbrev witBuf : Ptr := STACK_MEM_HI - 656
abbrev witInfos : Ptr := STACK_MEM_HI - 504

def witModFns : List (Nat → UInt8) :=
  [witPoolFn 0, witRecFn, fun _ => 0, witDexFn, witMktFn, witTokFn witUserKey 1000,
   witMintFn, witTokFn concreteTypedWorld.vaultKey 4000, fun _ => 0, fun _ => 0]

private def modSlotByte (spec : SerializedAccSpec) (fn : Nat → UInt8) (off : Nat) : UInt8 :=
  if off == 0 then ABI.nonDupMarker
  else if off == 1 then spec.isSigner
  else if off == 2 then spec.isWritable
  else if off == 3 then spec.isExecutable
  else if off < 8 then 0
  else if off < 40 then pubkeyByte spec.key (off - 8)
  else if off < 72 then pubkeyByte spec.owner (off - 40)
  else if off < 80 then u64Byte spec.lamports (off - 72)
  else if off < 88 then u64Byte spec.dataLen (off - 80)
  else if off < 88 + spec.dataLen.toNat then fn (off - 88)
  else 0

private def modReadAccs (rel : Nat) : List (SerializedAccSpec × (Nat → UInt8)) → UInt8
  | [] => 0
  | (spec, fn) :: rest =>
    if rel < spec.stride.toNat then modSlotByte spec fn rel
    else modReadAccs (rel - spec.stride.toNat) rest

def witModMem (addr : UInt64) : UInt8 :=
  let totalAccs := totalAccsBytes witSpecs
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else
    let r := addr.toNat - ACC_MEM_LO.toNat
    if r < 8 then u64Byte 10 r
    else if r < 8 + totalAccs then modReadAccs (r - 8) (witSpecs.zip witModFns)
    else if r < 8 + totalAccs + 8 then u64Byte 9 (r - (8 + totalAccs))
    else if r < 8 + totalAccs + 8 + 9 then
      let k := r - (8 + totalAccs + 8)
      if k == 0 then 1 else u64Byte 100 (k - 1)
    else if r < 8 + totalAccs + 8 + 9 + 32 then
      pubkeyByte witModId (r - (8 + totalAccs + 8 + 9))
    else 0

private theorem slotByte_mkBytes (spec : SerializedAccSpec) (n : Nat) (fn : Nat → UInt8)
    (hLen : spec.dataLen.toNat = n) (hNd : spec.isDup = false) (off : Nat) :
    slotByte spec (mkBytes n fn) off = modSlotByte spec fn off := by
  unfold slotByte modSlotByte
  simp only [hNd, Bool.false_eq_true, ↓reduceIte, mkBytes_size, hLen, byteArrayRead_mkBytes]
  repeat (first | split | rfl | omega)

private theorem slotByte_empty (spec : SerializedAccSpec)
    (hLen : spec.dataLen.toNat = 0) (hNd : spec.isDup = false) (off : Nat) :
    slotByte spec ByteArray.empty off = modSlotByte spec (fun _ => 0) off := by
  unfold slotByte modSlotByte
  simp only [hNd, Bool.false_eq_true, ↓reduceIte, hLen, ByteArray.size_empty]
  repeat (first | split | rfl)

private theorem readAccs_cons {c : Chain} {m : TxAccMeta} {spec : SerializedAccSpec}
    {fn : Nat → UInt8} {ms : List (TxAccMeta × SerializedAccSpec)}
    {fs : List (SerializedAccSpec × (Nat → UInt8))} {rel : Nat}
    (hH : ∀ off, slotByte spec (c.acctOrEmpty m.key).data off = modSlotByte spec fn off)
    (hT : ∀ r, readAccsMem c r ms = modReadAccs r fs) :
    readAccsMem c rel ((m, spec) :: ms) = modReadAccs rel ((spec, fn) :: fs) := by
  unfold readAccsMem modReadAccs
  split
  · exact hH rel
  · exact hT (rel - spec.stride.toNat)

private theorem witIx_byte (k : Nat) (hk : k < 9) :
    byteArrayRead witIx k = if k == 0 then 1 else u64Byte 100 (k - 1) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

theorem witInitState_mem_eq : serializeMem witChain0 witMetas [witUserKey] witIx witModId = witModMem := by
  funext addr
  unfold serializeMem witModMem
  rw [witSpecs_eq]
  have hIxSz : witIx.size = 9 := rfl
  rw [hIxSz]
  dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · unfold witMetas witSpecs witModFns
        simp only [List.zip_cons_cons, List.zip_nil_right]
        apply readAccs_cons (fun o => by
          change slotByte _ (mkBytes 168 (witPoolFn 0)) o = _
          exact slotByte_mkBytes _ 168 _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ (mkBytes 136 witRecFn) o = _
          exact slotByte_mkBytes _ 136 _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ ByteArray.empty o = _
          exact slotByte_empty _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ (mkBytes 136 witDexFn) o = _
          exact slotByte_mkBytes _ 136 _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ (mkBytes 464 witMktFn) o = _
          exact slotByte_mkBytes _ 464 _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ (mkBytes 165 (witTokFn witUserKey 1000)) o = _
          exact slotByte_mkBytes _ 165 _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ (mkBytes 82 witMintFn) o = _
          exact slotByte_mkBytes _ 82 _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ (mkBytes 165 (witTokFn concreteTypedWorld.vaultKey 4000)) o = _
          exact slotByte_mkBytes _ 165 _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ ByteArray.empty o = _
          exact slotByte_empty _ rfl rfl o)
        intro _
        apply readAccs_cons (fun o => by
          change slotByte _ ByteArray.empty o = _
          exact slotByte_empty _ rfl rfl o)
        intro _
        rfl
      · split
        · rfl
        · split
          · next _ _ _ _ hIx => exact witIx_byte _ (by omega)
          · rfl

def witFlatInit : SvmState :=
  { mem := witModMem, stackSp := STACK_MEM_HI, slot := 10,
    callerProgramId := pubkeyToBytes witModId, txDataAllocated := 0,
    cpiHandler := witCpi, linkedCalleeProgs := [pubkeyToBytes concreteTypedWorld.progId],
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((List.range witSpecs.length).find? fun i =>
          p == accPtr ACC_MEM_LO witSpecs i + ABI.accLamportsOffset).bind fun i =>
        match witSpecs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none }

theorem witInitState_eq_flat : witInitState = witFlatInit := by
  unfold witInitState serializeLinkedCoreTx serializeTxWithCpi serializeTx witFlatInit
  simp only [witInitState_mem_eq, witSpecs_eq]
  rfl

theorem witFlat_validInput : ValidSerializedInput witFlatInit ACC_MEM_LO witSpecs 9 := by
  have hV := serializeLinkedCoreTx_valid_input_of_bounds concreteTypedWorld.progId witChain0 witMetas
    [witUserKey] witIx witModId witCpi witBounds
  rw [witSpecs_eq] at hV
  change ValidSerializedInput witInitState ACC_MEM_LO witSpecs 9 at hV
  rwa [witInitState_eq_flat] at hV

def cpiDepSetup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (op : UInt8 := IxOp.depositInsurance) : SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 152
  let data := buf + 544
  storeU8 data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) owner 0 1
  CPI.writeMeta (metas + 48) srcTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vaultPda 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) owner
  CPI.writeAccountInfo (infos + 168) srcTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vaultPda
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  pure (buf, infos)

theorem cpiDepositInsurance_eq_setup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (cpiDepSetup percProg accs7Ptr amount op >>= fun bi =>
        sysInvokeSignedC bi.1 bi.2 7 0 0 >>= fun rc =>
        SolanaM.require (rc == 0) rc) := by
  simp only [cpiDepositInsurance, cpiDepSetup, bind_assoc, pure_bind]

def witPreProg : SolanaM (Ptr × Ptr × UInt64 × UInt64 × UInt64 × UInt64) := do
  let r ← depPreInit 0 ACC_MEM_LO
  depInitReceipt r.1.receipt r.1.pool r.1.owner
  let accs7 ← depWrites r.1 r.2.2.1 r.2.2.2.1
  let (buf, infos) ← cpiDepSetup r.1.core accs7 r.2.1 (poolDepositOp 0)
  pure (buf, infos, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)

private theorem dispatch_eq_depositK0 {s : SvmState} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice}
    {progId : Ptr} (hP : parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix, progId) s)
    (hL1 : ix.len ≥ 1) (hOp1 : s.readU8 (ix.ptr + 0) = 1) (hGe1 : n ≥ 1)
    (hSz0 : s.readU64 (acc0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)
    (hK0 : s.readU8 (AccountView.dataPtr acc0 + InsPoolOff.poolKind) = 0) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s := by
  unfold InsuranceModule.dispatch handleDeposit peekPoolKind
  have hNe0 : ((1 : UInt8) == 0) = false := rfl
  have hEq1 : ((1 : UInt8) == 1) = true := rfl
  simp only [Bind.bind, SolanaM.bind, hP, SolanaM.require, decide_eq_true hL1, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hOp1, hNe0, hEq1, Bool.false_eq_true, AccountView.dataLen,
    rawLoadU64, decide_eq_true hGe1, decide_eq_true hSz0, Bool.and_self, hK0]

private theorem handleDepositK0_eq_preProg :
    handleDepositK 0 ACC_MEM_LO =
      (witPreProg >>= fun x =>
        sysInvokeSignedC x.1 x.2.1 7 0 0 >>= fun rc =>
        SolanaM.require (rc == 0) rc >>= fun _ =>
        log64 EVT_INS_DEPOSIT x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  rw [handleDepositK_eq_stages]
  simp only [witPreProg, cpiDepositInsurance_eq_setup, bind_assoc, pure_bind]

private theorem dispatch_from_pre_gen {s sPre sAfter : SvmState}
    (hOp : InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK 0 ACC_MEM_LO s)
    (hPre : witPreProg s = .ok (witBuf, witInfos, 100, 100, 600, 500) sPre)
    (hSys : sysInvokeSignedC witBuf witInfos 7 0 0 sPre = .ok 0 sAfter) :
    InsuranceModule.dispatch ACC_MEM_LO s =
      sysLog64 EVT_INS_DEPOSIT 100 100 600 500 sAfter := by
  rw [hOp, congrFun handleDepositK0_eq_preProg s]
  simp only [Bind.bind, SolanaM.bind, hPre, hSys, SolanaM.require, beq_self_eq_true, ↓reduceIte,
    SolanaM.pure, log64]

private theorem witFlat_op1 : witFlatInit.readU8 (witIxPtr + 0) = 1 :=
  show witModMem (witIxPtr + 0) = 1 by decide

private theorem witFlat_sz0 : witFlatInit.readU64 (witA 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind := by
  rw [← memReadU64_eq_readU64]
  change memReadU64 witModMem (witA 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind
  decide

private theorem witFlat_k0 : witFlatInit.readU8 (AccountView.dataPtr (witA 0) + InsPoolOff.poolKind) = 0 :=
  show witModMem (AccountView.dataPtr (witA 0) + InsPoolOff.poolKind) = 0 by decide

theorem dispatch_from_pre {sPre sAfter : SvmState}
    (hPre : witPreProg witFlatInit = .ok (witBuf, witInfos, 100, 100, 600, 500) sPre)
    (hSys : sysInvokeSignedC witBuf witInfos 7 0 0 sPre = .ok 0 sAfter) :
    InsuranceModule.dispatch ACC_MEM_LO witInitState =
      sysLog64 EVT_INS_DEPOSIT 100 100 600 500 sAfter := by
  rw [witInitState_eq_flat]
  have hOp := dispatch_eq_depositK0 witFlat_validInput.parseIxOnly_valid (by decide)
    witFlat_op1 (by decide) witFlat_sz0 witFlat_k0
  exact dispatch_from_pre_gen hOp hPre hSys

end Percolator.Verify.TypedAuthenticPoolWitnessMod
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessMod."
