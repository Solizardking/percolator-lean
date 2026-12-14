import Percolator.Verify.TypedAuthenticPoolWitnessSetup
import LeanSVM.Verify.ConstructiveAuto

/-!
Initial chain invariant, snapshot, and compiled Core `handleDepositInsurance` callee execution
(with authentic SPL token `transferChecked`) for the concrete funded deposit witness.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessCore

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedAuthenticPoolWitnessSetup
open ConstructiveAuto TxForward SymExec MathSpecs FrameAuto

theorem witChain0_inv : concreteTypedWorld.Inv witChain0 := by
  refine ⟨witDexAcct, witVaultAcct, rfl, ⟨rfl, mkBytes_size 136 _, ?_⟩, ?_, ?_,
    rfl, ⟨rfl, mkBytes_size 165 _, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dexOf Dex.readBytes
    simp only [witDexAcct, byteArrayReadU32_mkBytes]
    decide
  · unfold dexOf Dex.readBytes
    simp only [witDexAcct, byteArrayReadPubkey_mkBytes]
    decide
  · unfold DexBucketsConserved dexOf Dex.readBytes
    simp only [witDexAcct, byteArrayReadU64_mkBytes]
    decide
  · unfold ChainAcct.splState
    simp only [witVaultAcct, byteArrayRead_mkBytes]
    decide
  · unfold ChainAcct.splMint dexOf Dex.readBytes
    simp only [witVaultAcct, witDexAcct, byteArrayReadPubkey_mkBytes]
    decide
  · unfold ChainAcct.splOwner
    simp only [witVaultAcct, byteArrayReadPubkey_mkBytes]
    decide
  · unfold ChainAcct.splDelegateOpt
    simp only [witVaultAcct, byteArrayReadU32_mkBytes]
    decide
  · unfold dexOf Dex.readBytes ChainAcct.splAmount
    simp only [witDexAcct, witVaultAcct, byteArrayReadU64_mkBytes]
    decide
  · intro k a ha hM _
    rcases witAccts_size_mem ha with rfl | hSz
    · unfold MktGlobalInv mktOf Market.readBytes
      simp only [witMktAcct, byteArrayRead_mkBytes, byteArrayReadU16_mkBytes, byteArrayReadU64_mkBytes]
      decide
    · exact absurd hM.2.1 hSz.1
  · intro k a ha hP _
    rcases witAccts_size_mem ha with rfl | hSz
    · exact absurd hP.2.1 (by
        rw [witMktAcct, mkBytes_size]
        decide)
    · exact absurd hP.2.1 hSz.2

def witSnap0 : Snapshot witTracking where
  chain := witChain0
  nav := ⟨witMktAcct, 500, ⟨500, 500, 500, 0, 0⟩⟩
  bound := by
    refine ⟨rfl, ⟨rfl, mkBytes_size 464 _, ?_⟩, ?_, ?_, ?_, ?_,
      ⟨witInsPoolAcct, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨witBufPoolAcct, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · unfold acctMagic
      simp only [witMktAcct, byteArrayReadU32_mkBytes]
      decide
    · simp only [witMktAcct, byteArrayReadU64_mkBytes]
      decide
    · unfold acctMktInsuranceAuth
      simp only [witMktAcct, byteArrayReadPubkey_mkBytes]
      decide
    · unfold acctMktBufferAuth
      simp only [witMktAcct, byteArrayReadPubkey_mkBytes]
      decide
    · unfold acctMktMaxFrontBps
      simp only [witMktAcct, byteArrayReadU16_mkBytes]
      decide
    · rw [witInsPoolAcct, mkBytes_size]
      decide
    · simp only [witInsPoolAcct, byteArrayReadU32_mkBytes]
      decide
    · simp only [witInsPoolAcct, byteArrayRead_mkBytes]
      decide
    · simp only [witInsPoolAcct, byteArrayReadPubkey_mkBytes]
      decide
    · simp only [witInsPoolAcct, witMktAcct, byteArrayReadU64_mkBytes]
      decide
    · simp only [witInsPoolAcct, byteArrayReadU64_mkBytes]
      decide
    · rw [witBufPoolAcct, mkBytes_size]
      decide
    · simp only [witBufPoolAcct, byteArrayReadU32_mkBytes]
      decide
    · simp only [witBufPoolAcct, byteArrayRead_mkBytes]
      decide
    · simp only [witBufPoolAcct, byteArrayReadPubkey_mkBytes]
      decide
    · simp only [witBufPoolAcct, witMktAcct, byteArrayReadU64_mkBytes]
      decide
    · simp only [witBufPoolAcct, byteArrayReadU64_mkBytes]
      decide
    · unfold acctMktBuffer
      simp only [witMktAcct, byteArrayReadU64_mkBytes]
      decide

private def mkCS (key owner : Pubkey) (dataLen : UInt64) (isS isW : Bool) (isEx : UInt8 := 0) :
    SerializedAccSpec :=
  { key, owner, lamports := 1000, dataLen,
    isSigner := if isS then 1 else 0, isWritable := if isW then 1 else 0, isExecutable := isEx }

def witCoreSpecs : List SerializedAccSpec :=
  [mkCS concreteTypedWorld.dexKey concreteTypedWorld.progId 136 false true,
   mkCS witMktKey concreteTypedWorld.progId 464 false true,
   mkCS witUserKey systemProgId 0 true false,
   mkCS witUserTokKey splTokenProgId 165 false true,
   mkCS witMintKey splTokenProgId 82 false false,
   mkCS concreteTypedWorld.vaultKey splTokenProgId 165 false true,
   mkCS splTokenProgId systemProgId 0 false false 1]

def witCoreA (k : Nat) : AccountView := accPtr ACC_MEM_LO witCoreSpecs k
def witCoreIx : Ptr := afterAccsPtr ACC_MEM_LO witCoreSpecs + 8

private def coreSlotByte (spec : SerializedAccSpec) (fn : Nat → UInt8) (off : Nat) : UInt8 :=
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

private def coreReadAccs (rel : Nat) : List (SerializedAccSpec × (Nat → UInt8)) → UInt8
  | [] => 0
  | (spec, fn) :: rest =>
    if rel < spec.stride.toNat then coreSlotByte spec fn rel
    else coreReadAccs (rel - spec.stride.toNat) rest

def witCoreDataFns : List (Nat → UInt8) :=
  [witDexFn, witMktFn, fun _ => 0, witTokFn witUserKey 1000, witMintFn,
   witTokFn concreteTypedWorld.vaultKey 4000, fun _ => 0]

def witCoreMem (addr : UInt64) : UInt8 :=
  let totalAccs := totalAccsBytes witCoreSpecs
  if addr.toNat < ACC_MEM_LO.toNat then 0
  else
    let r := addr.toNat - ACC_MEM_LO.toNat
    if r < 8 then u64Byte 7 r
    else if r < 8 + totalAccs then coreReadAccs (r - 8) (witCoreSpecs.zip witCoreDataFns)
    else if r < 8 + totalAccs + 8 then u64Byte 9 (r - (8 + totalAccs))
    else if r < 8 + totalAccs + 8 + 9 then
      let k := r - (8 + totalAccs + 8)
      if k == 0 then IxOp.depositInsurance else u64Byte 100 (k - 1)
    else if r < 8 + totalAccs + 8 + 9 + 32 then
      pubkeyByte concreteTypedWorld.progId (r - (8 + totalAccs + 8 + 9))
    else 0

def witCoreCs : SvmState :=
  { mem := witCoreMem, stackSp := STACK_MEM_HI,
    callerProgramId := pubkeyToBytes concreteTypedWorld.progId,
    txDataAllocated := 0, cpiHandler := defaultCpiHandler, linkedCalleeProgs := [],
    cpiBaselineMem := some witCoreMem, cpiBaselineSlots := cpiBaselineSlotsOf witCoreSpecs,
    callerSlotPrivileges := pinCpiCallerSlots fun p =>
      ((List.range witCoreSpecs.length).find? fun i =>
          p == witCoreA i + ABI.accLamportsOffset).bind fun i =>
        match witCoreSpecs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none }

private instance (a l x : Ptr) : Decidable (inSpan a l x) := inferInstanceAs (Decidable (_ ∧ _))
private instance (a l : Ptr) : Decidable (SpanValid a l) := inferInstanceAs (Decidable (_ ∧ _))

theorem witCore_validInput : ValidSerializedInput witCoreCs ACC_MEM_LO witCoreSpecs 9 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  intro k hk
  have hL : witCoreSpecs.length = 7 := rfl
  have hk7 : k < 7 := hL ▸ hk
  match k, hk7 with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ =>
    refine ⟨by decide +revert, by decide +revert, by decide +revert, by decide +revert,
      by decide +revert, by decide +revert, by decide +revert, by decide +revert, by decide +revert⟩

abbrev cIns : Ptr := dataPtr (witCoreA 1) + Market.insuranceOff
abbrev cTot : Ptr := dataPtr (witCoreA 0) + Dex.totalInsuranceOff
abbrev cVlt : Ptr := dataPtr (witCoreA 0) + Dex.vaultBalanceOff
abbrev cSrc : Ptr := dataPtr (witCoreA 3) + 64
abbrev cDst : Ptr := dataPtr (witCoreA 5) + 64
def witCoreWr : List Ptr := [cSrc, cDst, cIns, cTot, cVlt]
def witCoreWrite (x : Ptr) : Prop := ∃ q ∈ witCoreWr, inSpan q 8 x
def witCoreOff (p l : Ptr) : Bool :=
  witCoreWr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)
theorem witCore_av {p l : Ptr} (h : witCoreOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ witCoreWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'
def witCoreDWr : List Ptr := [cIns, cTot, cVlt]
def witCoreDWrite (x : Ptr) : Prop := ∃ q ∈ witCoreDWr, inSpan q 8 x
def witCoreDOff (p l : Ptr) : Bool :=
  witCoreDWr.all fun q => decide (q.toNat + (8 : Ptr).toNat ≤ p.toNat ∨ p.toNat + l.toNat ≤ q.toNat)
theorem witCore_dav {p l : Ptr} (h : witCoreDOff p l = true) (x : Ptr) :
    inSpan p l x → ¬ witCoreDWrite x :=
  fun hx ⟨q, hq, h'⟩ =>
    not_inSpan_of_spansDisjoint (of_decide_eq_true (p := _ ∨ _) (List.all_eq_true.mp h q hq)) hx h'

theorem witCore_xfer :
    TransferInputs witCoreCs (witCoreA 6) (witCoreA 3) (witCoreA 4) (witCoreA 5) (witCoreA 2)
      (witCoreCs.readU64 (witCoreIx + 1)) (witCoreCs.readU8 (dataPtr (witCoreA 0) + Dex.decimalsOff)) := by
  refine ⟨rfl, by decide, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    (by decide : _ = witMintKey).trans (by decide : _ = witMintKey).symm,
    (by decide : _ = witMintKey).trans (by decide : _ = witMintKey).symm, by decide, by decide,
    (by decide : _ = witUserKey).trans (by decide : _ = witUserKey).symm, by decide, by decide,
    fun x hx y hy hxy => ?_, Or.inl (by decide), Or.inl (by decide), by decide, by decide, ?_, by decide, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl | rfl
    all_goals rcases hy with rfl | rfl | rfl | rfl
    all_goals first | rfl | exact absurd hxy (by decide)
  · intro _
    exact ⟨by decide, by decide⟩
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    all_goals unfold CallerAccount
    all_goals decide

private theorem invoke_bl {s t : SvmState} {ix infos n seeds ns rc : UInt64}
    (run : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.cpiBaselineMem = (if s.cpiBaselineMem.isSome then some t.mem else s.cpiBaselineMem) ∧
      t.cpiBaselineSlots = s.cpiBaselineSlots := by
  unfold sysInvokeSignedC at run
  dsimp only at run
  repeat first | split at run | contradiction
  all_goals cases run
  all_goals simp_all

theorem witCore_xfer_bl {t : SvmState}
    (run : CPI.tokenTransferChecked (witCoreA 6) (witCoreA 3) (witCoreA 4) (witCoreA 5) (witCoreA 2)
      (witCoreCs.readU64 (witCoreIx + 1)) (witCoreCs.readU8 (dataPtr (witCoreA 0) + Dex.decimalsOff))
      witCoreCs = .ok () t) :
    t.cpiBaselineMem = some t.mem ∧ t.cpiBaselineSlots = witCoreCs.cpiBaselineSlots := by
  have hDef : CPI.tokenTransferChecked (witCoreA 6) (witCoreA 3) (witCoreA 4) (witCoreA 5) (witCoreA 2)
      (witCoreCs.readU64 (witCoreIx + 1)) (witCoreCs.readU8 (dataPtr (witCoreA 0) + Dex.decimalsOff))
      witCoreCs =
      (do
        let accs4 ← stackAlloc 32
        storeU64 accs4 0 (witCoreA 3)
        storeU64 accs4 8 (witCoreA 4)
        storeU64 accs4 16 (witCoreA 5)
        storeU64 accs4 24 (witCoreA 2)
        SplTokenSpecs.mirrorExecTransferChecked (witCoreA 6) accs4 (witCoreCs.readU64 (witCoreIx + 1))
          (witCoreCs.readU8 (dataPtr (witCoreA 0) + Dex.decimalsOff)) 0) witCoreCs := rfl
  rw [hDef] at run
  unfold SplTokenSpecs.mirrorExecTransferChecked at run
  svm_symexec +split run
  obtain ⟨hBase, hSlots⟩ := invoke_bl hcpi
  have mf {p a : Ptr} {w sg : UInt8} {s u : SvmState} (h : CPI.writeMeta p a w sg s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have inf {p a : Ptr} {s u : SvmState} (h : CPI.writeAccountInfo p a s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have ix {p pk mp nm dp dl : Ptr} {s u : SvmState}
      (h : CPI.writeInstruction p pk mp nm dp dl s = .ok () u) :
      u.cpiBaselineMem = s.cpiBaselineMem ∧ u.cpiBaselineSlots = s.cpiBaselineSlots := by
    cases h
    exact ⟨rfl, rfl⟩
  have m0 := mf hwriteMeta
  have m1 := mf hwriteMeta_1
  have m2 := mf hwriteMeta_2
  have m3 := mf hwriteMeta_3
  have i0 := inf hwriteAccountInfo
  have i1 := inf hwriteAccountInfo_1
  have i2 := inf hwriteAccountInfo_2
  have i3 := inf hwriteAccountInfo_3
  have i4 := ix hwriteInstruction
  have base : s₁₈.cpiBaselineMem = witCoreCs.cpiBaselineMem := by
    rw [i4.1, i3.1, i2.1, i1.1, i0.1, m3.1, m2.1, m1.1, m0.1]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  have slots : s₁₈.cpiBaselineSlots = witCoreCs.cpiBaselineSlots := by
    rw [i4.2, i3.2, i2.2, i1.2, i0.2, m3.2, m2.2, m1.2, m0.2]
    simp only [hs₉, hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    rfl
  exact ⟨by simpa only [base, show witCoreCs.cpiBaselineMem.isSome = true from rfl, ite_true] using hBase,
    hSlots.trans slots⟩

end Percolator.Verify.TypedAuthenticPoolWitnessCore
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessCore."
