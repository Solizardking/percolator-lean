import Percolator.Verify.TypedAuthenticPoolWitnessWrites
import Percolator.Verify.AbstractAuthenticLinkedCommitWriteback

/-!
CPI invocation identity, privilege validation, account-info resolution, and `cpiMetaAllowsWrite`/
`cpiMetaAllowsSign` evaluation for the concrete 7-account Core CPI in the funded deposit witness.
-/
namespace Percolator.Verify.TypedAuthenticPoolWitnessCpi

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Input LeanSVM.Verify.AgaveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.AbstractAuthenticLinkedCommitWriteback
open Percolator.Verify.TypedAuthenticPoolWitnessSetup Percolator.Verify.TypedAuthenticPoolWitnessCore
open Percolator.Verify.TypedAuthenticPoolWitnessCoreRun Percolator.Verify.TypedAuthenticPoolWitnessMod
open Percolator.Verify.TypedAuthenticPoolWitnessPre Percolator.Verify.TypedAuthenticPoolWitnessWrites
open ConstructiveAuto TxForward SymExec FrameAuto

def witInvInfos : List CpiAccountInfo :=
  [mkInfo witInfos (witA 3) 136 false true,
   mkInfo (witInfos + 56) (witA 4) 464 false true,
   mkInfo (witInfos + 56 + 56) (witA 2) 0 true false,
   mkInfo (witInfos + 56 + 56 + 56) (witA 5) 165 false true,
   mkInfo (witInfos + 56 + 56 + 56 + 56) (witA 6) 82 false false,
   mkInfo (witInfos + 56 + 56 + 56 + 56 + 56) (witA 7) 165 false true,
   mkInfo (witInfos + 56 + 56 + 56 + 56 + 56 + 56) (witA 8) 0 false false]

def witInv : CpiInvocation where
  progKeyPtr := (witA 9).keyPtr
  metasPtr := witBuf + 40
  metasLen := 7
  dataPtr := witBuf + 544
  dataLen := 9
  infos := witInvInfos
  seedsPtr := 0
  seedsLen := 0
  callerProgramId := pubkeyToBytes witModId
  txDataAllocated := 0
  callerSlotPrivileges := witFlatInit.callerSlotPrivileges

theorem mem_ge_witA2 {s : SvmState} (hM : MemStackOr witFlatInit s witPreWrite)
    (x : Ptr) (hx : (witA 2).toNat ≤ x.toNat) : s.mem x = witModMem x :=
  hM x fun hBad => by
    unfold witPreWrite at hBad
    have hSt : STACK_MEM_HI.toNat < (witA 2).toNat := by decide
    have h0 : (dataPtr (witA 0) + 16).toNat + (8 : UInt64).toNat ≤ (witA 2).toNat := by decide
    have h1 : (dataPtr (witA 1)).toNat + (136 : UInt64).toNat ≤ (witA 2).toNat := by decide
    rcases hBad with hLo | (hA | hB)
    · omega
    · unfold inSpan at hA
      omega
    · unfold inSpan at hB
      omega

theorem mem_ge_readU64 {s : SvmState} (hM : MemStackOr witFlatInit s witPreWrite)
    (p : Ptr) (hLo : (witA 2).toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ 2 ^ 64) :
    memReadU64 s.mem p = memReadU64 witModMem p :=
  readU64_eq_of_memEqRange (s1 := s) (s2 := witFlatInit) hHi fun y hy => by
    unfold inSpan at hy
    have : (8 : UInt64).toNat = 8 := rfl
    exact mem_ge_witA2 hM y (by omega)

theorem mem_ge_readPubkey {s : SvmState} (hM : MemStackOr witFlatInit s witPreWrite)
    (p : Ptr) (hLo : (witA 2).toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64) :
    memReadPubkey s.mem p = memReadPubkey witModMem p := by
  have hB (off : UInt64) (ho : off.toNat ≤ 24) :
      memReadU64 s.mem (p + off) = memReadU64 witModMem (p + off) := by
    have hAdd : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact mem_ge_readU64 hM (p + off) (by omega) (by omega)
  unfold memReadPubkey
  rw [mem_ge_readU64 hM p hLo (by omega), hB 8 (by decide), hB 16 (by decide), hB 24 (by decide)]

theorem memEq32_eq_decide_pk (m : UInt64 → UInt8) (a b : Ptr) :
    memEq32 m a b = decide (memReadPubkey m a = memReadPubkey m b) := by
  apply Bool.eq_iff_iff.mpr
  rw [memEq32_iff_memReadPubkey, decide_eq_true_iff]

theorem witInv_eq_of_pre {sW sPre : SvmState}
    (hMW : MemStackOr witFlatInit sW witPreWrite)
    (hWire : CpiInvokeSpec sW sPre witCpiLayout.call (witA 9) ⟨witBuf + 544, 9⟩
      witCpiEntries witCpiViews)
    (hHdr : IxHdrReady sPre witBuf (witA 9).keyPtr (witBuf + 40) 7 (witBuf + 544) 9)
    (hTx : sPre.txDataAllocated = 0)
    (hPid : sPre.callerProgramId = pubkeyToBytes witModId)
    (hPrv : sPre.callerSlotPrivileges = witFlatInit.callerSlotPrivileges) :
    witCpiLayout.call.inv sPre = witInv := by
  have hLen (j : Nat) (hLo : (witA 2).toNat ≤ (witA j + ABI.accDataLenOffset).toNat)
      (hHi : (witA j + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64) :
      sW.readU64 (witA j + ABI.accDataLenOffset) = memReadU64 witModMem (witA j + ABI.accDataLenOffset) :=
    mem_ge_readU64 hMW _ hLo hHi
  have hBy (j : Nat) (off : UInt64) (hLo : (witA 2).toNat ≤ (witA j + off).toNat) :
      sW.mem (witA j + off) = witModMem (witA j + off) := mem_ge_witA2 hMW _ hLo
  have hInf : (witCpiLayout.call.inv sPre).infos = witInvInfos := by
    rw [hWire.infos]
    dsimp only [witCpiLayout, witCpiViews, metasFirstLayout, CpiBufLayout.call, expectedCpiInfosList]
    rw [show (witBuf + UInt64.ofNat (40 + 16 * witCpiEntries.length) : Ptr) = witInfos by decide]
    unfold expectedCpiInfo
    simp only [hLen 3 (by decide) (by decide), hLen 4 (by decide) (by decide),
      hLen 2 (by decide) (by decide), hLen 5 (by decide) (by decide),
      hLen 6 (by decide) (by decide), hLen 7 (by decide) (by decide),
      hLen 8 (by decide) (by decide),
      hBy 3 ABI.accIsSignerOffset (by decide), hBy 3 ABI.accIsWritableOffset (by decide),
      hBy 4 ABI.accIsSignerOffset (by decide), hBy 4 ABI.accIsWritableOffset (by decide),
      hBy 2 ABI.accIsSignerOffset (by decide), hBy 2 ABI.accIsWritableOffset (by decide),
      hBy 5 ABI.accIsSignerOffset (by decide), hBy 5 ABI.accIsWritableOffset (by decide),
      hBy 6 ABI.accIsSignerOffset (by decide), hBy 6 ABI.accIsWritableOffset (by decide),
      hBy 7 ABI.accIsSignerOffset (by decide), hBy 7 ABI.accIsWritableOffset (by decide),
      hBy 8 ABI.accIsSignerOffset (by decide), hBy 8 ABI.accIsWritableOffset (by decide)]
    decide
  cases hI : witCpiLayout.call.inv sPre with
  | mk pk mp ml dp dl inf sdp sdl pid tx prv =>
    have hpk := (congrArg CpiInvocation.progKeyPtr hI).symm.trans hWire.programPtr
    have hmp := (congrArg CpiInvocation.metasPtr hI).symm.trans hHdr.2.2.1
    have hml := (congrArg CpiInvocation.metasLen hI).symm.trans hHdr.2.2.2.1
    have hdp := (congrArg CpiInvocation.dataPtr hI).symm.trans hWire.dataPtr
    have hdl := (congrArg CpiInvocation.dataLen hI).symm.trans hWire.dataLen
    have hsdp : sdp = 0 := (congrArg CpiInvocation.seedsPtr hI).symm
    have hsdl : sdl = 0 := (congrArg CpiInvocation.seedsLen hI).symm
    have hinf := (congrArg CpiInvocation.infos hI).symm.trans hInf
    have hpid := (congrArg CpiInvocation.callerProgramId hI).symm.trans hPid
    have htx := (congrArg CpiInvocation.txDataAllocated hI).symm.trans hTx
    have hprv := (congrArg CpiInvocation.callerSlotPrivileges hI).symm.trans hPrv
    subst hpk hmp hml hdp hdl hsdp hsdl hinf hpid htx hprv
    rfl

theorem wit_acctInfosValid : cpiAccountInfosValid witInv = true := by decide

theorem witPrv_at (j : Nat) (bS bW : Bool)
    (h : ((List.range witSpecs.length).find? fun i =>
        (witA j + ABI.accLamportsOffset) == accPtr ACC_MEM_LO witSpecs i + ABI.accLamportsOffset).bind
      (fun i => match witSpecs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none) = some (bS, bW))
    (hNe : (witA j + ABI.accLamportsOffset == 0) = false) :
    witFlatInit.callerSlotPrivileges (witA j + ABI.accLamportsOffset) = some (bS, bW) := by
  dsimp only [witFlatInit, pinCpiCallerSlots]
  rw [hNe]
  exact h

theorem wit_keys {sPre : SvmState} (hMPre : MemStackOr witFlatInit sPre witPreWrite) :
    memReadPubkey sPre.mem (witA 2 + 8) = witUserKey ∧
    memReadPubkey sPre.mem (witA 3 + 8) = concreteTypedWorld.dexKey ∧
    memReadPubkey sPre.mem (witA 4 + 8) = witMktKey ∧
    memReadPubkey sPre.mem (witA 5 + 8) = witUserTokKey ∧
    memReadPubkey sPre.mem (witA 6 + 8) = witMintKey ∧
    memReadPubkey sPre.mem (witA 7 + 8) = concreteTypedWorld.vaultKey ∧
    memReadPubkey sPre.mem (witA 8 + 8) = splTokenProgId :=
  ⟨(mem_ge_readPubkey hMPre _ (by decide) (by decide)).trans (by decide),
   (mem_ge_readPubkey hMPre _ (by decide) (by decide)).trans (by decide),
   (mem_ge_readPubkey hMPre _ (by decide) (by decide)).trans (by decide),
   (mem_ge_readPubkey hMPre _ (by decide) (by decide)).trans (by decide),
   (mem_ge_readPubkey hMPre _ (by decide) (by decide)).trans (by decide),
   (mem_ge_readPubkey hMPre _ (by decide) (by decide)).trans (by decide),
   (mem_ge_readPubkey hMPre _ (by decide) (by decide)).trans (by decide)⟩

end Percolator.Verify.TypedAuthenticPoolWitnessCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticPoolWitnessCpi."
