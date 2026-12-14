import Percolator.Verify.TypedInsNoDilutionSysSwap

/-!
SystemProgram Assign CPI swap (`systemAssign_swap_sys`): replays `systemAssignInsPoolSigned`
from an authentic linked Core handler (`calleeLinkedProgramCpiHandler coreId Core.dispatch
defaultCpiHandler`, `linkedCalleeProgs = [pubkeyToBytes coreId]`) to `(defaultCpiHandler, [])`
whenever `coreId ≠ systemProgId`, preserving `mem`, `stackSp`, and caller metadata.
-/
namespace Percolator.Verify.TypedInsNoDilutionAssignSwap

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedSameSlotPoolInsSys
open Percolator.Verify.TypedInsNoDilutionSwap
open Percolator.Verify.TypedInsNoDilutionReplay
open Percolator.Verify.TypedInsNoDilutionSysSwap

private theorem prepAssign_sys (buf : Ptr) (system pool : AccountView) (newOwn mk cd : Ptr)
    (delay : UInt64) (bump : UInt8) (tag : UInt64)
    {s s8 : SvmState} (bufHi : buf.toNat + 336 ≤ STACK_MEM_HI.toNat)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (hRun : (do
      storeU64 (buf + 328) 0 delay
      storeU32 (buf + 112) 0 1
      pubkeyCopy (buf + 112 + 4) newOwn
      writeMeta (buf + 40) pool 1 1
      writeAccountInfo (buf + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) 36
      writeInsPoolPdaSeedsD (buf + 152) mk cd (buf + 328) bump tag) s = .ok () s8) :
    isSystemProgInv s8.mem (decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 152 + 80) 1
      s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges) := by
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sysLo := sysMem.1
  have sysHi : system.toNat + 88 < 2 ^ 64 := sysMem.2
  svm_symexec hRun 3
  obtain ⟨⟨⟩, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s7, h7, h8⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, _, _, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fr6⟩ := writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨_, _, _, _, pk7, _, _, _, _, fr7⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h7
  obtain ⟨fr8, _, _⟩ := seed_frame (by svm_frame_arith) h8
  have fr5' : memEqOutside s5.mem s₃.mem (inSpanNat (buf + 40) 10) := fr5
  have fr6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 56) 51) := fr6
  have fr7' : memEqOutside s7.mem s6.mem (inSpanNat buf 40) := fr7
  have hFr : MemStackOr s s8 (fun _ => False) := by svm_pres_close
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 152 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
  have hProg : inv.progKeyPtr = system.keyPtr :=
    (show s8.readU64 buf = s7.readU64 buf by svm_frame_close).trans pk7
  exact (isSystemProgInv_iff_readPubkey s8 inv).mpr
    (hProg ▸ (hFr.readPubkey_outside sysMem (by decide) (fun _ _ h => h)).trans sysId)

/-- Swap `(AuthenticCpi, [coreId])` to `(defaultCpiHandler, [])` for `systemAssignInsPoolSigned`. -/
theorem systemAssign_swap_sys {coreId : Pubkey} {system pool : AccountView}
    {newOwn mk cd : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (hCoreNeSys : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId])
    (room : MathSpecs.StackRoom s 336) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : systemAssignInsPoolSigned system pool newOwn mk cd delay bump tag s = .ok () t) :
    systemAssignInsPoolSigned system pool newOwn mk cd delay bump tag
      { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } =
      .ok () { t with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold systemAssignInsPoolSigned at run ⊢
  obtain ⟨buf, s1, h1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, hMem1, hBufHi⟩ := stackAlloc_exact (by decide) room h1
  obtain ⟨⟨⟩, s2, h2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s3, h3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s4, h4, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s5, h5, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s6, h6, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s7, h7, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s8, h8, hTail⟩ := (bind_ok_iff ..).mp run
  have hPR : (do
      storeU64 (buf + 328) 0 delay
      storeU32 (buf + 112) 0 1
      pubkeyCopy (buf + 112 + 4) newOwn
      writeMeta (buf + 40) pool 1 1
      writeAccountInfo (buf + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) 36
      writeInsPoolPdaSeedsD (buf + 152) mk cd (buf + 328) bump tag) s1 = .ok () s8 :=
    (bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4,
      (bind_ok_iff ..).mpr ⟨(), s5, h5, (bind_ok_iff ..).mpr ⟨(), s6, h6,
      (bind_ok_iff ..).mpr ⟨(), s7, h7, h8⟩⟩⟩⟩⟩⟩
  have hSys := prepAssign_sys buf system pool newOwn mk cd delay bump tag hBufHi sysMem
    (by
      unfold accKey readPubkey SvmState.readU64 SvmState.readU32 at sysId ⊢
      rw [hMem1]
      exact sysId) hPR
  have hScf : SwapCpiFree (do
      storeU64 (buf + 328) 0 delay
      storeU32 (buf + 112) 0 1
      pubkeyCopy (buf + 112 + 4) newOwn
      writeMeta (buf + 40) pool 1 1
      writeAccountInfo (buf + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) 36
      writeInsPoolPdaSeedsD (buf + 152) mk cd (buf + 328) bump tag) := by
    unfold storeU32 storeU64
    exact scf_bind (scf_rawStoreU64 ..) fun _ => scf_bind (scf_rawStoreU32 ..) fun _ =>
      scf_bind (scf_pubkeyCopy ..) fun _ => scf_bind (scf_writeMeta ..) fun _ =>
      scf_bind (scf_writeAccountInfo ..) fun _ => scf_bind (scf_writeInstruction ..) fun _ =>
      scf_writeInsPoolPdaSeedsD ..
  have hM1 := scf_preserves_meta (scf_rawStackAlloc _) h1
  obtain ⟨hRest, hTH, hTLk⟩ := scf_sysTail buf (buf + 56) 1 (buf + 152 + 80) 1 hScf hCoreNeSys
    (hM1.1.trans hH) (hM1.2.trans hLk) hSys hPR hTail
  simp only [solana_bind_assoc] at hRest
  exact ⟨(bind_ok_iff ..).mpr ⟨buf, { s1 with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] },
    (scf_rawStackAlloc _).swap defaultCpiHandler [] s s1 buf h1, hRest⟩,
    hTH.trans hM1.1, hTLk.trans hM1.2⟩

#print axioms systemAssign_swap_sys
end Percolator.Verify.TypedInsNoDilutionAssignSwap
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionAssignSwap."
