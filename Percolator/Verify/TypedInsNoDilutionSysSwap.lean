import Percolator.Verify.TypedInsNoDilutionReplay

/-!
SystemProgram CPI swap lemmas (`systemTransfer_swap_sys`, `systemAllocate_swap_sys`,
`systemAssign_swap_sys`): replay each SystemProgram CPI used by `InsuranceModule.handleInitPool`
from an authentic linked Core handler (`calleeLinkedProgramCpiHandler coreId Core.dispatch
defaultCpiHandler`, `linkedCalleeProgs = [pubkeyToBytes coreId]`) to `(defaultCpiHandler, [])`
whenever `coreId ≠ systemProgId`, preserving `mem`, `stackSp`, and caller metadata.
-/
namespace Percolator.Verify.TypedInsNoDilutionSysSwap

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedSameSlotPoolInsSys
open Percolator.Verify.TypedInsNoDilutionSwap
open Percolator.Verify.TypedInsNoDilutionReplay

private theorem sysInvokeSignedC_linked_eq {ix infos n seeds ns rc : UInt64} {s t : SvmState}
    (h : sysInvokeSignedC ix infos n seeds ns s = .ok rc t) :
    t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold sysInvokeSignedC at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · cases h
                rfl

theorem solana_bind_assoc {α β γ : Type} (m : SolanaM α) (f : α → SolanaM β) (g : β → SolanaM γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  funext s
  change SolanaM.bind (SolanaM.bind m f) g s = SolanaM.bind m (fun a => SolanaM.bind (f a) g) s
  unfold SolanaM.bind
  cases m s with
  | err _ _ => rfl
  | ok _ _ => rfl

theorem scf_preserves_meta {α : Type} {m : SolanaM α} (hm : SwapCpiFree m)
    {s t : SvmState} {a : α} (h : m s = .ok a t) :
    t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  have hSw := hm.swap s.cpiHandler s.linkedCalleeProgs s t a h
  have hEq := (SvmStep.ok.inj (hSw.symm.trans h)).2
  exact ⟨(congrArg SvmState.cpiHandler hEq).symm, (congrArg SvmState.linkedCalleeProgs hEq).symm⟩

theorem scf_sysTail (ix infos n seeds ns : UInt64) {coreId : Pubkey} {s mid t : SvmState}
    {prep : SolanaM Unit} (hPrep : SwapCpiFree prep) (hCoreNeSys : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId])
    (hSys : isSystemProgInv mid.mem (decodeCpiInvocation mid.mem ix infos n seeds ns
      mid.callerProgramId mid.txDataAllocated mid.callerSlotPrivileges))
    (h1 : prep s = .ok () mid)
    (h2 : (sysInvokeSignedC ix infos n seeds ns >>= fun rc => SolanaM.require (rc == 0) rc) mid = .ok () t) :
    (prep >>= fun _ => sysInvokeSignedC ix infos n seeds ns >>= fun rc => SolanaM.require (rc == 0) rc)
      { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } =
      .ok () { t with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  obtain ⟨hMidH, hMidLk⟩ := scf_preserves_meta hPrep h1
  obtain ⟨rc, u, hInv, hReq⟩ := (bind_ok_iff ..).mp h2
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have h1' := hPrep.swap defaultCpiHandler [] s mid () h1
  have hInv' := sysInvokeSignedC_swap_sys hCoreNeSys (hMidH.trans hH) (hMidLk.trans hLk) hSys hInv
  have hMeta := sysInvokeSignedC_preserves_caller_meta _ _ _ _ _ _ _ _ ((beq_iff_eq.mp hRc0) ▸ hInv)
  have hLkEq := sysInvokeSignedC_linked_eq hInv
  refine ⟨(bind_ok_iff ..).mpr ⟨(), { mid with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] },
    h1', (bind_ok_iff ..).mpr ⟨rc, { t with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] },
    hInv', (scf_require _ _).swap defaultCpiHandler [] t t () hReq⟩⟩,
    hMeta.2.2.2.2.2.2.2.2.trans hMidH, hLkEq.trans hMidLk⟩

theorem stackAlloc_exact {n : UInt64} {s s1 : SvmState} {buf : Ptr}
    (hAl : ((n + 7 : UInt64) &&& 0xFFFFFFFFFFFFFFF8) = n)
    (hRoom : MathSpecs.StackRoom s n.toNat) (h1 : stackAlloc n s = .ok buf s1) :
    buf = s.stackSp - n ∧ s1.mem = s.mem ∧ buf.toNat + n.toNat ≤ STACK_MEM_HI.toNat := by
  unfold stackAlloc rawStackAlloc at h1
  rw [hAl] at h1
  have ⟨hb, hs1⟩ := SvmStep.ok.inj h1
  subst hb
  subst hs1
  have hSub := u64_sub_toNat_noWrap (a := s.stackSp) (b := n) hRoom.1
  have := hRoom.1
  have := hRoom.2
  exact ⟨rfl, rfl, by omega⟩

private theorem prepTransfer_sys (buf : Ptr) (system payer pool : AccountView) (amt : UInt64)
    {s s8 : SvmState} (bufHi : buf.toNat + 200 ≤ STACK_MEM_HI.toNat)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (hRun : (do
      storeU32 (buf + 184) 0 2
      storeU64 (buf + 184) 4 amt
      writeMeta (buf + 40) payer 1 1
      writeMeta (buf + 40 + 16) pool 1 0
      writeAccountInfo (buf + 72) payer
      writeAccountInfo (buf + 72 + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 2 (buf + 184) 12) s = .ok () s8) :
    isSystemProgInv s8.mem (decodeCpiInvocation s8.mem buf (buf + 72) 2 0 0
      s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges) := by
  have stackMax : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have sysLo := sysMem.1
  have sysHi : system.toNat + 88 < 2 ^ 64 := sysMem.2
  svm_symexec hRun 2
  obtain ⟨⟨⟩, s4, h4, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s5, h5, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s6, h6, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨⟨⟩, s7, h7, h8⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨_, _, _, _, _, _, _, fr4⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h4
  obtain ⟨_, _, _, _, _, _, _, fr5⟩ := writeMeta_ok_spec _ _ _ _ _ _ (by svm_frame_arith) h5
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fr6⟩ := writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h6
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, fr7⟩ := writeAccountInfo_ok_spec _ _ _ _ (by svm_frame_arith) h7
  obtain ⟨_, _, _, _, pk8, _, _, _, _, fr8⟩ := writeInstruction_ok_spec _ _ _ _ _ _ _ _ (by svm_frame_arith) h8
  have fr4' : memEqOutside s4.mem s₂.mem (inSpanNat (buf + 40) 10) := fr4
  have fr5' : memEqOutside s5.mem s4.mem (inSpanNat (buf + 40 + 16) 10) := fr5
  have fr6' : memEqOutside s6.mem s5.mem (inSpanNat (buf + 72) 51) := fr6
  have fr7' : memEqOutside s7.mem s6.mem (inSpanNat (buf + 72 + 56) 51) := fr7
  have fr8' : memEqOutside s8.mem s7.mem (inSpanNat buf 40) := fr8
  have hFr : MemStackOr s s8 (fun _ => False) := by svm_pres_close
  let inv := decodeCpiInvocation s8.mem buf (buf + 72) 2 0 0
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
  have hProg : inv.progKeyPtr = system.keyPtr := pk8
  exact (isSystemProgInv_iff_readPubkey s8 inv).mpr
    (hProg ▸ (hFr.readPubkey_outside sysMem (by decide) (fun _ _ h => h)).trans sysId)

/-- Swap `(AuthenticCpi, [coreId])` to `(defaultCpiHandler, [])` for `CPI.systemTransfer`. -/
theorem systemTransfer_swap_sys {coreId : Pubkey} {system payer pool : AccountView} {amt : UInt64}
    {s t : SvmState} (hCoreNeSys : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId])
    (room : MathSpecs.StackRoom s 200) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : CPI.systemTransfer system payer pool amt s = .ok () t) :
    CPI.systemTransfer system payer pool amt
      { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } =
      .ok () { t with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold CPI.systemTransfer at run ⊢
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
      storeU32 (buf + 184) 0 2
      storeU64 (buf + 184) 4 amt
      writeMeta (buf + 40) payer 1 1
      writeMeta (buf + 40 + 16) pool 1 0
      writeAccountInfo (buf + 72) payer
      writeAccountInfo (buf + 72 + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 2 (buf + 184) 12) s1 = .ok () s8 :=
    (bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4,
      (bind_ok_iff ..).mpr ⟨(), s5, h5, (bind_ok_iff ..).mpr ⟨(), s6, h6,
      (bind_ok_iff ..).mpr ⟨(), s7, h7, h8⟩⟩⟩⟩⟩⟩
  have hSys := prepTransfer_sys buf system payer pool amt hBufHi sysMem
    (by
      unfold accKey readPubkey SvmState.readU64 SvmState.readU32 at sysId ⊢
      rw [hMem1]
      exact sysId) hPR
  have hScf : SwapCpiFree (do
      storeU32 (buf + 184) 0 2
      storeU64 (buf + 184) 4 amt
      writeMeta (buf + 40) payer 1 1
      writeMeta (buf + 40 + 16) pool 1 0
      writeAccountInfo (buf + 72) payer
      writeAccountInfo (buf + 72 + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 2 (buf + 184) 12) := by
    unfold storeU32 storeU64
    exact scf_bind (scf_rawStoreU32 ..) fun _ => scf_bind (scf_rawStoreU64 ..) fun _ =>
      scf_bind (scf_writeMeta ..) fun _ => scf_bind (scf_writeMeta ..) fun _ =>
      scf_bind (scf_writeAccountInfo ..) fun _ => scf_bind (scf_writeAccountInfo ..) fun _ =>
      scf_writeInstruction ..
  have hM1 := scf_preserves_meta (scf_rawStackAlloc _) h1
  obtain ⟨hRest, hTH, hTLk⟩ := scf_sysTail buf (buf + 72) 2 0 0 hScf hCoreNeSys
    (hM1.1.trans hH) (hM1.2.trans hLk) hSys hPR hTail
  simp only [solana_bind_assoc] at hRest
  exact ⟨(bind_ok_iff ..).mpr ⟨buf, { s1 with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] },
    (scf_rawStackAlloc _).swap defaultCpiHandler [] s s1 buf h1, hRest⟩,
    hTH.trans hM1.1, hTLk.trans hM1.2⟩

private theorem prepAlloc_sys (buf : Ptr) (system pool : AccountView) (space : UInt64)
    (mk cd : Ptr) (delay : UInt64) (bump : UInt8) (tag : UInt64)
    {s s8 : SvmState} (bufHi : buf.toNat + 312 ≤ STACK_MEM_HI.toNat)
    (sysMem : SpanValid system 88) (sysId : accKey s system = systemProgId)
    (hRun : (do
      storeU64 (buf + 304) 0 delay
      storeU32 (buf + 112) 0 8
      storeU64 (buf + 112) 4 space
      writeMeta (buf + 40) pool 1 1
      writeAccountInfo (buf + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) 12
      writeInsPoolPdaSeedsD (buf + 128) mk cd (buf + 304) bump tag) s = .ok () s8) :
    isSystemProgInv s8.mem (decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 128 + 80) 1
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
  let inv := decodeCpiInvocation s8.mem buf (buf + 56) 1 (buf + 128 + 80) 1
    s8.callerProgramId s8.txDataAllocated s8.callerSlotPrivileges
  have hProg : inv.progKeyPtr = system.keyPtr :=
    (show s8.readU64 buf = s7.readU64 buf by svm_frame_close).trans pk7
  exact (isSystemProgInv_iff_readPubkey s8 inv).mpr
    (hProg ▸ (hFr.readPubkey_outside sysMem (by decide) (fun _ _ h => h)).trans sysId)

/-- Swap `(AuthenticCpi, [coreId])` to `(defaultCpiHandler, [])` for `systemAllocateInsPoolSigned`. -/
theorem systemAllocate_swap_sys {coreId : Pubkey} {system pool : AccountView} {space : UInt64}
    {mk cd : Ptr} {delay : UInt64} {bump : UInt8} {tag : UInt64} {s t : SvmState}
    (hCoreNeSys : coreId ≠ systemProgId)
    (hH : s.cpiHandler = calleeLinkedProgramCpiHandler coreId Core.dispatch defaultCpiHandler)
    (hLk : s.linkedCalleeProgs = [pubkeyToBytes coreId])
    (room : MathSpecs.StackRoom s 312) (sysMem : SpanValid system 88)
    (sysId : accKey s system = systemProgId)
    (run : systemAllocateInsPoolSigned system pool space mk cd delay bump tag s = .ok () t) :
    systemAllocateInsPoolSigned system pool space mk cd delay bump tag
      { s with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } =
      .ok () { t with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] } ∧
      t.cpiHandler = s.cpiHandler ∧ t.linkedCalleeProgs = s.linkedCalleeProgs := by
  unfold systemAllocateInsPoolSigned at run ⊢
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
      storeU64 (buf + 304) 0 delay
      storeU32 (buf + 112) 0 8
      storeU64 (buf + 112) 4 space
      writeMeta (buf + 40) pool 1 1
      writeAccountInfo (buf + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) 12
      writeInsPoolPdaSeedsD (buf + 128) mk cd (buf + 304) bump tag) s1 = .ok () s8 :=
    (bind_ok_iff ..).mpr ⟨(), s2, h2, (bind_ok_iff ..).mpr ⟨(), s3, h3, (bind_ok_iff ..).mpr ⟨(), s4, h4,
      (bind_ok_iff ..).mpr ⟨(), s5, h5, (bind_ok_iff ..).mpr ⟨(), s6, h6,
      (bind_ok_iff ..).mpr ⟨(), s7, h7, h8⟩⟩⟩⟩⟩⟩
  have hSys := prepAlloc_sys buf system pool space mk cd delay bump tag hBufHi sysMem
    (by
      unfold accKey readPubkey SvmState.readU64 SvmState.readU32 at sysId ⊢
      rw [hMem1]
      exact sysId) hPR
  have hScf : SwapCpiFree (do
      storeU64 (buf + 304) 0 delay
      storeU32 (buf + 112) 0 8
      storeU64 (buf + 112) 4 space
      writeMeta (buf + 40) pool 1 1
      writeAccountInfo (buf + 56) pool
      writeInstruction buf system.keyPtr (buf + 40) 1 (buf + 112) 12
      writeInsPoolPdaSeedsD (buf + 128) mk cd (buf + 304) bump tag) := by
    unfold storeU32 storeU64
    exact scf_bind (scf_rawStoreU64 ..) fun _ => scf_bind (scf_rawStoreU32 ..) fun _ =>
      scf_bind (scf_rawStoreU64 ..) fun _ => scf_bind (scf_writeMeta ..) fun _ =>
      scf_bind (scf_writeAccountInfo ..) fun _ => scf_bind (scf_writeInstruction ..) fun _ =>
      scf_writeInsPoolPdaSeedsD ..
  have hM1 := scf_preserves_meta (scf_rawStackAlloc _) h1
  obtain ⟨hRest, hTH, hTLk⟩ := scf_sysTail buf (buf + 56) 1 (buf + 128 + 80) 1 hScf hCoreNeSys
    (hM1.1.trans hH) (hM1.2.trans hLk) hSys hPR hTail
  simp only [solana_bind_assoc] at hRest
  exact ⟨(bind_ok_iff ..).mpr ⟨buf, { s1 with cpiHandler := defaultCpiHandler, linkedCalleeProgs := [] },
    (scf_rawStackAlloc _).swap defaultCpiHandler [] s s1 buf h1, hRest⟩,
    hTH.trans hM1.1, hTLk.trans hM1.2⟩

#print axioms systemTransfer_swap_sys
#print axioms systemAllocate_swap_sys
end Percolator.Verify.TypedInsNoDilutionSysSwap
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionSysSwap."
