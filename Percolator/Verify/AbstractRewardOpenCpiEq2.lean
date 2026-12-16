import Percolator.Verify.AbstractRewardOpenCpiEq
import Percolator.Verify.TypedRewardCompiledTrace

/-!
Bidirectional handler-stripping equivalences for `tokenTransferCheckedSigned` and
`RewardModule.tokenBurnSigned`, plus `validInput_linked`, `entryLinked`, and `PureM` instances.
-/
namespace Percolator.Verify.AbstractRewardOpenCpiEq2

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.LinkedCpiAuto LeanSVM.Verify.CpiStaging LeanSVM.Verify.SymExec
open Percolator Percolator.RewardModule
open Percolator.Verify.AbstractRewardAccountDb Percolator.Verify.AbstractRewardAccountReadback
open Percolator.Verify.AbstractRewardAccountTrace Percolator.Verify.TypedRewardCompiledTrace
open Percolator.Verify.AbstractRewardTraceInv Percolator.Verify.AbstractRewardDbWorld
open Percolator.Verify.AbstractRewardDbSlots Percolator.Verify.AbstractRewardDbLocal
open Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardOpenDefs Percolator.Verify.AbstractRewardOpenStrip
open Percolator.Verify.AbstractRewardOpenCpiEq

theorem tokenTransferCheckedSigned_link_eq {coreProgId : Pubkey}
    {tokProg source mint dest pdaAuthority : AccountView} {amount : UInt64} {decimals : UInt8}
    {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 448 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals
        tagU32 keySeedPtr bump (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals
          tagU32 keySeedPtr bump s) := by
  let act : SolanaM Unit := do
    let sbuf ← stackAlloc 104
    storeU64 sbuf 0 source
    storeU64 sbuf 8 mint
    storeU64 sbuf 16 dest
    storeU64 sbuf 24 pdaAuthority
    let seedBuf := sbuf + 32
    let seedsArr := sbuf + 40
    let signersArr := sbuf + 88
    storeU32 seedBuf 0 tagU32
    storeU8 seedBuf 4 bump
    storeU64 seedsArr 0 seedBuf
    storeU64 seedsArr 8 4
    storeU64 seedsArr 16 keySeedPtr
    storeU64 seedsArr 24 32
    storeU64 seedsArr 32 (seedBuf + 4)
    storeU64 seedsArr 40 1
    storeU64 signersArr 0 seedsArr
    storeU64 signersArr 8 3
    mirrorExecTransferChecked tokProg sbuf amount decimals signersArr
  change act (addLink coreProgId s) = mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] (act s)
  dsimp only [act]
  refine bind_link_eq (swapCpiFree_mapLink (SwapCpiFree.stackAlloc _) _ _ s) fun a _ hAl => ?_
  have h104 : (104 : UInt64).toNat = 104 := rfl
  obtain ⟨_, haHi, f0⟩ := spFrame_of_alloc (n := 104) (by decide) (by omega) hAl
  have h64 := stack_hi_lt64
  have h32 := add_nat_of (b := a) (c := 32) 32 (by omega)
  have h40 := add_nat_of (b := a) (c := 40) 40 (by omega)
  have h88 := add_nat_of (b := a) (c := 88) 88 (by omega)
  iterate 13 peel_sp f0
  refine step_sp (SwapCpiFree.storeU64 _ _ _) f0 (fun _ _ h => sp_storeU64 (by
    simp only [UInt64.reduceToNat]
    omega) h) fun _ sA _ f14 => ?_
  have hKey : accKey sA tokProg ≠ coreProgId := by
    rw [key_eq_abv tokProg hTokLo hTokNW f14.2.2.2]
    exact hNe
  have hSpA : sA.stackSp = a := f14.1
  exact mirrorExecTransferChecked_link_eq (f14.2.1.trans hDef) (f14.2.2.1.trans hNil)
    (by rw [hSpA]
        omega) (by rw [hSpA]
                   omega) hTokLo hTokNW hKey

theorem tokenBurnSigned_link_eq {coreProgId : Pubkey}
    {tokProg account mint authority : AccountView} {amount : UInt64} {cfgKeyPtr : Ptr}
    {bump : UInt8} {s : SvmState}
    (hDef : s.cpiHandler = defaultCpiHandler) (hNil : s.linkedCalleeProgs = [])
    (hSpLo : 344 ≤ s.stackSp.toNat) (hSpHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTokLo : ACC_MEM_LO.toNat ≤ tokProg.toNat) (hTokNW : tokProg.toNat + 88 < 2 ^ 64)
    (hNe : accKey s tokProg ≠ coreProgId) :
    RewardModule.tokenBurnSigned tokProg account mint authority amount cfgKeyPtr bump
        (addLink coreProgId s) =
      mapLink (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId]
        (RewardModule.tokenBurnSigned tokProg account mint authority amount cfgKeyPtr bump s) := by
  unfold RewardModule.tokenBurnSigned
  refine bind_link_eq (swapCpiFree_mapLink (SwapCpiFree.stackAlloc _) _ _ s) fun b _ hAl => ?_
  have h344 : (344 : UInt64).toNat = 344 := rfl
  obtain ⟨_, hbHi, f0⟩ := spFrame_of_alloc (n := 344) (by decide) (by omega) hAl
  have h64 := stack_hi_lt64
  have hD256 := add_nat_of (b := b) (c := 256) 256 (by omega)
  have hM40 := add_nat_of (b := b) (c := 40) 40 (by omega)
  have hM56 := add_nat_of (b := b + 40) (c := 16) 16 (by omega)
  have hM72 := add_nat_of (b := b + 40) (c := 32) 32 (by omega)
  have hI88 := add_nat_of (b := b) (c := 88) 88 (by omega)
  have hI144 := add_nat_of (b := b + 88) (c := 56) 56 (by omega)
  have hI200 := add_nat_of (b := b + 88) (c := 112) 112 (by omega)
  have hS272 := add_nat_of (b := b) (c := 272) 272 (by omega)
  iterate 2 peel_sp f0
  iterate 3
    refine step_sp (swapCpiFree_writeMeta _ _ _ _) f0 ?_ fun _ _ _ f0 => ?_
    exact fun _ _ hk => sp_writeMeta (by omega) hk
  iterate 3
    refine step_sp (swapCpiFree_writeAccountInfo _ _) f0 ?_ fun _ _ _ f0 => ?_
    exact fun _ _ hk => sp_writeInfo (by omega) hk
  refine bind_link_eq (swapCpiFree_mapLink (swapCpiFree_writeInstruction _ _ _ _ _ _) _ _ _)
    fun _ sIx hIx => ?_
  obtain ⟨hRdIx, fIx⟩ := sp_writeIx (by omega) hIx
  have f9 := spFrame_trans f0 fIx
  refine bind_link_eq (swapCpiFree_mapLink (swapCpiFree_writePdaSigner3 _ _ _ _) _ _ sIx)
    fun _ sPre hPda => ?_
  obtain ⟨_, spP, hdP, _, _, _, _, hOutPda, hCfgP⟩ :=
    CpiStaging.writePdaSigner3_ok_spec (b + 272) TAG_REW_AUTH cfgKeyPtr bump sIx sPre _ (by omega) hPda
  have hS := stack_hi_le_acc_lo
  have hEq8 : sPre.readU64 b = sIx.readU64 b :=
    readU64_eq_of_memEqRange (by omega) fun x hx => hOutPda x fun hin => by
      unfold inSpan at hx
      have : (8 : UInt64).toNat = 8 := rfl
      have := hin.1
      omega
  have hAccPre : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sPre.mem x = s.mem x := fun x hx =>
    (hOutPda x fun hin => by
      have := hin.2
      omega).trans (f9.2.2.2 x hx)
  have hKeyNe : readPubkey sPre (sPre.readU64 b) ≠ coreProgId := by
    rw [hEq8, hRdIx]
    change accKey sPre tokProg ≠ coreProgId
    rw [key_eq_abv tokProg hTokLo hTokNW hAccPre]
    exact hNe
  exact bind_link_eq
    (sysInvokeSignedC_link_eq (hdP.trans (f9.2.1.trans hDef)) (hCfgP.2.2.trans (f9.2.2.1.trans hNil)) hKeyNe)
    fun rc t _ => swapCpiFree_mapLink (SwapCpiFree.require (rc == 0) rc) _ _ t

/-- `ValidSerializedInput` lifts directly to `serializeLinked` (identical memory to `serializeTx`). -/
theorem validInput_linked {L : RewardDbLayout} {coreProgId : Pubkey} {c : AccountDb}
    {t : RewardDbTxn} (hb : t.Bound L c) :
    ValidSerializedInput (serializeLinked t L coreProgId c) ACC_MEM_LO
      (txAccSpecs c t.metas t.signers) (UInt64.ofNat t.ix.size) :=
  serializeTxWithLinkedCpi_valid_input_of_bounds c t.metas t.signers t.ix L.progId
    (rewardLinkedCpi coreProgId) [pubkeyToBytes coreProgId] hb.bounds

/-- `DispatchAt` recovery on `serializeLinked`. -/
theorem entryLinked {L : RewardDbLayout} {coreProgId : Pubkey} {c : AccountDb}
    {t : RewardDbTxn} {u : SvmState} {op : UInt8}
    (hb : t.Bound L c) (ho : byteArrayRead t.ix 0 = op)
    (ok : RewardModule.dispatch ACC_MEM_LO (serializeLinked t L coreProgId c) = .ok () u) :
    Nonempty (DispatchAt ACC_MEM_LO (serializeLinked t L coreProgId c) (V t c 0) op) := by
  have hv := validInput_linked (coreProgId := coreProgId) hb
  have hp := hv.parseIxOnly_valid
  have len : 1 ≤ UInt64.ofNat t.ix.size := by
    unfold RewardModule.dispatch at ok
    svm_symexec ok 2
    cases hp.symm.trans hparse
    exact hreq
  refine ⟨⟨_, _, _, hp, decide_eq_true len, ?_⟩⟩
  have fit : 0 < t.ix.size := by
    cases sz : t.ix.size with
    | zero =>
      rw [sz] at len
      exact False.elim ((by decide : ¬ 1 ≤ UInt64.ofNat 0) len)
    | succ => omega
  have rd := ChainLiveness.serializeTx_ix_readU8 c t.metas t.signers t.ix L.progId hb.bounds 0 fit
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, ho] at rd
  have hMem := serializeLinked_mem t L coreProgId c
  change (serializeLinked t L coreProgId c).mem _ = op
  rw [congrFun hMem _]
  exact rd

theorem pureM_parseIxOnly (p : Ptr) : PureM (parseIxOnly p) := by
  unfold parseIxOnly
  exact PureM.bind (PureM.rawLoadU64 _) fun _ =>
    PureM.bind (PureM.skipAccounts _ _) fun _ =>
    PureM.bind (PureM.rawLoadU64 _) fun _ => PureM.pure _

theorem pureM_checkRewardCfg (cfg : AccountView) (pid : Ptr) : PureM (checkRewardCfg cfg pid) := by
  unfold checkRewardCfg
  exact PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ => PureM.require _ _

theorem pureM_checkEpochAcc (ep cfg : AccountView) (pid : Ptr) :
    PureM (checkEpochAcc ep cfg pid) := by
  unfold checkEpochAcc
  exact PureM.bind (PureM.pubkeyEq _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.dataLen _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.loadU32 _ _) fun _ =>
    PureM.bind (PureM.require _ _) fun _ =>
    PureM.bind (PureM.pubkeyEq _ _) fun _ => PureM.require _ _

end Percolator.Verify.AbstractRewardOpenCpiEq2

#print axioms Percolator.Verify.AbstractRewardOpenCpiEq2.tokenTransferCheckedSigned_link_eq
#print axioms Percolator.Verify.AbstractRewardOpenCpiEq2.tokenBurnSigned_link_eq
#print axioms Percolator.Verify.AbstractRewardOpenCpiEq2.entryLinked
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenCpiEq2."
