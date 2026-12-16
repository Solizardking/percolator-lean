import Percolator.Verify.AbstractVaultLpTakeoverLiqCommit
import Percolator.Verify.AbstractVaultQueueCpiTransfer
import LeanSVM.Verify.Hygiene

/-!
Linked-CPI header-preservation for Phase 1 (`cpiTakeoverLiquidateSigned`, Core Op 12) under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`: proves
`s1.cpiHandler = s0.cpiHandler`, `StackStep s0 s1 1928`, and preservation of `dataLen`,
`key`, and `owner` on every original slot `i : ι` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverLiqCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto
open Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractVaultLpTakeoverLiqMode1 Percolator.Verify.AbstractVaultLpTakeoverLiqCommit

/-- Phase 1 (`cpiTakeoverLiquidateSigned`, Core Op 12) under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler` preserves
`cpiHandler`, stack budget `1928`, and `dataLen`/`key`/`owner` on every original slot `i : ι`. -/
theorem takeover_liq_cpi_headers {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {percProgId : Pubkey} {perc trail : AccountView} {accs qty vk count : Ptr} {bump : UInt8}
    {s0 s1 : SvmState} {trails : List AccountView}
    (hAuth : s0.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (room : 1929 ≤ s0.stackSp.toNat) (hi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hPercAb : STACK_MEM_HI.toNat ≤ perc.toNat ∧ perc.toNat + 88 < 2 ^ 64)
    (hProg : readPubkey s0 (AccountView.keyPtr perc) = percProgId)
    (slots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), ∃ i, s0.readU64 (accs + k) = L.slotPtr i)
    (trailing : count.toNat ≤ 16) (trailLength : trails.length = count.toNat)
    (trailPath : TakeoverTrailPath s0 trail trails)
    (trailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i)
    (hLens : ∀ i, (s0.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (hKeyNe7 : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k))) ≠
        readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + 56))))
    (hRun : cpiTakeoverLiquidateSigned perc accs qty vk bump trail count s0 = .ok () s1) :
    s1.cpiHandler = s0.cpiHandler ∧ MathSpecs.StackStep s0 s1 1928 ∧
    (∀ i : ι, (s1.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) ∧
    (∀ i : ι, readPubkey s1 (AccountView.keyPtr (L.slotPtr i)) = readPubkey s0 (AccountView.keyPtr (L.slotPtr i))) ∧
    (∀ i : ι, readPubkey s1 (L.ownerPtr i) = readPubkey s0 (L.ownerPtr i)) := by
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64), AccWindow (s0.readU64 (accs + k)) := by
    intro k hk
    obtain ⟨i, eq⟩ := slots k hk
    rw [eq]
    have hF := L.fits i
    exact ⟨L.above i, by omega⟩
  obtain ⟨buf, u, wire, ok, sc, opcode, bufEq⟩ :=
    takeover_liquidate_payload_wire room hi windows trailing trailLength trailPath hRun
  let call : CpiCallArgs := ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩
  have hCfg := takeover_liquidate_config perc trail accs qty vk count bump s0 () s1 hRun
  have hCfgCall := takeover_call_config ok.run
  have hStack : MathSpecs.StackStep s0 s1 1928 := by
    unfold MathSpecs.StackStep
    rw [hCfgCall.2.2, sc.sp]
    exact ⟨by omega, by omega⟩
  have hPercKP : (AccountView.keyPtr perc).toNat = perc.toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hProgU : isProgInv percProgId u.mem (call.inv u) := by
    unfold isProgInv
    rw [wire.programPtr]
    have hEq : readPubkey u (AccountView.keyPtr perc) = percProgId :=
      (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact sc.agreeAccMem hi x (by omega)).trans hProg
    simp only [memReadU64_eq_readU64]
    exact ⟨congrArg Pubkey.w0 hEq, congrArg Pubkey.w1 hEq, congrArg Pubkey.w2 hEq, congrArg Pubkey.w3 hEq⟩
  have hSucc : calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler u.mem (call.inv u) =
      (0, CpiInvokeAuto.proposal call u) := by
    rw [← hAuth, ← sc.handler]
    exact ok.success
  obtain ⟨cs, cs', hM, hv0, hCoreRun, hPropEq⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok percProgId Core.dispatch defaultCpiHandler
      u.mem (CpiInvokeAuto.proposal call u) (call.inv u) hProgU hSucc
  obtain ⟨_, resolved, hRes, hKeysRes, _⟩ :=
    calleeLinkedProgramCpiHandler_callee_ok_resolved percProgId Core.dispatch defaultCpiHandler
      u.mem (CpiInvokeAuto.proposal call u) (call.inv u) hProgU hSucc
  have hFields := marshalCpiCalleeState_fields hM
  have hLen10 : (call.inv u).dataLen = 10 := wire.dataLen
  have hv : ValidSerializedInput cs ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 10 := hLen10 ▸ hv0
  have hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) + 8) = IxOp.liquidate := by
    have h0Lt : (0 : Nat) < (call.inv u).dataLen.toNat := by
      rw [hLen10]
      decide
    have hB := marshalCpiCalleeState_ix_byte hM (off := 0) h0Lt
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0, wire.dataPtr] at hB
    exact hB.trans opcode
  let baseV : List AccountView :=
    [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s0.readU64 (accs + k))
  have hBinding : ∀ a ∈ baseV ++ trails, ∃ i, a = L.slotPtr i := by
    intro a ha
    rcases List.mem_append.mp ha with hB | hT
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
      exact slots k hk
    · exact trailSlots a hT
  have hNd7 : ∀ h7 : 7 < (cpiCalleeAccSpecs u.mem (call.inv u)).length,
      ((cpiCalleeAccSpecs u.mem (call.inv u))[7]'h7).isDup = false := by
    intro h7
    have hSpecOf : cpiCalleeAccSpecs u.mem (call.inv u) = cpiCalleeAccSpecsOf u.mem (call.inv u) resolved := by
      simp [cpiCalleeAccSpecs, hRes]
    have hL7 : 7 < resolved.length := cpiCalleeAccSpecs_length hRes ▸ h7
    obtain ⟨rest, hKeys⟩ : ∃ rest, resolved.map (cpiInfoKey u.mem) =
        baseV.map (fun a => readPubkey s0 (AccountView.keyPtr a)) ++ rest := by
      refine ⟨(expectedCpiMetasList (trails.map (fun a => (a, 0, 0)))).map (cpiMetaKey u.mem), ?_⟩
      rw [hKeysRes, wire.metas]
      show baseV.map (fun a => memReadPubkey u.mem (AccountView.keyPtr a)) ++ _ = _
      refine congrArg (· ++ _) (List.map_congr_left fun a ha => ?_)
      obtain ⟨i, rfl⟩ := hBinding a (List.mem_append_left _ ha)
      have hF := L.fits i
      have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      rw [memReadPubkey_eq_readPubkey]
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
        unfold inSpan at hx
        exact sc.agreeAccMem hi x (Nat.le_trans (L.above i) (by omega))
    have hM7 : 7 < (resolved.map (cpiInfoKey u.mem)).length := by rwa [List.length_map]
    have h7k : cpiInfoKey u.mem (resolved[7]'hL7) =
        readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + 56))) :=
      (List.getElem_map (cpiInfoKey u.mem) (h := hM7)).symm.trans (List.getElem_of_eq hKeys hM7)
    simp only [hSpecOf]
    rw [cpiCalleeAccSpecsOf_getElem u.mem (call.inv u) resolved hL7, findKeyIdx_eq_none_of_forall_ne]
    · rfl
    intro pk hpk
    rw [hKeys] at hpk
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp (show pk ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map
      (fun k => readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k)))) from hpk)
    exact h7k ▸ hKeyNe7 k hk
  have hHdrs := core_liquidate_mode1_vm_headers hv hFields.2.2.1 hFields.2.2.2.2.2 hIx0 hNd7 hCoreRun
  have hInfoBind : ∀ info ∈ resolved,
      ∃ i, L.Binds info i ∧ info.dataLen = s0.readU64 (L.lamportsPtr i + 8) ∧ info.dataLen.toNat = L.origLen i := by
    intro info hIn
    obtain ⟨i, hb, hdl⟩ := AbstractVaultQueueCpiTransfer.expectedCpiInfos_bind hLens wire.infosEnd hBinding info
      (wire.infos ▸ resolveCpiInfos_mem_subset hRes info hIn)
    exact ⟨i, hb, UInt64.toNat_inj.mp (hdl.trans (hLens i).symm), hdl⟩
  have hBytePres (i0 : ι) (x : Ptr)
      (hx : inSpan (AccountView.keyPtr (L.slotPtr i0)) 32 x ∨
            inSpan (L.ownerPtr i0) 32 x ∨ inSpan (L.lamportsPtr i0 + 8) 8 x) : s1.mem x = s0.mem x := by
    obtain ⟨hPropX, hUX⟩ := commit_hdr_byte hM hRes hv (sc.agreeAccMem hi) hInfoBind hHdrs hx
    rw [ok.writeback x, hPropEq, hPropX, ite_self, hUX]
  refine ⟨hCfg.1, hStack, ?_, ?_, ?_⟩
  · intro i
    have hF := L.fits i
    have hL := L.lengthPtr_toNat i
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => hBytePres i x (Or.inr (Or.inr hx))]
    exact hLens i
  · intro i
    have hF := L.fits i
    have hK : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hBytePres i x (Or.inl hx)
  · intro i
    have hF := L.fits i
    have hO := L.ownerPtr_toNat i
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx => hBytePres i x (Or.inr (Or.inl hx))

#print axioms takeover_liq_cpi_headers

end Percolator.Verify.AbstractVaultLpTakeoverLiqCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverLiqCpi."
