import Percolator.Verify.TypedVaultLpTakeoverLiqCommit
import LeanSVM.Verify.Hygiene

/-!
Linked-CPI header-preservation for Phase 1 (`cpiTakeoverLiquidateSigned`, Core Op 12) under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`: proves
`s1.cpiHandler = s0.cpiHandler`, `StackStep s0 s1 1928`, and preservation of `dataLen`,
`key`, and `owner` on every original slot `i : ι` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverLiqCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedVaultLpTakeoverLiqMode1 Percolator.Verify.TypedVaultLpTakeoverLiqCommit

private theorem expectedCpiInfos_bind {ι : Type} {L : OriginalSlotLayout ι}
    {s : SvmState} {p : Ptr} {views : List AccountView}
    (lengths : ∀ i, (s.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i)
    (room : p.toNat + 56 * views.length ≤ STACK_MEM_HI.toNat)
    (slots : ∀ a ∈ views, ∃ i, a = L.slotPtr i) :
    ∀ info ∈ expectedCpiInfosList s p views,
      ∃ i, L.Binds info i ∧ info.dataLen = s.readU64 (L.lamportsPtr i + 8) ∧ info.dataLen.toNat = L.origLen i := by
  induction views generalizing p with
  | nil => simp [expectedCpiInfosList]
  | cons a rest ih =>
    intro info member
    have limit : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    simp only [List.length_cons, Nat.mul_succ] at room
    rcases List.mem_cons.mp member with head | tail
    · subst info
      obtain ⟨i, rfl⟩ := slots a List.mem_cons_self
      have hDl : s.readU64 (L.slotPtr i + ABI.accDataLenOffset) = s.readU64 (L.lamportsPtr i + 8) := by
        simp only [OriginalSlotLayout.lamportsPtr, u64_add_assoc,
          show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
      refine ⟨i, ⟨rfl, rfl, rfl, rfl, ?_⟩, hDl, ?_⟩
      · change (p + 16).toNat + 8 ≤ STACK_MEM_HI.toNat
        rw [u64_add_toNat_noWrap (by change p.toNat + 16 < 2 ^ 64
                                     omega)]
        change p.toNat + 16 + 8 ≤ STACK_MEM_HI.toNat
        omega
      · change (s.readU64 (L.slotPtr i + ABI.accDataLenOffset)).toNat = L.origLen i
        rw [hDl]
        exact lengths i
    · have addr : (p + 56).toNat = p.toNat + 56 := u64_add_ofNat_toNat_noWrap (k := 56) (by omega)
      exact ih (by omega) (fun b hb => slots b (List.mem_cons_of_mem a hb)) info tail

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
  let baseE : List MetaEntry :=
    [(s0.readU64 (accs + 0), 1, 0), (s0.readU64 (accs + 8), 1, 0),
     (s0.readU64 (accs + 16), 1, 0), (s0.readU64 (accs + 24), 1, 0),
     (s0.readU64 (accs + 32), 0, 0), (s0.readU64 (accs + 40), 1, 0),
     (s0.readU64 (accs + 48), 0, 0), (s0.readU64 (accs + 56), 1, 0),
     (s0.readU64 (accs + 64), 0, 1)]
  let baseV : List AccountView :=
    [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s0.readU64 (accs + k))
  have hWireM : decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat =
      expectedCpiMetasList (baseE ++ trails.map (fun a => (a, 0, 0))) := wire.metas
  have hWireI : (call.inv u).infos = expectedCpiInfosList s0 (buf + 440) (baseV ++ trails) := wire.infos
  have hNd7 : ∀ h7 : 7 < (cpiCalleeAccSpecs u.mem (call.inv u)).length,
      ((cpiCalleeAccSpecs u.mem (call.inv u))[7]'h7).isDup = false := by
    intro h7
    have hSpecOf : cpiCalleeAccSpecs u.mem (call.inv u) = cpiCalleeAccSpecsOf u.mem (call.inv u) resolved := by
      simp [cpiCalleeAccSpecs, hRes]
    have hLenR : resolved.length = (cpiCalleeAccSpecs u.mem (call.inv u)).length :=
      (cpiCalleeAccSpecs_length hRes).symm
    have hKeysMeta : resolved.map (cpiInfoKey u.mem) =
        (expectedCpiMetasList (baseE ++ trails.map (fun a => (a, 0, 0)))).map (cpiMetaKey u.mem) := by
      rw [hKeysRes, hWireM]
    have hLen9 : 9 ≤ resolved.length := by
      have hL := congrArg List.length hKeysMeta
      simp only [List.length_map, baseE, List.cons_append, List.nil_append, expectedCpiMetasList,
        List.length_cons] at hL
      omega
    have hKeyAt (j : Nat) (hj : j < 9) :
        cpiInfoKey u.mem (resolved[j]'(by omega)) =
          readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + UInt64.ofNat (8 * j)))) := by
      have h1 := congrArg (fun l => l[j]?) hKeysMeta
      have hjR : j < resolved.length := by omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hjR] at h1
      have hM9 : j < (expectedCpiMetasList (baseE ++ trails.map (fun a => (a, 0, 0)))).length := by
        simp only [baseE, List.cons_append, List.nil_append, expectedCpiMetasList, List.length_cons]
        omega
      rw [List.getElem?_map, List.getElem?_eq_getElem hM9] at h1
      have hEq := Option.some.inj h1
      have hSlot (k : UInt64) (hk : k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64)) :
          cpiMetaKey u.mem (expectedCpiMeta (s0.readU64 (accs + k)) 1 0) =
            readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k))) ∧
          cpiMetaKey u.mem (expectedCpiMeta (s0.readU64 (accs + k)) 0 0) =
            readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k))) ∧
          cpiMetaKey u.mem (expectedCpiMeta (s0.readU64 (accs + k)) 0 1) =
            readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k))) := by
        obtain ⟨i, hiEq⟩ := slots k hk
        have hF := L.fits i
        have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
          u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
        have hK : memReadPubkey u.mem (AccountView.keyPtr (s0.readU64 (accs + k))) =
            readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k))) := by
          rw [hiEq, memReadPubkey_eq_readPubkey]
          exact readPubkey_eq_of_memEqRange (by omega) fun x hx => by
            unfold inSpan at hx
            exact sc.agreeAccMem hi x (Nat.le_trans (L.above i) (by omega))
        exact ⟨hK, hK, hK⟩
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        simp only [baseE, List.cons_append, List.nil_append, expectedCpiMetasList,
          List.getElem_cons_zero, List.getElem_cons_succ] at hEq
      · exact hEq.trans (hSlot 0 (by simp)).1
      · exact hEq.trans (hSlot 8 (by simp)).1
      · exact hEq.trans (hSlot 16 (by simp)).1
      · exact hEq.trans (hSlot 24 (by simp)).1
      · exact hEq.trans (hSlot 32 (by simp)).2.1
      · exact hEq.trans (hSlot 40 (by simp)).1
      · exact hEq.trans (hSlot 48 (by simp)).2.1
      · exact hEq.trans (hSlot 56 (by simp)).1
      · exact hEq.trans (hSlot 64 (by simp)).2.2
    simp only [hSpecOf]
    rw [cpiCalleeAccSpecsOf_getElem u.mem (call.inv u) resolved (by omega)]
    rw [findKeyIdx_eq_none_of_forall_ne]
    · rfl
    · intro k hk
      obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp hk
      simp only [List.length_take, List.length_map] at hjLt
      have hj7 : j < 7 := by omega
      simp only [List.getElem_take, List.getElem_map]
      rw [hKeyAt j (by omega), hKeyAt 7 (by decide)]
      have hCases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hKeyNe7 0 (by simp)
      · exact hKeyNe7 8 (by simp)
      · exact hKeyNe7 16 (by simp)
      · exact hKeyNe7 24 (by simp)
      · exact hKeyNe7 32 (by simp)
      · exact hKeyNe7 40 (by simp)
      · exact hKeyNe7 48 (by simp)
  have hHdrs := core_liquidate_mode1_vm_headers hv hFields.2.2.1 hFields.2.2.2.2.2 hIx0 hNd7 hCoreRun
  have hBinding : ∀ a ∈ baseV ++ trails, ∃ i, a = L.slotPtr i := by
    intro a ha
    rcases List.mem_append.mp ha with hB | hT
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hB
      exact slots k hk
    · exact trailSlots a hT
  have hInfoBind : ∀ info ∈ resolved,
      ∃ i, L.Binds info i ∧ info.dataLen = s0.readU64 (L.lamportsPtr i + 8) ∧ info.dataLen.toNat = L.origLen i := by
    intro info hIn
    have hInI : info ∈ (call.inv u).infos := resolveCpiInfos_mem_subset hRes info hIn
    rw [hWireI] at hInI
    exact expectedCpiInfos_bind hLens wire.infosEnd hBinding info hInI
  have hBytePres (i0 : ι) (x : Ptr)
      (hx : inSpan (AccountView.keyPtr (L.slotPtr i0)) 32 x ∨
            inSpan (L.ownerPtr i0) 32 x ∨ inSpan (L.lamportsPtr i0 + 8) 8 x) : s1.mem x = s0.mem x := by
    have hF0 := L.fits i0
    have hA0 := L.above i0
    have hK0 : (AccountView.keyPtr (L.slotPtr i0)).toNat = (L.slotPtr i0).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    have hO0 := L.ownerPtr_toNat i0
    have hL0 := L.lengthPtr_toNat i0
    have hXAb : STACK_MEM_HI.toNat ≤ x.toNat := by
      rcases hx with h | h | h
      all_goals unfold inSpan at h
      · change _ ≤ _ ∧ _ < _ + (32 : Nat) at h
        omega
      · change _ ≤ _ ∧ _ < _ + (32 : Nat) at h
        omega
      · change _ ≤ _ ∧ _ < _ + (8 : Nat) at h
        omega
    have hPropX : CpiInvokeAuto.proposal call u x = u.mem x :=
      hPropEq ▸ commit_hdr_byte hM hRes hv (sc.agreeAccMem hi) hInfoBind hHdrs hx
    rw [ok.writeback x, hPropX, ite_self, sc.agreeAccMem hi x hXAb]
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

end Percolator.Verify.TypedVaultLpTakeoverLiqCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverLiqCpi."
