import Percolator.Verify.AbstractInsQueueNiCoreOpp
import Percolator.Verify.AbstractAuthenticModuleCpiCalls
import LeanSVM.Verify.Hygiene
/-! # Opposite-pool market byte preservation for `cpiDepositInsurance` and the 7-slot Core CPI -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsQueueNiOppDepCpi
open LeanSVM Verify MathSpecs CpiInvokeAuto CpiStaging Percolator InsuranceModule TypedChainComposition
open AbstractInsuranceSpecs AbstractAuthenticCorePoolFrame AbstractAuthenticCorePoolCpi AbstractAuthenticModuleCpiStage
open AbstractAuthenticModuleCpiCalls AbstractCorePoolHistory AbstractInsQueueNiCoreOpp
private theorem isProgInv_of_memReadPubkey {pid : Pubkey} {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (h : memReadPubkey mem inv.progKeyPtr = pid) : isProgInv pid mem inv := by
  unfold memReadPubkey at h
  cases pid
  simp only [Pubkey.mk.injEq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
/-- A 7-slot authentic Core pool CPI staged from 10 non-dup slots keeps market bytes outside its target field. -/
theorem seven_slots_opp_byte {w : TypedWorld} {s0 s u mid : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {hCpi : VerifyCpiHandler}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key) (hDl : ∀ k : Fin 10,
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hMktSz : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hK3 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    {j2 : Fin 10} (hj2 : j2.val ≠ 4) {call : CpiCallArgs} {prog : AccountView} {buf : Ptr}
    (hProgKey : memReadPubkey u.mem prog.keyPtr = w.progId) (hAuth : AuthenticCpi w hCpi)
    (hCpiU : u.cpiHandler = hCpi) (hBuf : buf.toNat + 560 ≤ STACK_MEM_HI.toNat)
    (hWire : CpiInvokeSpec s u call prog ⟨buf + 544, 9⟩
      [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs j2.val, 0, 1),
       (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
       (accPtr ACC_MEM_LO specs 8, 0, 0)]
      [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2.val, accPtr ACC_MEM_LO specs 5,
       accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8])
    (isWithdraw isBuf : Bool)
    (hOpByte : u.mem (buf + 544) = if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    {rc : UInt64}
    (hInv : sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok rc mid)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    mid.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) =
      u.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  have hWf := wf_of_seven_slots hv hLen hNd hKeyNe hDl hK3 hK4 hj2 hBuf hWire
  have hProg : isProgInv w.progId u.mem (call.inv u) := isProgInv_of_memReadPubkey (hWire.programPtr.symm ▸ hProgKey)
  have hMi : AbstractInsuranceSpecs.cpiMetaInfo u.mem (call.inv u) 1 =
      some (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)) := by
    unfold AbstractInsuranceSpecs.cpiMetaInfo
    rw [hWire.metas]
    simp only [expectedCpiMetasList, expectedCpiMeta, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.bind_some]
    unfold resolveCpiInfo resolveKey
    rw [hWire.infos]
    simp only [expectedCpiInfosList, List.find?_cons, cpiInfoKey, expectedCpiInfo, beq_self_eq_true]
    split
    · rename_i hEq
      exfalso
      apply hKeyNe
      rw [← hK3, ← hK4]
      exact (@LawfulBEq.eq_of_beq Pubkey instBEqOfDecidableEq _ _ _) hEq
    · rfl
  have hSzMi : MktOff.size.toNat ≤
      (expectedCpiInfo s (call.infosPtr + 56) (accPtr ACC_MEM_LO specs 4)).dataLen.toNat := by
    unfold expectedCpiInfo
    dsimp only
    rw [hDl ⟨4, by decide⟩]
    exact hMktSz
  have hInvEq : decodeCpiInvocation u.mem call.ixPtr call.infosPtr call.infosLen call.seedsPtr
      call.seedsLen u.callerProgramId u.txDataAllocated u.callerSlotPrivileges = call.inv u := rfl
  refine sysInvokeSignedC_byte_of_prop_eq hInv fun hRc0 => ?_
  rw [hInvEq, hCpiU] at hRc0 ⊢
  exact authentic_pool_opp_byte hAuth hWf isWithdraw isBuf (Prod.ext hRc0 rfl) hProg hWire.dataLen
    (hWire.dataPtr.symm ▸ hOpByte) hMi hSzMi hbFit hbDisj
private theorem bind_run {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {s s1 t : SvmState} {a : α} {r : β}
    (h1 : m s = .ok a s1) (h : (m >>= f) s = .ok r t) : f a s1 = .ok r t := by
  obtain ⟨_, _, h2, h⟩ := (bind_ok_iff ..).mp h
  cases h1.symm.trans h2
  exact h
/-- Shared staging of both module pool CPIs: data, 7 metas/infos, header, scratch-only step `pre`, signed invoke. -/
theorem staged_seven_opp_byte {w : TypedWorld} {s0 s t : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {hCpi : VerifyCpiHandler}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key) (hDl : ∀ k : Fin 10,
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hMktSz : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    (hK9 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) = w.progId)
    (hAuth : AuthenticCpi w hCpi) (hCpiS : s.cpiHandler = hCpi) {sz buf amount : UInt64} {op : UInt8}
    (hBuf : CpiScratchBudget s sz buf) {W j2 : Nat} (hW : 560 + W ≤ sz.toNat) (hj2 : j2 < 10) (hj4 : j2 ≠ 4)
    (isWithdraw isBuf : Bool)
    (hOpEq : op = if isWithdraw then (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
      else (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance))
    {pre : SolanaM Unit} (g c : Ptr)
    (hPre : (buf + 560).toNat + W ≤ STACK_MEM_HI.toNat → ∀ a b : SvmState, pre a = .ok () b →
      b.stackSp = a.stackSp ∧ b.cpiHandler = a.cpiHandler ∧ b.callerProgramId = a.callerProgramId ∧
      b.txDataAllocated = a.txDataAllocated ∧ b.slot = a.slot ∧ b.cpiTrace = a.cpiTrace ∧
      b.callerSlotPrivileges = a.callerSlotPrivileges ∧
      (∀ x : Ptr, ¬ inSpanNat (buf + 560) W x → b.mem x = a.mem x))
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    let L := metasFirstLayout buf [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
      (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs j2, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
      (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
      [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
      accPtr ACC_MEM_LO specs 8] g c
    ((storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount) >>= fun _ =>
      writeMetasList L.metasPtr L.entries >>= fun _ => writeInfosList L.infosPtr L.views >>= fun _ =>
      CPI.writeInstruction buf (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) L.metasPtr
        (UInt64.ofNat L.entries.length) (buf + 544) 9 >>= fun _ => pre >>= fun _ =>
      sysInvokeSignedC buf (buf + 152) 7 g c >>= fun rc => SolanaM.require (rc == 0) rc)
      { s with stackSp := buf } = .ok () t →
    t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) =
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  intro L hG
  have hMems : ∀ a ∈ L.views, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [L, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact inAccMem_of_slot hv hLen hNd ⟨_, by omega⟩
  have hC : (560 : UInt64).toNat = 560 ∧ (544 : UInt64).toNat = 544 ∧ (152 : UInt64).toNat = 152 ∧
      (40 : UInt64).toNat = 40 ∧ STACK_MEM_HI.toNat < 2 ^ 64 ∧ STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hFit : L.Fits buf s.stackSp :=
    hBuf.fits_metasFirst (show 40 + 16 * 7 + 56 * 7 ≤ sz.toNat by omega) (by simp) (by simp)
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, hScX, _, metasR, infosR, hdrR, hBrX, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) (accPtr ACC_MEM_LO specs 9) op amount
      hBuf hFit hMems rfl rfl rfl (by decide) (by simp [L, metasFirstLayout]) (by simp [L, metasFirstLayout])
      (by omega)
  have hG := bind_run hOp hG
  have hG := bind_run hM hG
  have hG := bind_run hI hG
  have hG := bind_run hX hG
  obtain ⟨_, u, hSeeds, hG⟩ := (bind_ok_iff ..).mp hG
  obtain ⟨rc, mid, hInv, hReq⟩ := (bind_ok_iff ..).mp hG
  obtain ⟨_, rfl⟩ := (require_ok_iff ..).mp hReq
  have hBn := hBuf.bNat
  obtain ⟨hR1, hR2⟩ := hBuf.room
  have hAdd (k : UInt64) (hk : k.toNat ≤ 560) : (buf + k).toNat = buf.toNat + k.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h560 := hAdd 560 (by omega)
  obtain ⟨hSp, hHd, hCp, hTx, hSl, hTr, hPr, hFr⟩ := hPre (by omega) _ _ hSeeds
  have hSc : CpiScratchFrame buf s.stackSp s u :=
    ⟨hSp.trans hScX.sp, hHd.trans hScX.handler, hCp.trans hScX.caller, hTx.trans hScX.txAlloc,
     hSl.trans hScX.slot, hTr.trans hScX.trace, hPr.trans hScX.privileges, fun x hx =>
      (hFr x (by unfold inSpanNat
                 omega)).trans (hScX.outside x hx)⟩
  have hDisj (k : UInt64) (n : Nat) (hEnd : k.toNat + n ≤ 560) (x : Ptr) (hx : inSpanNat (buf + k) n x) :
      ¬ inSpanNat (buf + 560) W x := by
    have := hAdd k (by omega)
    unfold inSpanNat at hx ⊢
    omega
  have hWire : CpiInvokeSpec s u L.call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩ L.entries L.views :=
    CpiInvokeSpec.of_slices hSc
      (metasR.preserve (W := inSpanNat (buf + 560) W) hFr (hDisj 40 _ (by simp [L, metasFirstLayout])))
      (infosR.preserve (W := inSpanNat (buf + 560) W) hFr (hDisj 152 _ (by simp [L, metasFirstLayout])))
      (hdrR.preserve (W := inSpanNat (buf + 560) W) hFr fun x hx => by
        unfold inSpanNat at hx ⊢
        change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40 at hx
        omega)
  have hKeyU (k : Nat) (hk : k < 10) : memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) =
      readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) := by
    have hbk := nonDup_slot_bounds hv (k := k) (by omega) (hNd ⟨k, hk⟩)
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKp : (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
    exact memReadPubkey_of_scratch hSc hR2 (by omega) (by omega)
  have hOpU : u.mem (buf + 544) = op := by
    have h0 := hBrX.2
    simp only [u64ToLeBytes, List.length_cons, List.length_nil, Nat.reduceAdd,
      memReadBytes, List.cons_append, List.nil_append, List.cons.injEq] at h0
    exact (hFr _ (hDisj 544 1 (by decide) _ ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)).trans h0.1
  have hMid := seven_slots_opp_byte hv hLen hNd hKeyNe hDl hMktSz ((hKeyU 3 (by decide)).trans hK3)
    ((hKeyU 4 (by decide)).trans hK4) (j2 := ⟨j2, hj2⟩) hj4 ((hKeyU 9 (by decide)).trans hK9) hAuth
    (hSc.handler.trans hCpiS) (by omega) hWire isWithdraw isBuf (hOpU.trans hOpEq) hInv hbFit hbDisj
  have h4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at h4
  rw [h4.2.2.1] at h4
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)).toNat = (accPtr ACC_MEM_LO specs 4).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hB4 := u64_add_ofNat_toNat_noWrap (a := AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)) (k := bOff)
    (by omega)
  exact hMid.trans (hSc.outside _ (Or.inr (by omega)))
/-- `cpiDepositInsurance` under `AuthenticCpi` preserves every market byte outside its target field. -/
theorem cpiDepositInsurance_opp_byte {w : TypedWorld} {s0 s t : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {hCpi : VerifyCpiHandler}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key) (hDl : ∀ k : Fin 10,
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hMktSz : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    (hK9 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) = w.progId)
    (hAuth : AuthenticCpi w hCpi) (hCpiS : s.cpiHandler = hCpi)
    {accs amount : UInt64} (isBuf : Bool)
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧ s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧ s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧ s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiDepositInsurance (accPtr ACC_MEM_LO specs 9) accs amount
      (if isBuf then IxOp.depositBuffer else IxOp.depositInsurance) s = .ok () t)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) =
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  unfold cpiDepositInsurance at hRun
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1,
    hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hRun
  have alloc : stackAlloc 560 s = .ok (s.stackSp - 560) { s with stackSp := s.stackSp - 560 } := rfl
  obtain ⟨_, _, allocRun, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases alloc.symm.trans allocRun
  refine staged_seven_opp_byte hv hLen hNd hKeyNe hDl hMktSz hK3 hK4 hK9 hAuth hCpiS
    (CpiScratchBudget.of_room (reserve := 560) hRoom hNz) (W := 0) (j2 := 2) (by decide) (by decide) (by decide)
    false isBuf rfl (amount := amount) (op := if isBuf then IxOp.depositBuffer else IxOp.depositInsurance)
    (pre := pure ()) 0 0 (fun _ _ _ h => by
      cases h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩) hbFit hbDisj ?_
  simpa only [metasFirstLayout, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hRun
end Percolator.Verify.AbstractInsQueueNiOppDepCpi
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsQueueNiOppDepCpi."
