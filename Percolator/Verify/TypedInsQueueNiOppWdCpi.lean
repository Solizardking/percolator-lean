import Percolator.Verify.TypedInsQueueNiOppDepCpi
import Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
import LeanSVM.Verify.Hygiene

/-!
# Opposite-Pool Market Byte Preservation for `cpiWithdrawInsurance`
-/

namespace Percolator.Verify.TypedInsQueueNiOppWdCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.CpiStaging Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolCpi
open Percolator.Verify.AbstractAuthenticModuleCpiStage Percolator.Verify.AbstractAuthenticModuleCpiCalls
open Percolator.Verify.AbstractAuthenticModuleCpiWithdraw Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedInsQueueNiOppDepCpi

private theorem writeU8_outside (st : SvmState) (p : UInt64) (v : UInt8) (x : Ptr) (hNe : x ≠ p) :
    (st.writeU8 p v).mem x = st.mem x := by
  unfold SvmState.writeU8
  simp only [ite_eq_right_iff]
  intro hEq
  exact absurd (eq_of_beq hEq) hNe

private theorem writeInsPoolPdaSeedsD_frame {s u : SvmState} {sbuf mk cd dl : Ptr} {bump : UInt8}
    {tag : UInt64} (hHi : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat)
    (hRun : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () u) :
    u.stackSp = s.stackSp ∧ u.cpiHandler = s.cpiHandler ∧ u.callerProgramId = s.callerProgramId ∧
    u.txDataAllocated = s.txDataAllocated ∧ u.slot = s.slot ∧ u.cpiTrace = s.cpiTrace ∧
    u.callerSlotPrivileges = s.callerSlotPrivileges ∧
    (∀ x : Ptr, ¬ inSpanNat sbuf 176 x → u.mem x = s.mem x) := by
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hW64 (st : SvmState) (p v : UInt64) (x : Ptr) (hx : ¬ inSpanNat sbuf 176 x)
      (hIn : sbuf.toNat ≤ p.toNat ∧ p.toNat + 8 ≤ sbuf.toNat + 176) :
      (st.writeU64 p v).mem x = st.mem x := by
    unfold inSpanNat at hx
    refine mem_writeU64_outside_span st p x v (by omega) ?_
    have h8 : (8 : UInt64).toNat = 8 := rfl
    unfold inSpan
    omega
  have hA (c d : UInt64) (hcd : c.toNat + d.toNat + 8 ≤ 176) :
      sbuf.toNat ≤ (sbuf + c + d).toNat ∧ (sbuf + c + d).toNat + 8 ≤ sbuf.toNat + 176 := by
    have hc : (sbuf + c).toNat = sbuf.toNat + c.toNat := u64_add_toNat_noWrap (by omega)
    have hcd' : (sbuf + c + d).toNat = (sbuf + c).toNat + d.toNat :=
      u64_add_toNat_noWrap (by omega)
    omega
  have hA0 (c : UInt64) (hc : c.toNat + 8 ≤ 176) :
      sbuf.toNat ≤ (sbuf + c).toNat ∧ (sbuf + c).toNat + 8 ≤ sbuf.toNat + 176 := by
    have := u64_add_toNat_noWrap (a := sbuf) (b := c) (by omega)
    omega
  have hNe8 (x : Ptr) (hx : ¬ inSpanNat sbuf 176 x) : x ≠ sbuf + 8 := by
    have := hA0 8 (by decide)
    unfold inSpanNat at hx
    intro hEq
    subst hEq
    omega
  unfold writeInsPoolPdaSeedsD at hRun
  have hLd : (loadU64 dl 0 >>= fun delayVal =>
      if (delayVal == 0) = true then writeInsPoolPdaSeeds sbuf mk cd bump tag >>= fun _ => pure ()
      else writeInsPoolPdaSeeds5 sbuf mk cd dl bump tag) s =
      (if (s.readU64 (dl + 0) == 0) = true then
        writeInsPoolPdaSeeds sbuf mk cd bump tag >>= fun _ => pure ()
      else writeInsPoolPdaSeeds5 sbuf mk cd dl bump tag) s := rfl
  rw [hLd] at hRun
  split at hRun
  · unfold writeInsPoolPdaSeeds at hRun
    simp only [storeU64, storeU8, rawStoreU64, rawStoreU8, Bind.bind, SolanaM.bind, Pure.pure,
      SolanaM.pure] at hRun
    cases hRun
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    rw [hW64 _ _ _ x hx (hA 80 8 (by decide)), hW64 _ _ _ x hx (hA 80 0 (by decide)),
      hW64 _ _ _ x hx (hA 16 56 (by decide)), hW64 _ _ _ x hx (hA 16 48 (by decide)),
      hW64 _ _ _ x hx (hA 16 40 (by decide)), hW64 _ _ _ x hx (hA 16 32 (by decide)),
      hW64 _ _ _ x hx (hA 16 24 (by decide)), hW64 _ _ _ x hx (hA 16 16 (by decide)),
      hW64 _ _ _ x hx (hA 16 8 (by decide)), hW64 _ _ _ x hx (hA 16 0 (by decide)),
      writeU8_outside _ _ _ x (hNe8 x hx), hW64 _ _ _ x hx (hA0 0 (by decide))]
  · unfold writeInsPoolPdaSeeds5 at hRun
    simp only [storeU64, storeU8, rawStoreU64, rawStoreU8, Bind.bind, SolanaM.bind] at hRun
    cases hRun
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    rw [hW64 _ _ _ x hx (hA 80 8 (by decide)), hW64 _ _ _ x hx (hA 80 0 (by decide)),
      hW64 _ _ _ x hx (hA 96 72 (by decide)), hW64 _ _ _ x hx (hA 96 64 (by decide)),
      hW64 _ _ _ x hx (hA 96 56 (by decide)), hW64 _ _ _ x hx (hA 96 48 (by decide)),
      hW64 _ _ _ x hx (hA 96 40 (by decide)), hW64 _ _ _ x hx (hA 96 32 (by decide)),
      hW64 _ _ _ x hx (hA 96 24 (by decide)), hW64 _ _ _ x hx (hA 96 16 (by decide)),
      hW64 _ _ _ x hx (hA 96 8 (by decide)), hW64 _ _ _ x hx (hA 96 0 (by decide)),
      writeU8_outside _ _ _ x (hNe8 x hx), hW64 _ _ _ x hx (hA0 0 (by decide))]

/-- `cpiWithdrawInsurance` under `AuthenticCpi` preserves every market byte outside its target field. -/
theorem cpiWithdrawInsurance_opp_byte {w : TypedWorld} {s0 s t : SvmState}
    {specs : List SerializedAccSpec} {ixLen : UInt64} {hCpi : VerifyCpiHandler}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key)
    (hDl : ∀ k : Fin 10, s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) =
      (specs[k.val]'(by omega)).dataLen)
    (hMktSz : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    (hK9 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) = w.progId)
    (hAuth : AuthenticCpi w hCpi) (hCpiS : s.cpiHandler = hCpi)
    {accs amount mk cd dl : UInt64} {bump : UInt8} {tag : UInt64} (isBuf : Bool)
    (hRoom : StackRoom s 736) (hNz : (736 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 0 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiWithdrawInsurance (accPtr ACC_MEM_LO specs 9) accs amount mk cd dl bump
      (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance) tag s = .ok () t)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) =
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  let op := if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  let buf := s.stackSp - 736
  let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
    (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs 0, 0, 1),
    (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
    (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
  let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 0,
    accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
    accPtr ACC_MEM_LO specs 8]
  let L := metasFirstLayout buf entries views (buf + 560 + 80) 1
  have hFit : L.Fits buf s.stackSp := hBuf.fits_metasFirst (by simp [entries, views])
    (by simp [entries]) (by simp [views])
  have hMems : ∀ a ∈ L.views, WireAuto.CpiBufAuto.inAccMem a 88 := by
    intro a ha
    simp only [L, views, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inAccMem_of_slot hv hLen hNd ⟨3, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨4, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨0, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨5, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨6, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨7, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨8, by decide⟩
  obtain ⟨s2, sM, sI, sX, hOp, hM, hI, hX, _, hScX, _, metasR, infosR, hdrR, hBrX, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      (accPtr ACC_MEM_LO specs 9) op amount hBuf hFit hMems rfl rfl rfl (by decide)
      (by simp [L, entries, metasFirstLayout]) (by simp [L, views, metasFirstLayout]) (by decide)
  unfold cpiWithdrawInsurance at hRun
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1,
    hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hRun
  have alloc : stackAlloc 736 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, allocRun, hRun⟩ := (bind_ok_iff ..).mp hRun
  rw [alloc] at allocRun
  cases allocRun
  have hG : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) L.metasPtr
        (UInt64.ofNat L.entries.length) (buf + 544) 9
      writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag
      let rc ← sysInvokeSignedC buf (buf + 152) 7 (buf + 560 + 80) 1
      SolanaM.require (rc == 0) rc) { s with stackSp := buf } = .ok () t := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList,
      bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hRun
  obtain ⟨_, _, b1, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hOp] at b1
  cases b1
  obtain ⟨_, _, b2, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hM] at b2
  cases b2
  obtain ⟨_, _, b3, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hI] at b3
  cases b3
  obtain ⟨_, _, b4, hG⟩ := (bind_ok_iff ..).mp hG
  rw [hX] at b4
  cases b4
  obtain ⟨_, u, hSeeds, hG⟩ := (bind_ok_iff ..).mp hG
  obtain ⟨rc, mid, hInv, hReq⟩ := (bind_ok_iff ..).mp hG
  obtain ⟨_, hEqT⟩ := (require_ok_iff ..).mp hReq
  subst hEqT
  have h736 : (736 : UInt64).toNat = 736 := rfl
  have h560 : (560 : UInt64).toNat = 560 := rfl
  have h544 : (544 : UInt64).toNat = 544 := rfl
  have hBufEq : buf.toNat + 736 = s.stackSp.toNat := by
    rw [hBuf.bNat, h736, Nat.sub_add_cancel hRoom.1]
  have hStLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hBufHi736 : buf.toNat + 736 ≤ STACK_MEM_HI.toNat := hBufEq.symm ▸ hRoom.2
  have hSbufEq : (buf + 560).toNat = buf.toNat + 560 := u64_add_toNat_noWrap (by omega)
  have hSbufHi : (buf + 560).toNat + 176 ≤ STACK_MEM_HI.toNat := by omega
  obtain ⟨hSp, hHd, hCp, hTx, hSl, hTr, hPr, hFr⟩ := writeInsPoolPdaSeedsD_frame hSbufHi hSeeds
  have hSc : CpiScratchFrame buf s.stackSp s u :=
    ⟨hSp.trans hScX.sp, hHd.trans hScX.handler, hCp.trans hScX.caller, hTx.trans hScX.txAlloc,
     hSl.trans hScX.slot, hTr.trans hScX.trace, hPr.trans hScX.privileges, fun x hx =>
      (hFr x (by unfold inSpanNat
                 omega)).trans (hScX.outside x hx)⟩
  have hDisj (off w : Nat) (hOff : (buf + UInt64.ofNat off).toNat = buf.toNat + off)
      (hEnd : off + w ≤ 560) (x : Ptr) (hx : inSpanNat (buf + UInt64.ofNat off) w x) :
      ¬ inSpanNat (buf + 560) 176 x := by
    unfold inSpanNat at hx ⊢
    omega
  have h40n : (40 : UInt64).toNat = 40 := rfl
  have h152n : (152 : UInt64).toNat = 152 := rfl
  have h40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by omega)
  have h152 : (buf + 152).toNat = buf.toNat + 152 := u64_add_toNat_noWrap (by omega)
  have hMetas := metasR.preserve (W := inSpanNat (buf + 560) 176) hFr
    (hDisj 40 (16 * L.entries.length) h40 (by simp [L, entries, metasFirstLayout]))
  have hInfos := infosR.preserve (W := inSpanNat (buf + 560) 176) hFr
    (hDisj 152 (56 * L.views.length) h152 (by simp [L, views, metasFirstLayout]))
  have hHdr := hdrR.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx => by
    unfold inSpanNat at hx ⊢
    change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40 at hx
    omega
  have hWire : CpiInvokeSpec s u L.call (accPtr ACC_MEM_LO specs 9) ⟨buf + 544, 9⟩
      L.entries L.views := CpiInvokeSpec.of_slices hSc hMetas hInfos hHdr
  have hKeyU (k : Nat) (hk : k < 10) :
      memReadPubkey u.mem (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) =
        readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)) := by
    have hbk := nonDup_slot_bounds hv (k := k) (by omega) (hNd ⟨k, hk⟩)
    dsimp only at hbk
    have hK8 : ABI.accKeyOffset.toNat = 8 := rfl
    have hKp : (AccountView.keyPtr (accPtr ACC_MEM_LO specs k)).toNat =
        (accPtr ACC_MEM_LO specs k).toNat + 8 := by
      rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), hK8]
    exact memReadPubkey_of_scratch hSc hRoom.2 (by omega) (by omega)
  have hOpX : sX.mem (buf + 544) = op := by
    have h0 := hBrX.2
    simp only [u64ToLeBytes, List.length_cons, List.length_nil, Nat.reduceAdd,
      memReadBytes, List.cons_append, List.nil_append, List.cons.injEq] at h0
    exact h0.1
  have h544Eq : (buf + 544).toNat = buf.toNat + 544 := u64_add_toNat_noWrap (by omega)
  have hOpU : u.mem (buf + 544) = op :=
    (hFr (buf + 544) (by unfold inSpanNat
                         omega)).trans hOpX
  have hMid := seven_slots_opp_byte hv hLen hNd hKeyNe hDl hMktSz
    ((hKeyU 3 (by decide)).trans hK3) ((hKeyU 4 (by decide)).trans hK4) (j2 := ⟨0, by decide⟩)
    (by decide) ((hKeyU 9 (by decide)).trans hK9) hAuth (hSc.handler.trans hCpiS)
    (by omega) hWire true isBuf hOpU hInv hbFit hbDisj
  have h4 := nonDup_slot_bounds hv (k := 4) (by omega) (hNd ⟨4, by decide⟩)
  dsimp only at h4
  rw [h4.2.2.1] at h4
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)).toNat =
      (accPtr ACC_MEM_LO specs 4).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hB4 : (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff).toNat =
      (accPtr ACC_MEM_LO specs 4).toNat + 88 + bOff := by
    rw [u64_add_ofNat_toNat_noWrap (by omega), hD4]
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  exact hMid.trans (hSc.outside _ (Or.inr (by have := hRoom.2
                                              omega)))

#print axioms cpiWithdrawInsurance_opp_byte

end Percolator.Verify.TypedInsQueueNiOppWdCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiOppWdCpi."
