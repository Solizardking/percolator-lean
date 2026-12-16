import Percolator.Verify.AbstractInsQueueNiOppDepCpi
import Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
import LeanSVM.Verify.Hygiene
/-! # Opposite-pool market byte preservation for `cpiWithdrawInsurance` -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractInsQueueNiOppWdCpi
open LeanSVM Verify MathSpecs CpiInvokeAuto CpiStaging Percolator InsuranceModule TypedChainComposition
open AbstractInsuranceSpecs AbstractAuthenticCorePoolFrame AbstractAuthenticCorePoolCpi AbstractAuthenticModuleCpiStage
open AbstractAuthenticModuleCpiCalls AbstractAuthenticModuleCpiWithdraw AbstractCorePoolHistory
open AbstractInsQueueNiOppDepCpi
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
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key) (hDl : ∀ k : Fin 10,
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hMktSz : MktOff.size.toNat ≤ (specs[4]'(by omega)).dataLen.toNat)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    (hK9 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 9)) = w.progId)
    (hAuth : AuthenticCpi w hCpi) (hCpiS : s.cpiHandler = hCpi)
    {accs amount mk cd dl : UInt64} {bump : UInt8} {tag : UInt64} (isBuf : Bool)
    (hRoom : StackRoom s 736) (hNz : (736 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧ s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 0 ∧ s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧ s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiWithdrawInsurance (accPtr ACC_MEM_LO specs 9) accs amount mk cd dl bump
      (if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance) tag s = .ok () t)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hbDisj : let mOff := if isBuf then MktOff.buffer else MktOff.insurance
      bOff < mOff.toNat ∨ mOff.toNat + 8 ≤ bOff) :
    t.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) =
      s.mem (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4) + UInt64.ofNat bOff) := by
  unfold cpiWithdrawInsurance at hRun
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1,
    hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hRun
  have alloc : stackAlloc 736 s = .ok (s.stackSp - 736) { s with stackSp := s.stackSp - 736 } := rfl
  obtain ⟨_, _, allocRun, hRun⟩ := (bind_ok_iff ..).mp hRun
  cases alloc.symm.trans allocRun
  refine staged_seven_opp_byte hv hLen hNd hKeyNe hDl hMktSz hK3 hK4 hK9 hAuth hCpiS
    (CpiScratchBudget.of_room (reserve := 736) hRoom hNz) (W := 176) (j2 := 0) (by decide) (by decide) (by decide)
    true isBuf rfl (amount := amount) (op := if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance)
    (pre := writeInsPoolPdaSeedsD (s.stackSp - 736 + 560) mk cd dl bump tag) (s.stackSp - 736 + 560 + 80) 1
    (fun hHi _ _ h => writeInsPoolPdaSeedsD_frame hHi h) hbFit hbDisj ?_
  simpa only [metasFirstLayout, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hRun
end Percolator.Verify.AbstractInsQueueNiOppWdCpi
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsQueueNiOppWdCpi."
