import Percolator.Verify.AbstractAuthenticModuleCpiCalls

/-! `CpiCallsWithin WellFormedCorePoolCpi` derivation & stage spec for `cpiWithdrawInsurance`. -/
namespace Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
  Percolator Percolator.InsuranceModule Percolator.Verify.AbstractAuthenticCorePoolFrame
  Percolator.Verify.AbstractAuthenticCorePoolCpi Percolator.Verify.AbstractAuthenticModuleCpiStage
  Percolator.Verify.AbstractAuthenticModuleCpiCalls Percolator.Verify.AbstractCorePoolHistory
  Percolator.Verify.AbstractGovernanceSpecs WireAuto.CpiBufAuto

def cpiWithdrawStage (percProg : AccountView) (accs7Ptr : Ptr) (amount mk cd dl : UInt64) (bump op : UInt8)
    (tag : UInt64) : SolanaM (Ptr × Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let pool ← loadU64 accs7Ptr 16
  let destTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 736
  let (metas, infos, data, sbuf) := (buf + 40, buf + 152, buf + 544, buf + 560)
  storeU8 data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) pool 0 1
  CPI.writeMeta (metas + 48) destTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vaultPda 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) pool
  CPI.writeAccountInfo (infos + 168) destTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vaultPda
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  writeInsPoolPdaSeedsD sbuf mk cd dl bump tag
  pure (buf, infos, sbuf + 80)

theorem cpiWithdrawInsurance_eq_stage (percProg : AccountView) (accs7Ptr amount mk cd dl : UInt64)
    (bump op : UInt8) (tag : UInt64) :
    cpiWithdrawInsurance percProg accs7Ptr amount mk cd dl bump op tag =
      (cpiWithdrawStage percProg accs7Ptr amount mk cd dl bump op tag >>= fun p =>
        sysInvokeSignedC p.1 p.2.1 7 p.2.2 1 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  simp only [cpiWithdrawInsurance, cpiWithdrawStage, bind_assoc, pure_bind]

private theorem writeInsPoolPdaSeedsD_frame {s u : SvmState} {sbuf mk cd dl : Ptr} {bump : UInt8} {tag : UInt64}
    (hHi : sbuf.toNat + 176 ≤ STACK_MEM_HI.toNat) (hRun : writeInsPoolPdaSeedsD sbuf mk cd dl bump tag s = .ok () u) :
    u.stackSp = s.stackSp ∧ u.cpiHandler = s.cpiHandler ∧ u.callerProgramId = s.callerProgramId ∧
    u.txDataAllocated = s.txDataAllocated ∧ u.slot = s.slot ∧ u.cpiTrace = s.cpiTrace ∧
    u.callerSlotPrivileges = s.callerSlotPrivileges ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
    (∀ x : Ptr, ¬ inSpanNat sbuf 176 x → u.mem x = s.mem x) := by
  have hC : STACK_MEM_HI.toNat < 2 ^ 64 ∧ (8 : UInt64).toNat = 8 := by decide
  have hW64 (st : SvmState) (c d v : UInt64) (hcd : c.toNat + d.toNat + 8 ≤ 176) (x : Ptr)
      (hx : ¬ inSpanNat sbuf 176 x) : (st.writeU64 (sbuf + c + d) v).mem x = st.mem x :=
    have _ := u64_add_toNat_noWrap (a := sbuf) (b := c) (by omega)
    have _ := u64_add_toNat_noWrap (a := sbuf + c) (b := d) (by omega)
    mem_writeU64_outside_span st _ x v (by omega) fun hIn => hx (by
      unfold inSpanNat
      unfold inSpan at hIn
      omega)
  have hW8 (st : SvmState) (x : Ptr) (hx : ¬ inSpanNat sbuf 176 x) :
      (st.writeU8 (sbuf + 8) bump).mem x = st.mem x := by
    have _ := u64_add_toNat_noWrap (a := sbuf) (b := 8) (by omega)
    unfold inSpanNat at hx
    unfold SvmState.writeU8
    simp only [ite_eq_right_iff]
    intro hEq
    rw [eq_of_beq hEq] at hx
    omega
  unfold writeInsPoolPdaSeedsD at hRun
  change (loadU64 dl 0 >>= fun delayVal => if (delayVal == 0) = true then
    writeInsPoolPdaSeeds sbuf mk cd bump tag >>= fun _ => pure () else
    writeInsPoolPdaSeeds5 sbuf mk cd dl bump tag) s = .ok () u at hRun
  simp only [loadU64, rawLoadU64, Bind.bind, SolanaM.bind] at hRun
  split at hRun
  all_goals first | unfold writeInsPoolPdaSeeds at hRun | unfold writeInsPoolPdaSeeds5 at hRun
  all_goals
    simp only [storeU64, storeU8, rawStoreU64, rawStoreU8, Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure] at hRun
    cases hRun
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    repeat rw [hW64 _ _ _ _ (by decide) x hx]
    rw [hW8 _ x hx]
    simpa only [u64_add_0] using hW64 _ 0 0 _ (by decide) x hx
theorem cpiWithdrawStage_run {s0 s u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    {prog : AccountView} {accs amount mk cd dl buf0 infos0 sgn0 : UInt64} {bump op : UInt8} {tag : UInt64}
    (hRoom : StackRoom s 736) (hNz : (736 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧ s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 0 ∧ s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧ s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hStg : cpiWithdrawStage prog accs amount mk cd dl bump op tag s = .ok (buf0, infos0, sgn0) u) :
    let buf := s.stackSp - 736
    let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)), (accPtr ACC_MEM_LO specs 4, 1, 0),
      (accPtr ACC_MEM_LO specs 0, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
      (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
    let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 0,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
    let L := metasFirstLayout buf entries views (buf + 560 + 80) 1
    buf0 = buf ∧ infos0 = buf + 152 ∧ sgn0 = buf + 560 + 80 ∧ buf.toNat + 560 ≤ STACK_MEM_HI.toNat ∧
    CpiInvokeSpec s u L.call prog ⟨buf + 544, 9⟩ L.entries L.views ∧
    CpiScratchFrame buf s.stackSp s u ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
    BytesReady u (buf + 544) ([op] ++ u64ToLeBytes amount) := by
  intro buf entries views L
  obtain ⟨sX, hBody, _, hScX, hCfgX, metasR, infosR, hdrR, hBrX, hBufEq⟩ :=
    stageCorePoolBody hv hLen hNd 736 0 (by decide) (buf + 560 + 80) 1 prog op amount (by decide) hRoom hNz
  unfold cpiWithdrawStage at hStg
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1,
    hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hStg
  obtain ⟨_, _, hAl, hStg⟩ := (bind_ok_iff ..).mp hStg
  cases hAl
  have hStg : ((do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr 7 (buf + 544) 9) >>= fun _ =>
      writeInsPoolPdaSeedsD (buf + 560) mk cd dl bump tag >>= fun _ =>
      pure (buf, buf + 152, buf + 560 + 80)) { s with stackSp := buf } = .ok (buf0, infos0, sgn0) u := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList, bind_assoc, pure_bind,
      u64_add_assoc, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat,
      UInt64.reduceAdd, show ((743 : UInt64) &&& 18446744073709551608) = 736 from by decide] using hStg
  obtain ⟨_, _, b1, hG⟩ := (bind_ok_iff ..).mp hStg
  rw [hBody] at b1
  cases b1
  obtain ⟨_, uS, hSeeds, hPure⟩ := (bind_ok_iff ..).mp hG
  have hInj := SvmStep.ok.inj hPure
  obtain ⟨rfl, hInj2⟩ := Prod.mk.inj hInj.1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hInj2
  cases hInj.2
  rw [show (736 : UInt64).toNat = 736 from rfl] at hBufEq
  change buf.toNat + 736 = s.stackSp.toNat at hBufEq
  have hC : STACK_MEM_HI.toNat < 2 ^ 64 ∧ (560 : UInt64).toNat = 560 ∧ (40 : UInt64).toNat = 40 ∧
      (152 : UInt64).toNat = 152 ∧ (544 : UInt64).toNat = 544 := by decide
  have hBufHi736 : buf.toNat + 736 ≤ STACK_MEM_HI.toNat := hBufEq.symm ▸ hRoom.2
  have _ := u64_add_toNat_noWrap (a := buf) (b := 560) (by omega)
  obtain ⟨hSp, hHd, hCp, hTx, hSl, hTr, hPr, hLk, hFr⟩ := writeInsPoolPdaSeedsD_frame (by omega) hSeeds
  have hSc : CpiScratchFrame buf s.stackSp s u :=
    ⟨hSp.trans hScX.sp, hHd.trans hScX.handler, hCp.trans hScX.caller, hTx.trans hScX.txAlloc,
     hSl.trans hScX.slot, hTr.trans hScX.trace, hPr.trans hScX.privileges, fun x hx => (hFr x (by
       unfold inSpanNat
       omega)).trans (hScX.outside x hx)⟩
  have hDisj (off : UInt64) (w : Nat) (hFit : off.toNat + w ≤ 560) (x : Ptr) (hx : inSpanNat (buf + off) w x) :
      ¬ inSpanNat (buf + 560) 176 x :=
    have _ := u64_add_toNat_noWrap (a := buf) (b := off) (by omega)
    fun h => by
      unfold inSpanNat at hx h
      omega
  exact ⟨rfl, rfl, rfl, by omega, CpiInvokeSpec.of_slices hSc
      (metasR.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx => hDisj 40 112 (by omega) x hx)
      (infosR.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx => hDisj 152 392 (by omega) x hx)
      (hdrR.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx => by
        unfold inSpanNat at hx ⊢
        change buf.toNat ≤ x.toNat ∧ x.toNat < buf.toNat + 40 at hx
        omega),
    hSc, hLk.trans hCfgX.2.2,
    hBrX.preserve (W := inSpanNat (buf + 560) 176) hFr fun x hx => hDisj 544 9 (by omega) x hx⟩
theorem cpiCallsWithin_cpiWithdrawInsurance {s0 s t : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    (hKeyNe : (specs[3]'(by omega)).key ≠ (specs[4]'(by omega)).key) (hDl : ∀ k : Fin 10,
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen)
    (hK3 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 3)) = (specs[3]'(by omega)).key)
    (hK4 : readPubkey s (AccountView.keyPtr (accPtr ACC_MEM_LO specs 4)) = (specs[4]'(by omega)).key)
    {prog : AccountView} {accs amount mk cd dl : UInt64} {bump op : UInt8} {tag : UInt64}
    (hRoom : StackRoom s 736) (hNz : (736 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧ s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 0 ∧ s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧ s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiWithdrawInsurance prog accs amount mk cd dl bump op tag s = .ok () t) :
    CpiCallsWithin WellFormedCorePoolCpi (cpiWithdrawInsurance prog accs amount mk cd dl bump op tag) s t := by
  rw [cpiWithdrawInsurance_eq_stage] at hRun ⊢
  obtain ⟨⟨buf0, infos0, sgn0⟩, u, hStg, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, mid, hInv, hReq⟩ := (bind_ok_iff ..).mp hRest
  have hFreeStg : CpiHandlerFree (cpiWithdrawStage prog accs amount mk cd dl bump op tag) := by
    unfold cpiWithdrawStage
    cpi_free
  refine cpiRunWithin_free_bind hFreeStg hStg (cpiHandler_eq_of_free hFreeStg hStg) ?_
  obtain ⟨rfl, rfl, rfl, hBufHi, hWire, hSc, _, _⟩ := cpiWithdrawStage_run hv hLen hNd hRoom hNz hTbl hStg
  have hWf := wf_of_seven_slots hv hLen hNd hKeyNe hDl
    (slot_keyPtr_memReadPubkey_of_scratch hv hLen hNd hSc hRoom.2 (k := ⟨3, by decide⟩) hK3)
    (slot_keyPtr_memReadPubkey_of_scratch hv hLen hNd hSc hRoom.2 (k := ⟨4, by decide⟩) hK4)
    (j2 := ⟨0, by decide⟩) (by decide) hBufHi hWire
  dsimp only [metasFirstLayout, CpiBufLayout.call, CpiCallArgs.inv, List.length_cons, List.length_nil,
    Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat] at hWf
  exact .bind (.invoke hWf hInv (sysInvokeSignedC_cpiHandler hInv))
    (.free (by cpi_free) hReq (cpiHandler_eq_of_free (by cpi_free) hReq))

end Percolator.Verify.AbstractAuthenticModuleCpiWithdraw
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleCpiWithdraw."
