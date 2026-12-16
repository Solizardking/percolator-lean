import Percolator.Verify.AbstractAuthenticModuleCpiStage

/-! Staging & `CpiCallsWithin WellFormedCorePoolCpi` specs for `InsuranceModule.cpiDepositInsurance`. -/
namespace Percolator.Verify.AbstractAuthenticModuleCpiCalls
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
  Percolator Percolator.InsuranceModule Percolator.Verify.AbstractAuthenticCorePoolFrame WireAuto.CpiBufAuto
  Percolator.Verify.AbstractAuthenticCorePoolCpi Percolator.Verify.AbstractAuthenticModuleCpiStage
  Percolator.Verify.AbstractCorePoolHistory Percolator.Verify.AbstractGovernanceSpecs

def cpiDepositStage (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64) (op : UInt8) : SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let (metas, infos, data) := (buf + 40, buf + 152, buf + 544)
  storeU8 data 0 op
  storeU64 data 1 amount
  CPI.writeMeta metas dex 1 0
  CPI.writeMeta (metas + 16) mkt 1 0
  CPI.writeMeta (metas + 32) owner 0 1
  CPI.writeMeta (metas + 48) srcTok 1 0
  CPI.writeMeta (metas + 64) mint 0 0
  CPI.writeMeta (metas + 80) vaultPda 1 0
  CPI.writeMeta (metas + 96) tokProg 0 0
  CPI.writeAccountInfo infos dex
  CPI.writeAccountInfo (infos + 56) mkt
  CPI.writeAccountInfo (infos + 112) owner
  CPI.writeAccountInfo (infos + 168) srcTok
  CPI.writeAccountInfo (infos + 224) mint
  CPI.writeAccountInfo (infos + 280) vaultPda
  CPI.writeAccountInfo (infos + 336) tokProg
  CPI.writeInstruction buf (AccountView.keyPtr percProg) metas 7 data 9
  pure (buf, infos)

theorem cpiDepositInsurance_eq_stage (percProg : AccountView) (accs7Ptr : Ptr)
    (amount : UInt64) (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (cpiDepositStage percProg accs7Ptr amount op >>= fun p =>
        sysInvokeSignedC p.1 p.2 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  solve
  | assumption
  | rfl
  | trivial
  | simp_all [cpiDepositStage]
  | simp_all
  | omega
  | grind
  | simp_all [cpiDepositStage]
    all_goals first | omega | grind

theorem stageCorePoolBody {s0 s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false) (frameSize : UInt64) (j2 : Nat) (hj2 : j2 < 10)
    (sPtr sLen : Ptr) (prog : AccountView) (op : UInt8) (amount : UInt64) (hFrame : 560 ≤ frameSize.toNat)
    (hRoom : StackRoom s frameSize.toNat) (hNz : frameSize < s.stackSp) :
    let buf := s.stackSp - frameSize
    let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)), (accPtr ACC_MEM_LO specs 4, 1, 0),
      (accPtr ACC_MEM_LO specs j2, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
      (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
    let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs j2,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
    let L := metasFirstLayout buf entries views sPtr sLen
    ∃ u0, (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr 7 (buf + 544) 9) { s with stackSp := buf } = .ok () u0 ∧
      CpiInvokeSpec s u0 L.call prog ⟨buf + 544, 9⟩ L.entries L.views ∧ CpiScratchFrame buf s.stackSp s u0 ∧
      CfgKept s u0 ∧ MetasReady u0 L.metasPtr L.entries ∧ InfosReady s u0 L.infosPtr L.views ∧
      IxHdrReady u0 buf prog.keyPtr L.metasPtr 7 (buf + 544) 9 ∧
      BytesReady u0 (buf + 544) ([op] ++ u64ToLeBytes amount) ∧ buf.toNat + frameSize.toNat = s.stackSp.toNat := by
  intro buf entries views L
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  have hFit : L.Fits buf s.stackSp := hBuf.fits_metasFirst
    (by
      simp only [entries, views, List.length_cons, List.length_nil]
      omega) (by simp [entries]) (by simp [views])
  have hMems : ∀ a ∈ L.views, inAccMem a 88 := fun a ha => by
    simp only [L, views, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact inAccMem_of_slot hv hLen hNd ⟨j2, hj2⟩ | exact inAccMem_of_slot hv hLen hNd ⟨_, by decide⟩
  have hC : (40 : UInt64).toNat = 40 ∧ (152 : UInt64).toNat = 152 ∧ (544 : UInt64).toNat = 544 := by decide
  have hLen7 : L.entries.length = 7 ∧ L.views.length = 7 := ⟨rfl, rfl⟩
  obtain ⟨s2, sM, sI, u0, hOp, hM, hI, hX, hWire, hSc, hCfg, hMetas, hInfos, hHdr, hBr, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544) prog op amount hBuf hFit hMems
      rfl rfl rfl (by decide) (by omega) (by omega) (by omega)
  exact ⟨u0, (bind_ok_iff ..).mpr ⟨(), s2, hOp,
      (bind_ok_iff ..).mpr ⟨(), sM, hM, (bind_ok_iff ..).mpr ⟨(), sI, hI, hX⟩⟩⟩,
    hWire, hSc, hCfg, hMetas, hInfos, hHdr, hBr, by rw [hBuf.bNat, Nat.sub_add_cancel hRoom.1]⟩
theorem cpiDepositStage_run {s0 s u : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    {prog : AccountView} {accs amount buf0 infos0 : UInt64} {op : UInt8}
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧ s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧ s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧ s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hStg : cpiDepositStage prog accs amount op s = .ok (buf0, infos0) u) :
    let buf := s.stackSp - 560
    let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)), (accPtr ACC_MEM_LO specs 4, 1, 0),
      (accPtr ACC_MEM_LO specs 2, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
      (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
    let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 2,
      accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
    let L := metasFirstLayout buf entries views 0 0
    buf0 = buf ∧ infos0 = buf + 152 ∧ buf.toNat + 560 ≤ STACK_MEM_HI.toNat ∧
    CpiInvokeSpec s u L.call prog ⟨buf + 544, 9⟩ L.entries L.views ∧ CpiScratchFrame buf s.stackSp s u ∧
    CfgKept s u ∧ BytesReady u (buf + 544) ([op] ++ u64ToLeBytes amount) := by
  intro buf entries views L
  obtain ⟨u0, hBody, hWire, hSc, hCfg, _, _, _, hBr, hBufEq⟩ :=
    stageCorePoolBody hv hLen hNd 560 2 (by decide) 0 0 prog op amount (by decide) hRoom hNz
  unfold cpiDepositStage at hStg
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd, hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1,
    hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hStg
  obtain ⟨_, _, hAl, hStg⟩ := (bind_ok_iff ..).mp hStg
  cases hAl
  have hG : ((do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr 7 (buf + 544) 9) >>= fun _ =>
      pure (buf, buf + 152)) { s with stackSp := buf } = .ok (buf0, infos0) u := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList, bind_assoc, pure_bind,
      u64_add_assoc, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat,
      UInt64.reduceAdd, show ((567 : UInt64) &&& 18446744073709551608) = 560 from by decide] using hStg
  obtain ⟨_, _, b1, hPure⟩ := (bind_ok_iff ..).mp hG
  rw [hBody] at b1
  cases b1
  have hInj := SvmStep.ok.inj hPure
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hInj.1
  cases hInj.2
  rw [show (560 : UInt64).toNat = 560 from rfl] at hBufEq
  exact ⟨rfl, rfl, hBufEq.symm ▸ hRoom.2, hWire, hSc, hCfg, hBr⟩
end Percolator.Verify.AbstractAuthenticModuleCpiCalls
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractAuthenticModuleCpiCalls."
