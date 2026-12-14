import Percolator.Verify.TypedAuthenticModuleCpiWithdraw

/-!
Extracts the exact `CpiInvokeSpec`, opcode/amount bytes, `CfgKept` (`linkedCalleeProgs`),
`cpiHandler`, `txDataAllocated`, and `sysInvokeSignedC ... = .ok 0 t` directly from compiled
`InsuranceModule.cpiDepositInsurance`.
-/
namespace Percolator.Verify.TypedAuthenticLinkedStageCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedAuthenticCorePoolFrame
open Percolator.Verify.TypedAuthenticModuleCpiCalls
open WireAuto.CpiBufAuto (inAccMem)

theorem bytesReady_op_amt {u : SvmState} {p amt : Ptr} {op : UInt8}
    (hBr : BytesReady u p ([op] ++ u64ToLeBytes amt)) :
    u.mem p = op ∧ memReadU64 u.mem (p + 1) = amt := by
  have hL : ([op] ++ u64ToLeBytes amt).length = 9 := rfl
  have hEq := hBr.2
  rw [hL] at hEq
  have hCons : u.mem p :: memReadBytes u.mem (p + 1) 8 = op :: u64ToLeBytes amt := hEq
  have hBrAmt : BytesReady u (p + 1) (u64ToLeBytes amt) := by
    refine ⟨?_, (List.cons.inj hCons).2⟩
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hNW := hBr.1
    rw [hL] at hNW
    have hp1 : (p + 1).toNat = p.toNat + 1 := u64_add_toNat_noWrap (by omega)
    have hL8 : (u64ToLeBytes amt).length = 8 := rfl
    rw [hL8]
    omega
  exact ⟨(List.cons.inj hCons).1, by
    rw [memReadU64_eq_readU64]
    exact hBrAmt.to_readU64⟩

private def cpiDepStage (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64) (op : UInt8) :
    SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  let metas := buf + 40
  let infos := buf + 152
  let data := buf + 544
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

theorem cpiDepositInsurance_extract_spec {s0 s t : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput s0 ACC_MEM_LO specs ixLen) (hLen : 10 ≤ specs.length)
    (hNd : ∀ k : Fin 10, (specs[k.val]'(by omega)).isDup = false)
    {prog : AccountView} {accs amount : UInt64} {op : UInt8}
    (hRoom : StackRoom s 560) (hNz : (560 : UInt64) < s.stackSp)
    (hTbl : s.readU64 (accs + 0) = accPtr ACC_MEM_LO specs 3 ∧
      s.readU64 (accs + 8) = accPtr ACC_MEM_LO specs 4 ∧
      s.readU64 (accs + 16) = accPtr ACC_MEM_LO specs 2 ∧
      s.readU64 (accs + 24) = accPtr ACC_MEM_LO specs 5 ∧
      s.readU64 (accs + 32) = accPtr ACC_MEM_LO specs 6 ∧
      s.readU64 (accs + 40) = accPtr ACC_MEM_LO specs 7 ∧
      s.readU64 (accs + 48) = accPtr ACC_MEM_LO specs 8)
    (hRun : cpiDepositInsurance prog accs amount op s = .ok () t) :
    ∃ (u : SvmState) (buf : Ptr) (call : CpiCallArgs),
      buf.toNat + 560 ≤ STACK_MEM_HI.toNat ∧
      CpiInvokeSpec s u call prog ⟨buf + 544, 9⟩
        [(accPtr ACC_MEM_LO specs 3, 1, 0), (accPtr ACC_MEM_LO specs 4, 1, 0),
         (accPtr ACC_MEM_LO specs 2, 0, 1), (accPtr ACC_MEM_LO specs 5, 1, 0),
         (accPtr ACC_MEM_LO specs 6, 0, 0), (accPtr ACC_MEM_LO specs 7, 1, 0),
         (accPtr ACC_MEM_LO specs 8, 0, 0)]
        [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 2,
         accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
         accPtr ACC_MEM_LO specs 8] ∧
      u.cpiHandler = s.cpiHandler ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      u.txDataAllocated = s.txDataAllocated ∧
      u.mem (call.inv u).dataPtr = op ∧ memReadU64 u.mem ((call.inv u).dataPtr + 1) = amount ∧
      sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 t := by
  have hEqStg : cpiDepositInsurance prog accs amount op =
      (cpiDepStage prog accs amount op >>= fun p =>
        sysInvokeSignedC p.1 p.2 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
    simp only [cpiDepositInsurance, cpiDepStage, bind_assoc, pure_bind]
  rw [hEqStg] at hRun
  obtain ⟨⟨buf0, infos0⟩, u, hStg, hRest⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rc, mid, hSys, hReq⟩ := (bind_ok_iff ..).mp hRest
  obtain ⟨hRc0, rfl⟩ := (require_ok_iff ..).mp hReq
  have hRcEq : rc = 0 := beq_iff_eq.mp hRc0
  subst hRcEq
  have hBuf := CpiScratchBudget.of_room hRoom hNz
  let buf := s.stackSp - 560
  let entries := [(accPtr ACC_MEM_LO specs 3, (1 : UInt8), (0 : UInt8)),
    (accPtr ACC_MEM_LO specs 4, 1, 0), (accPtr ACC_MEM_LO specs 2, 0, 1),
    (accPtr ACC_MEM_LO specs 5, 1, 0), (accPtr ACC_MEM_LO specs 6, 0, 0),
    (accPtr ACC_MEM_LO specs 7, 1, 0), (accPtr ACC_MEM_LO specs 8, 0, 0)]
  let views := [accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 2,
    accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7, accPtr ACC_MEM_LO specs 8]
  let L := metasFirstLayout buf entries views 0 0
  have hFitLen : 40 + 16 * entries.length + 56 * views.length ≤ (560 : UInt64).toNat := by
    simp only [entries, views, List.length_cons, List.length_nil]
    decide
  have h7le : entries.length ≤ 255 := by
    simp only [entries, List.length_cons, List.length_nil]
    decide
  have h7le' : views.length ≤ 255 := by
    simp only [views, List.length_cons, List.length_nil]
    decide
  have hFit : L.Fits buf s.stackSp := hBuf.fits_metasFirst hFitLen h7le h7le'
  have hMems : ∀ a ∈ L.views, inAccMem a 88 := by
    intro a ha
    simp only [L, views, metasFirstLayout, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inAccMem_of_slot hv hLen hNd ⟨3, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨4, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨2, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨5, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨6, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨7, by decide⟩
    · exact inAccMem_of_slot hv hLen hNd ⟨8, by decide⟩
  have hmLe : (40 : UInt64).toNat + 16 * L.entries.length ≤ (544 : UInt64).toNat := by
    simp only [L, entries, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  have hiLe : (152 : UInt64).toNat + 56 * L.views.length ≤ (544 : UInt64).toNat := by
    simp only [L, views, metasFirstLayout, List.length_cons, List.length_nil]
    decide
  obtain ⟨s2, sM, sI, u0, hOp, hM, hI, hX, hWire, hSc, hCfg, _, _, _, hBr, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 152) (kd := 544)
      prog op amount hBuf hFit hMems rfl rfl rfl (by decide) hmLe hiLe (by decide)
  unfold cpiDepStage at hStg
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  rw [hLd, hLd, hLd, hLd, hLd, hLd, hLd,
    hTbl.1, hTbl.2.1, hTbl.2.2.1, hTbl.2.2.2.1, hTbl.2.2.2.2.1, hTbl.2.2.2.2.2.1, hTbl.2.2.2.2.2.2] at hStg
  have alloc : stackAlloc 560 s = .ok buf { s with stackSp := buf } := rfl
  obtain ⟨_, _, hAl, hStg⟩ := (bind_ok_iff ..).mp hStg
  rw [alloc] at hAl
  cases hAl
  have hG : (do
      (storeU8 (buf + 544) 0 op >>= fun _ => storeU64 (buf + 544) 1 amount)
      writeMetasList L.metasPtr L.entries
      writeInfosList L.infosPtr L.views
      CPI.writeInstruction buf prog.keyPtr L.metasPtr (UInt64.ofNat L.entries.length) (buf + 544) 9
      pure (buf, buf + 152)) { s with stackSp := buf } = .ok (buf0, infos0) u := by
    simpa only [L, entries, views, metasFirstLayout, writeMetasList, writeInfosList,
      bind_assoc, pure_bind, u64_add_assoc, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat, UInt64.reduceAdd] using hStg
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
  have hInj := SvmStep.ok.inj hG
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hInj.1
  cases hInj.2
  have hBufHi : buf.toNat + 560 ≤ STACK_MEM_HI.toNat := by
    have h560 : (560 : UInt64).toNat = 560 := rfl
    rw [hBuf.bNat, h560, Nat.sub_add_cancel hRoom.1]
    exact hRoom.2
  obtain ⟨hOpU, hAmtU⟩ := bytesReady_op_amt hBr
  refine ⟨u, buf, L.call, hBufHi, hWire, hSc.handler, hCfg.2.2, hSc.txAlloc, ?_, ?_, hSys⟩
  · rw [hWire.dataPtr]
    exact hOpU
  · rw [hWire.dataPtr]
    exact hAmtU

#print axioms bytesReady_op_amt
#print axioms cpiDepositInsurance_extract_spec
end Percolator.Verify.TypedAuthenticLinkedStageCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticLinkedStageCpi."
