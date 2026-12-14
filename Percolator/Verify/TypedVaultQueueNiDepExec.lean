import Percolator.Verify.TypedVaultQueueNiDepTail
import Percolator.Verify.TypedVaultQueueNiDepCoreInputs
import Percolator.Verify.TypedVaultQueueNiDepCoreDiff
import LeanSVM.Verify.Hygiene

/-! # Concrete Op 2 (`DepositVault`) End-to-End Execution Witness (`vDepDispatch_ok`) -/

namespace Percolator.Verify.TypedVaultQueueNiDepExec

open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq
  requireKeyNe getClockSlot
open LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward LeanSVM.Verify.CpiInvokeAuto
open Percolator PercolatorVault
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultWithdrawExists
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultQueueNiFixture
open Percolator.Verify.TypedVaultQueueNiDepPre
open Percolator.Verify.TypedVaultQueueNiDepApply
open Percolator.Verify.TypedVaultQueueNiDepTail
open Percolator.Verify.TypedVaultQueueNiDepTab
open Percolator.Verify.TypedVaultQueueNiDepCoreRun
open Percolator.Verify.TypedVaultQueueNiDepCoreDiff
open Percolator.Verify.TypedVaultQueueNiDepCoreInputs

private theorem bind_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    {s t : SvmState} {a : α} (h : m s = .ok a t) : (m >>= f) s = f a t := by
  simp only [Bind.bind, SolanaM.bind, h]

private theorem storeU64_step (p off v : UInt64) (s : SvmState) :
    storeU64 p off v s = .ok () (s.writeU64 (p + off) v) := rfl

private theorem plain_writeU64 {s0 s : SvmState} (hP : Plain s0 s) (p v : UInt64) :
    Plain s0 (s.writeU64 p v) := by
  obtain ⟨m, sp0, rfl⟩ := hP
  exact ⟨(SvmState.writeU64 { s0 with mem := m, stackSp := sp0 } p v).mem, sp0, rfl⟩

private theorem step_accs7_table {sPost : SvmState}
    (hFr : MemStackOr vDepS0 sPost depFoot) (hP : Plain vDepS0 sPost)
    (hRoom : StackRoom sPost 1480) (hNz : (1480 : UInt64) < sPost.stackSp) :
    ∃ table,
      depositTransferTail (depPtr 9) (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3)
        (depPtr 6) (depPtr 7) (depPtr 8) 1000 sPost =
      depositCpiBody (depPtr 9) (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3)
        (depPtr 6) (depPtr 7) (depPtr 8) 1000 table ∧
      MemStackOr vDepS0 table depFoot ∧ Plain vDepS0 table ∧
      StackRoom table 1424 ∧ (1208 : UInt64) < table.stackSp := by
  let accs7 := sPost.stackSp - 56
  have h56N : (56 : UInt64).toNat = 56 := rfl
  have hRm1 : 1480 ≤ sPost.stackSp.toNat := hRoom.1
  have hHiS : sPost.stackSp.toNat ≤ STACK_MEM_HI.toNat := hRoom.2
  have hMax64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hAlloc : stackAlloc 56 sPost = .ok accs7 { sPost with stackSp := accs7 } :=
    (CpiScratchBudget.alloc_frame_eq (reserve := 56) rfl ⟨by omega, hHiS⟩
      (UInt64.lt_iff_toNat_lt.mpr (by omega)) (rfl : _ = accs7)).1
  have hSpA : accs7.toNat + 56 = sPost.stackSp.toNat := by
    have hSub : accs7.toNat = sPost.stackSp.toNat - 56 := u64_sub_toNat_noWrap (by omega)
    omega
  have hNW : accs7.toNat + 56 ≤ 2 ^ 64 := by omega
  let s0 := { sPost with stackSp := accs7 }
  let s1 := s0.writeU64 (accs7 + 0) (depPtr 4)
  let s2 := s1.writeU64 (accs7 + 8) (depPtr 5)
  let s3 := s2.writeU64 (accs7 + 16) (depPtr 2)
  let s4 := s3.writeU64 (accs7 + 24) (depPtr 3)
  let s5 := s4.writeU64 (accs7 + 32) (depPtr 6)
  let s6 := s5.writeU64 (accs7 + 40) (depPtr 7)
  let s7 := s6.writeU64 (accs7 + 48) (depPtr 8)
  have hDj (s : SvmState) (p q v : UInt64) (hp : p.toNat + 8 ≤ 56) (hq : q.toNat + 8 ≤ 56)
      (h : p.toNat + 8 ≤ q.toNat) :
      (s.writeU64 (accs7 + q) v).readU64 (accs7 + p) = s.readU64 (accs7 + p) :=
    SplTokenSpecs.writeU64_readU64_disj s accs7 p q v (by omega) (by omega) (Or.inl h)
  have hRd0 : s7.readU64 (accs7 + 0) = depPtr 4 := by
    rw [hDj _ 0 48 _ (by decide) (by decide) (by decide), hDj _ 0 40 _ (by decide) (by decide) (by decide),
        hDj _ 0 32 _ (by decide) (by decide) (by decide), hDj _ 0 24 _ (by decide) (by decide) (by decide),
        hDj _ 0 16 _ (by decide) (by decide) (by decide), hDj _ 0 8 _ (by decide) (by decide) (by decide)]
    exact readU64_writeU64_same' s0 _ _
  have hRd1 : s7.readU64 (accs7 + 8) = depPtr 5 := by
    rw [hDj _ 8 48 _ (by decide) (by decide) (by decide), hDj _ 8 40 _ (by decide) (by decide) (by decide),
        hDj _ 8 32 _ (by decide) (by decide) (by decide), hDj _ 8 24 _ (by decide) (by decide) (by decide),
        hDj _ 8 16 _ (by decide) (by decide) (by decide)]
    exact readU64_writeU64_same' s1 _ _
  have hRd2 : s7.readU64 (accs7 + 16) = depPtr 2 := by
    rw [hDj _ 16 48 _ (by decide) (by decide) (by decide), hDj _ 16 40 _ (by decide) (by decide) (by decide),
        hDj _ 16 32 _ (by decide) (by decide) (by decide), hDj _ 16 24 _ (by decide) (by decide) (by decide)]
    exact readU64_writeU64_same' s2 _ _
  have hRd3 : s7.readU64 (accs7 + 24) = depPtr 3 := by
    rw [hDj _ 24 48 _ (by decide) (by decide) (by decide), hDj _ 24 40 _ (by decide) (by decide) (by decide),
        hDj _ 24 32 _ (by decide) (by decide) (by decide)]
    exact readU64_writeU64_same' s3 _ _
  have hRd4 : s7.readU64 (accs7 + 32) = depPtr 6 := by
    rw [hDj _ 32 48 _ (by decide) (by decide) (by decide), hDj _ 32 40 _ (by decide) (by decide) (by decide)]
    exact readU64_writeU64_same' s4 _ _
  have hRd5 : s7.readU64 (accs7 + 40) = depPtr 7 := by
    rw [hDj _ 40 48 _ (by decide) (by decide) (by decide)]
    exact readU64_writeU64_same' s5 _ _
  have hEq : depositTransferTail (depPtr 9) (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3)
      (depPtr 6) (depPtr 7) (depPtr 8) 1000 sPost =
      depositCpiBody (depPtr 9) (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3)
        (depPtr 6) (depPtr 7) (depPtr 8) 1000 s7 := by
    unfold depositTransferTail
    rw [bind_ok hAlloc, bind_ok (storeU64_step ..), bind_ok (storeU64_step ..),
        bind_ok (storeU64_step ..), bind_ok (storeU64_step ..), bind_ok (storeU64_step ..),
        bind_ok (storeU64_step ..), bind_ok (storeU64_step ..),
        deposit_cpi_body_shape, hRd0, hRd1, hRd2, hRd3, hRd4, hRd5, readU64_writeU64_same' s6 _ _]
  have hFr7 : MemStackOr vDepS0 s7 depFoot := fun x hx => by
    have hGe : STACK_MEM_HI.toNat ≤ x.toNat := Nat.le_of_not_gt fun hLt => hx (Or.inl hLt)
    have hOut : ¬ inSpanNat accs7 56 x := fun h => by
      unfold inSpanNat at h
      omega
    rw [SplTokenSpecs.writeU64_mem_outside_buf _ _ 48 _ x 56 hNW (by decide) hOut,
        SplTokenSpecs.writeU64_mem_outside_buf _ _ 40 _ x 56 hNW (by decide) hOut,
        SplTokenSpecs.writeU64_mem_outside_buf _ _ 32 _ x 56 hNW (by decide) hOut,
        SplTokenSpecs.writeU64_mem_outside_buf _ _ 24 _ x 56 hNW (by decide) hOut,
        SplTokenSpecs.writeU64_mem_outside_buf _ _ 16 _ x 56 hNW (by decide) hOut,
        SplTokenSpecs.writeU64_mem_outside_buf _ _ 8 _ x 56 hNW (by decide) hOut,
        SplTokenSpecs.writeU64_mem_outside_buf _ _ 0 _ x 56 hNW (by decide) hOut]
    exact hFr x hx
  have hP0 : Plain vDepS0 s0 := by
    obtain ⟨m, _, rfl⟩ := hP
    exact ⟨m, accs7, rfl⟩
  have hP7 : Plain vDepS0 s7 :=
    plain_writeU64 (plain_writeU64 (plain_writeU64 (plain_writeU64 (plain_writeU64
      (plain_writeU64 (plain_writeU64 hP0 _ _) _ _) _ _) _ _) _ _) _ _) _ _
  have hRm7 : StackRoom s7 1424 := ⟨by change 1424 ≤ accs7.toNat
                                       omega, by change accs7.toNat ≤ STACK_MEM_HI.toNat
                                                 omega⟩
  have hNz7 : (1208 : UInt64) < s7.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
    have h := UInt64.lt_iff_toNat_lt.mp hNz
    change 1480 < sPost.stackSp.toNat at h
    change 1208 < accs7.toNat
    omega)
  exact ⟨s7, hEq, hFr7, hP7, hRm7, hNz7⟩

/-- Concrete non-vacuous execution witness: compiled `PercolatorVault.dispatch` Op 2
(`DepositVault`) succeeds with committed-mode linked Core Op 6 (`DepositCollateral`) CPI. -/
theorem vDepDispatch_ok :
    ∃ postDep, PercolatorVault.dispatch ACC_MEM_LO vDepS0 = .ok () postDep ∧ StackRoom postDep 216 := by
  obtain ⟨sPost, hDisp, hFrP, hPP, hRmP, hNzP, _⟩ := depPrefix_to_tail
  obtain ⟨table, hTail, hFrT, hPT, hRmT1424, hNzT⟩ := step_accs7_table hFrP hPP hRmP hNzP
  have hRmT : StackRoom table 1208 := ⟨by have := hRmT1424.1
                                          omega, hRmT1424.2⟩
  let buf := table.stackSp - 1208
  let L := depositLayout buf (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3) (depPtr 6) (depPtr 7) (depPtr 8)
  have bg : CpiScratchBudget table 1208 buf := CpiScratchBudget.of_room hRmT hNzT
  obtain ⟨hAlloc, _, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl hRmT hNzT (rfl : _ = buf)
  obtain ⟨s2, sM, sI, u, hOp, hMetas, hInfos, hHdr, wire, scratch, cfg, _, _, ixHdr, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 280) (kd := 1120) (depPtr 9)
      IxOp.depositCollateral 1000 bg
      (deposit_fits bg (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3) (depPtr 6) (depPtr 7) (depPtr 8))
      depMems rfl rfl rfl (by decide) (by simp [L, depositLayout, depositEntries])
      (by simp [L, depositLayout]) (by decide)
  have h1208N : (1208 : UInt64).toNat = 1208 := rfl
  have hZ0 : (0 : UInt64).toNat = 0 := rfl
  have hRmT1 : 1208 ≤ table.stackSp.toNat := hRmT.1
  have hSub : buf.toNat = table.stackSp.toNat - 1208 := u64_sub_toNat_noWrap (by omega)
  have hBufPos : 0 < buf.toNat := by
    have h := UInt64.lt_iff_toNat_lt.mp hNzT
    change 1208 < table.stackSp.toNat at h
    omega
  have hHiT : table.stackSp.toNat ≤ STACK_MEM_HI.toNat := hRmT.2
  have hMax64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hIxNz : L.call.ixPtr ≠ 0 := fun hZ => by
    have h0 := congrArg UInt64.toNat hZ
    change buf.toNat = 0 at h0
    omega
  have hMetasPtrNz : L.entries.length ≠ 0 → (L.call.inv u).metasPtr ≠ 0 := fun _ hZ => by
    have hM : (L.call.inv u).metasPtr = buf + 40 := by
      change memReadU64 u.mem (buf + 8) = buf + 40
      rw [memReadU64_eq_readU64 u]
      exact ixHdr.2.2.1
    rw [hM] at hZ
    have h0 := congrArg UInt64.toNat hZ
    have h40 : (40 : UInt64).toNat = 40 := rfl
    rw [u64_add_toNat_noWrap (by omega)] at h0
    omega
  have hInfosNz : L.views.length ≠ 0 → L.call.infosPtr ≠ 0 := fun _ hZ => by
    have h0 := congrArg UInt64.toNat hZ
    have h280 : (280 : UInt64).toNat = 280 := rfl
    change (buf + 280).toNat = 0 at h0
    rw [u64_add_toNat_noWrap (by omega)] at h0
    omega
  obtain ⟨mT, spT, hTabEq⟩ := hPT
  have hCspEq : table.callerSlotPrivileges = vDepS0.callerSlotPrivileges := by rw [hTabEq]
  have hBaseU : u.cpiBaselineMem = none := cfg.1.trans (by rw [hTabEq]
                                                           rfl)
  have hTxT : table.txDataAllocated = 0 := by
    rw [hTabEq]
    rfl
  have hTxU : u.txDataAllocated ≤ MAX_TX_DATA_ALLOC := by
    rw [scratch.txAlloc, hTxT]
    decide
  have hHandT : table.cpiHandler = calleeLinkedProgramCpiHandler (accKey table (depPtr 9))
      Core.dispatch defaultCpiHandler := by
    have hK9 : accKey table (depPtr 9) = vPercProg :=
      (depTab_key hFrT ⟨9, by decide⟩ (by decide)).trans (by decide +kernel)
    rw [hK9, hTabEq]
    rfl
  have hPrivFn : ∀ e ∈ L.entries, ∃ v ∈ L.views, accKey table v = accKey table e.1 ∧
      (e.2.1 ≠ 0 → SplTokenSpecs.accCallerWritable table v = true) ∧
      (e.2.2 ≠ 0 → SplTokenSpecs.accCallerSigner table v = true ∨
        cpiSignedBySeeds u.mem u.callerProgramId v.keyPtr L.call.seedsPtr L.call.seedsLen = true) := by
    have hWr (p : AccountView) (hp : vDepS0.callerSlotPrivileges (p + ABI.accLamportsOffset) = some (false, true)) :
        SplTokenSpecs.accCallerWritable table p = true := by
      unfold SplTokenSpecs.accCallerWritable
      rw [hCspEq, hp]
    intro e he
    simp only [L, depositLayout, depositEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨depPtr 4, by simp [L, depositLayout], rfl, fun _ => hWr _ (by decide +kernel), fun h => absurd rfl h⟩
    · exact ⟨depPtr 5, by simp [L, depositLayout], rfl, fun _ => hWr _ (by decide +kernel), fun h => absurd rfl h⟩
    · refine ⟨depPtr 2, by simp [L, depositLayout], rfl, fun h => absurd rfl h, fun _ => Or.inl ?_⟩
      unfold SplTokenSpecs.accCallerSigner
      rw [hCspEq, show vDepS0.callerSlotPrivileges (depPtr 2 + ABI.accLamportsOffset) = some (true, false) from
        by decide +kernel]
    · exact ⟨depPtr 3, by simp [L, depositLayout], rfl, fun _ => hWr _ (by decide +kernel), fun h => absurd rfl h⟩
    · exact ⟨depPtr 6, by simp [L, depositLayout], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
    · exact ⟨depPtr 7, by simp [L, depositLayout], rfl, fun _ => hWr _ (by decide +kernel), fun h => absurd rfl h⟩
    · exact ⟨depPtr 8, by simp [L, depositLayout], rfl, fun h => absurd rfl h, fun h => absurd rfl h⟩
  have hCaller : ∀ a ∈ L.views, CallerAccount table a := fun a ha => by
    simp only [L, depositLayout, List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨by decide +kernel, by decide +kernel, by rw [hCspEq]
                                                              decide +kernel⟩
  have hCallee : cpiPrivilegesValid u.mem (L.call.inv u) = true →
      ∃ prop, cpiDataLensValid u.mem prop (L.call.inv u) (L.call.inv u).infos = true ∧
        table.cpiHandler u.mem (L.call.inv u) = (0, prop) ∧
        (cpiModeOf u (L.call.inv u) == .committed →
          cpiCommittedWritebackOk u.mem prop (L.call.inv u) = true) ∧
        let inv := L.call.inv u
        let used := table.txDataAllocated + cpiTotalDataIncrease u.mem prop inv inv.infos
        table.txDataAllocated ≤ used ∧ used ≤ MAX_TX_DATA_ALLOC := by
    intro hPriv
    have hLensT := depLens hFrT
    have hNodupT := depNodup hFrT
    have hLenMax : ∀ a ∈ depViews, table.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN :=
      fun a ha => (hLensT a ha).2
    obtain ⟨cs, hM⟩ := cpi7_marshal_some wire hHiT depWins hNodupT hLenMax rfl (accKey table (depPtr 9))
    obtain ⟨I, hI0, hI1, hI3, hI5, H⟩ := depCoreInputs_ok hFrT hHiT hTxU wire rfl hPriv
      (wire.bytes_of_ready_len bytes rfl) hM
    obtain ⟨tMid, ct, hCoreDisp, hFrTr, hFrCore, hCtBase⟩ :=
      core_deposit_exec I H (by rw [(marshalCpiCalleeStateWith_baseline hM).1]
                                rfl)
    obtain ⟨hDiff, hUnch⟩ := core_deposit_diff_and_hdr hHiT depWins hNodupT hLenMax
      ((depTab_dataLen hFrT ⟨4, by decide⟩ (by decide)).trans (by decide +kernel))
      ((depTab_dataLen hFrT ⟨5, by decide⟩ (by decide)).trans (by decide +kernel))
      ((depTab_dataLen hFrT ⟨3, by decide⟩ (by decide)).trans (by decide +kernel))
      ((depTab_dataLen hFrT ⟨7, by decide⟩ (by decide)).trans (by decide +kernel))
      ((depTab_owner hFrT ⟨4, by decide⟩ (by decide)).trans
        ((show (depSpec ⟨4, by decide⟩).owner = (depSpec ⟨9, by decide⟩).key from by decide +kernel).trans
          (depTab_key hFrT ⟨9, by decide⟩ (by decide)).symm))
      ((depTab_owner hFrT ⟨5, by decide⟩ (by decide)).trans
        ((show (depSpec ⟨5, by decide⟩).owner = (depSpec ⟨9, by decide⟩).key from by decide +kernel).trans
          (depTab_key hFrT ⟨9, by decide⟩ (by decide)).symm))
      wire hPriv hM I hI0 hI1 hI3 hI5 hFrTr hFrCore hCtBase
    have hCalOk := cpi7_callee_succeeds hHiT ⟨by decide +kernel, by decide +kernel⟩ hHandT wire hPriv hM
      hCoreDisp hDiff
    obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfosE⟩ := cpi7_resolve_positional wire hHiT depWins hNodupT
    obtain ⟨hND, _, _, _, _, _, _, _, _, _, _, _⟩ := cpi7_valid_slot_meta wire hHiT depWins hNodupT hPriv hM
    obtain ⟨hSh, hDisjViews, hOrigLen⟩ := cpi7_views_geom hHiT depMems hLensT (depSlotsDisj hFrT) wire hLenI hInfosE
    have hUnch' := cpi7_unch_adapt hM hRes hLenI hSpecs (fun k => (hND k).2) hUnch
    obtain ⟨hDataLens, hWbOk, hZeroInc⟩ := agave_commit_checks_ok (views := depViews) hM hRes rfl
      (by change (L.call.inv u).infos.length = 7
          exact hLenI) hNdI hSh hDisjViews hOrigLen hUnch'
    refine ⟨commitCpiCalleeWritable u.mem (L.call.inv u) ct, hDataLens, hCalOk, fun _ => hWbOk, ?_, ?_⟩
    · rw [hZeroInc, UInt64.add_zero]
      exact UInt64.le_refl _
    · rw [hZeroInc, UInt64.add_zero, hTxT]
      decide
  obtain ⟨postDep, hSys, hFwd⟩ := CpiMarshalForward.of_wire_forward (lo := buf) (reserve := 1208) (err := id)
    wire hHiT scratch.sp scratch.slot scratch.txAlloc ⟨by omega, by omega⟩
    hIxNz hMetasPtrNz hInfosNz (show (0 : UInt64) ≤ MAX_CPI_SIGNERS from by decide) (fun h => absurd rfl h)
    (show 7 ≤ 255 from by decide) (show 7 ≤ 255 from by decide)
    (fun e he => by simp only [L, depositLayout, depositEntries, List.mem_cons, List.mem_nil_iff, or_false] at he
                    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    all_goals exact depWins _ (by simp [depViews]))
    depWins (depNodup hFrT) hPrivFn (fun h => by simp [hBaseU] at h) hCallee hCaller
  have hMetas' : writeMetasList (buf + 40)
      (depositEntries (depPtr 4) (depPtr 5) (depPtr 2) (depPtr 3) (depPtr 6) (depPtr 7) (depPtr 8)) s2 =
      .ok () sM := hMetas
  have hInfos' : writeInfosList (buf + 280)
      [depPtr 4, depPtr 5, depPtr 2, depPtr 3, depPtr 6, depPtr 7, depPtr 8] sM = .ok () sI := hInfos
  have hHdr' : CPI.writeInstruction buf (depPtr 9).keyPtr (buf + 40) 7 (buf + 1120) 9 sI = .ok () u := hHdr
  have hSys' : (sysInvokeSignedC buf (buf + 280) 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) u =
      .ok () postDep := hSys
  refine ⟨postDep, ?_, ⟨by have := hFwd.frame.stack.1
                           have := hRmT1424.1
                           omega, Nat.le_trans hFwd.frame.stack.2 hRmT1424.2⟩⟩
  rw [hDisp, hTail]
  unfold depositCpiBody
  rw [bind_ok hAlloc, bind_ok hOp, bind_ok hMetas', bind_ok hInfos', bind_ok hHdr']
  exact hSys'

end Percolator.Verify.TypedVaultQueueNiDepExec

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepExec."
