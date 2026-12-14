import Percolator.Verify.TypedRewardOpenWitnessGeom
import LeanSVM.Verify.ConstructiveCpiFwd

/-!
Constructive forward execution of `claimBody` (`cpiClaimReward`) through the real linked Core
CPI handler (`calleeLinkedProgramCpiHandler` + `Core.dispatch` Op 12 + nested SPL transfer).
-/

namespace Percolator.Verify.TypedRewardOpenWitnessCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveCpiFwd
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenWitnessSpl
open Percolator.Verify.TypedRewardOpenWitnessMarshal
open Percolator.Verify.TypedRewardOpenWitnessLift
open Percolator.Verify.TypedRewardOpenWitnessMeta
open Percolator.Verify.TypedRewardOpenWitnessBase
open Percolator.Verify.TypedRewardOpenWitnessDispatch
open Percolator.Verify.TypedRewardOpenWitnessStage
open Percolator.Verify.TypedRewardOpenWitnessGeom

private theorem singleton_contains (a : List UInt8) : [a].contains a = true := by
  simp

/-- Full constructive forward theorem for `claimBody` (`cpiClaimReward`) under the real linked
Core handler `rewardLinkedCpi (accKey s prog)`. -/
theorem claimBody_linked_succeeds {s : SvmState}
    {prog dex mkt auth mint vault dest tok : AccountView} {amount : UInt64} {cfg : Ptr} {bump : UInt8}
    (room : StackRoom s 633)
    (hSpLo : STACK_MEM_LO.toNat + 632 ≤ s.stackSp.toNat)
    (hProgMem : inAccMem prog 88)
    (hCfgLo : STACK_MEM_HI.toNat ≤ cfg.toNat) (hCfgNW : cfg.toNat + 32 < 2 ^ 64)
    (hCallerL : s.callerProgramId.length = 32)
    (hBaseNone : s.cpiBaselineMem = none)
    (hLinked : s.linkedCalleeProgs = [pubkeyToBytes (accKey s prog)])
    (hHandler : s.cpiHandler = rewardLinkedCpi (accKey s prog))
    (hW0 : SplTokenSpecs.accCallerWritable s dex = true)
    (hW1 : SplTokenSpecs.accCallerWritable s mkt = true)
    (hW4 : SplTokenSpecs.accCallerWritable s vault = true)
    (hW5 : SplTokenSpecs.accCallerWritable s dest = true)
    (hSlots : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], CallerAccount s a)
    (hPda : pdaDerive (pda3SeedsBytes TAG_REW_AUTH (readPubkey s cfg) bump) s.callerProgramId =
      pubkeyToBytes (accKey s auth))
    (hOff : ConcreteIsOffCurvePda (accKey s auth))
    (P : ClaimCallerPre s prog dex mkt auth mint vault dest tok amount) :
    ∃ t : SvmState,
      claimBody prog dex mkt auth mint vault dest tok amount cfg bump s = .ok () t ∧
      t.readU64 (AccountView.dataPtr dest + 64) = s.readU64 (AccountView.dataPtr dest + 64) + amount ∧
      t.readU64 (AccountView.dataPtr vault + 64) = s.readU64 (AccountView.dataPtr vault + 64) - amount ∧
      t.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) =
        s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) - amount ∧
      t.readU64 (dest + ABI.accDataLenOffset) = s.readU64 (dest + ABI.accDataLenOffset) ∧
      t.readU64 (vault + ABI.accDataLenOffset) = s.readU64 (vault + ABI.accDataLenOffset) ∧
      t.readU64 (mkt + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) ∧
      t.stackSp = s.stackSp - 632 ∧ t.slot = s.slot ∧ t.cpiBaselineMem = none ∧
      (∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
        (∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
          ¬ inSpanNat a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) x) →
        t.mem x = s.mem x) := by
  let buf := s.stackSp - 632
  let vs := [dex, mkt, auth, mint, vault, dest, tok]
  let L := metasFirstLayout buf (claimEntries dex mkt auth mint vault dest tok) vs (buf + 560 + 56) 1
  have hBufNat : buf.toNat = s.stackSp.toNat - 632 :=
    u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by decide : (632 : UInt64).toNat ≤ 633) room.1))
  have hBufNz : buf ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    have h1 := room.1
    change buf.toNat = 0 at h0
    omega
  have hInfNz : buf + 152 ≠ 0 := fun h => by
    have h0 := congrArg UInt64.toNat h
    have h1 := room.1
    have h2 := room.2
    have h3 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h152 : (152 : UInt64).toNat = 152 := rfl
    rw [u64_add_toNat_noWrap (by omega)] at h0
    change _ = 0 at h0
    omega
  obtain ⟨u, z, hAlloc, hMarshal, hSeeds, wireZ, hBytes9, hPriv, hAccs,
    hSpZ, hSlotZ, hTxZ, hHandZ, hCallerZ, hCfgZ, hAccZ⟩ :=
    claim_stage_all room hSpLo P.mems P.nodup hCfgLo hCfgNW hCallerL hW0 hW1 hW4 hW5 hSlots hPda hOff
  have hWins : ∀ a ∈ vs, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (P.mems a ha)
  obtain ⟨cs, hM⟩ := claim_marshal_some wireZ room.2 hWins P.nodup (fun a ha => (P.lens a ha).2) rfl (accKey s prog)
  obtain ⟨cs', hDisp, hMkt', _, _, hSplV', hSplD', hBs, hHdrKeep⟩ :=
    claim_core_dispatch room.2 P hTxZ rfl wireZ hBytes9 hPriv hM
  obtain ⟨hRes, hLenI, hSpecs, hNdI, hInfos⟩ := claim_resolve wireZ room.2 hWins P.nodup
  obtain ⟨hND, _, _, _, _, hMW1, hMW4, hMW5, _, _, _, _⟩ :=
    claim_slot_meta wireZ room.2 hWins P.nodup hPriv hM
  have hInfoMax : ∀ info ∈ (L.call.inv z).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hMem => by
    rw [hInfos] at hMem
    simp only [expectedCpiInfosList, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact (P.lens _ (by simp)).2
  have hDiff := cpi7_diff_ok hM hRes hLenI hSpecs (fun k => (hND k).2) hInfoMax hBs
    (fun k hk => (hHdrKeep k hk).2.1)
  have hProgPk : readPubkey z (L.call.inv z).progKeyPtr = accKey s prog := by
    rw [wireZ.programPtr]
    have hP1 : STACK_MEM_HI.toNat ≤ prog.toNat := hProgMem.1
    have hP2 : prog.toNat + 88 < 2 ^ 64 := hProgMem.2
    have hPK : prog.keyPtr.toNat = prog.toNat + 8 := u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact claim_above_pk wireZ room.2
      (Nat.le_trans hP1 (by
        rw [hPK]
        exact Nat.le_add_right _ _))
      (by
        rw [hPK]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 39 ≤ 88) _) hP2)
  have hIsProg : isProgInv (accKey s prog) z.mem (L.call.inv z) := by
    unfold isProgInv
    have hW := congrArg (fun p : Pubkey => (p.w0, p.w1, p.w2, p.w3)) hProgPk
    simp only [readPubkey, Prod.mk.injEq] at hW
    exact ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2⟩
  have hProgBytes : memReadBytes z.mem (L.call.inv z).progKeyPtr 32 = pubkeyToBytes (accKey s prog) := by
    rw [memReadBytes_32_eq_pubkeyToBytes z]
    exact congrArg pubkeyToBytes hProgPk
  have hCalOk : z.cpiHandler z.mem (L.call.inv z) =
      (0, commitCpiCalleeWritable z.mem (L.call.inv z) cs') := by
    rw [hHandZ, hHandler]
    exact calleeLinkedCpiHandler_callee_succeeds (accKey s prog)
      (calleeEntryOfProgram Core.dispatch) defaultCpiHandler z.mem (L.call.inv z) cs cs'
      hIsProg hPriv hM ((calleeEntryOfProgram_ok0_iff Core.dispatch cs cs').mpr hDisp) hDiff
  obtain ⟨hSh, hDisjV, hOrigLen⟩ := claim_views_geom room.2 P.mems P.lens P.slotsDisj wireZ hLenI hInfos
  have hUnchAd := cpi7_unch_adapt hM hRes hLenI hSpecs (fun k => (hND k).2) hHdrKeep
  obtain ⟨hDataLens, hWbOk, hZeroInc⟩ := agave_commit_checks_ok
    (views := vs) hM hRes rfl hLenI hNdI hSh hDisjV hOrigLen hUnchAd
  have hMode : cpiModeOf z (L.call.inv z) = .committed := by
    unfold cpiModeOf
    rw [hCfgZ.2.2, hLinked, hProgBytes, singleton_contains]
    rfl
  have hBaseZ : z.cpiBaselineMem = none := hCfgZ.1.trans hBaseNone
  let prop := commitCpiCalleeWritable z.mem (L.call.inv z) cs'
  have hSys := sysInvokeSignedC_succeeds buf (buf + 152) 7 (buf + 560 + 56) 1 z (L.call.inv z)
    prop hBufNz (Or.inr hInfNz) (by decide) rfl hPriv hAccs (by rw [hBaseZ]
                                                                intro h
                                                                cases h)
    hCalOk (fun _ => hWbOk) hDataLens
    (by rw [hZeroInc, UInt64.add_zero]
        exact UInt64.le_refl _)
    (by rw [hZeroInc, UInt64.add_zero, hTxZ]
        exact P.txAlloc)
  let t := { z with
    mem := fun a => if ((L.call.inv z).infos.filterMap
        (cpiWriteWindowOf z.mem prop (L.call.inv z) · (cpiModeOf z (L.call.inv z)))).any (·.contains a)
      then prop a else z.mem a,
    txDataAllocated := z.txDataAllocated + cpiTotalDataIncrease z.mem prop (L.call.inv z) (L.call.inv z).infos,
    returnData := (match z.cpiReturnDataHandler z.mem (L.call.inv z) with
      | none => ([], [])
      | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).1,
    returnDataProgramId := (match z.cpiReturnDataHandler z.mem (L.call.inv z) with
      | none => ([], [])
      | some (pid, rdata) => if rdata.isEmpty then ([], []) else (rdata, pid)).2,
    cpiBaselineMem := if z.cpiBaselineMem.isSome then
      some (fun a => if ((L.call.inv z).infos.filterMap
        (cpiWriteWindowOf z.mem prop (L.call.inv z) · (cpiModeOf z (L.call.inv z)))).any (·.contains a)
        then prop a else z.mem a) else z.cpiBaselineMem,
    cpiTrace := z.cpiTrace ++ [L.call.inv z] }
  have hBody : claimBody prog dex mkt auth mint vault dest tok amount cfg bump s = .ok () t :=
    (bind_ok_iff ..).mpr ⟨buf, { s with stackSp := buf }, hAlloc,
      (bind_ok_iff ..).mpr ⟨(), u, hMarshal,
        (bind_ok_iff ..).mpr ⟨buf + 560 + 56, z, hSeeds, (bind_ok_iff ..).mpr ⟨0, t, hSys, rfl⟩⟩⟩⟩
  have hAllowW : ∀ (k : Nat) (hk : k < 7),
      cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) k + ABI.accIsWritableOffset) ≠ 0 →
      cpiMetaAllowsWrite z.mem (L.call.inv z) ((L.call.inv z).infos[k]'(hLenI.symm ▸ hk)) = true := by
    intro k hk hNe0
    have hv := marshalCpiCalleeState_valid_input hM
    have hkS : k < (cpiCalleeAccSpecs z.mem (L.call.inv z)).length := by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact hk
    have hSp := hv.slotsValid k hkS
    unfold ValidAccSlot at hSp
    have hDk : ((cpiCalleeAccSpecs z.mem (L.call.inv z))[k]'hkS).isDup = false := (hND ⟨k, hk⟩).2
    rw [hDk] at hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hSp
    have hW : cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) k + ABI.accIsWritableOffset) =
        ((cpiCalleeAccSpecs z.mem (L.call.inv z))[k]'hkS).isWritable := hSp.2.2.1
    rw [hW] at hNe0
    have hEq : ((cpiCalleeAccSpecs z.mem (L.call.inv z))[k]'hkS).isWritable =
        if cpiMetaAllowsWrite z.mem (L.call.inv z) ((L.call.inv z).infos[k]'(hLenI.symm ▸ hk)) then 1 else 0 := by
      rw [getElem_eq_of_list_eq hSpecs hkS, List.getElem_map]
      rfl
    rw [hEq] at hNe0
    cases hA : cpiMetaAllowsWrite z.mem (L.call.inv z) ((L.call.inv z).infos[k]'(hLenI.symm ▸ hk)) with
    | true => rfl
    | false =>
      simp [hA] at hNe0
  have hReadSlot : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (off : UInt64),
      vs[k]? = some v →
      cpiMetaAllowsWrite z.mem (L.call.inv z) ((L.call.inv z).infos[k]'(hLenI.symm ▸ hk)) = true →
      off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat →
      t.readU64 (AccountView.dataPtr v + off) =
        cs'.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) k) + off) := by
    intro k hk v off hVk hWk hOff
    have hkI : k < (L.call.inv z).infos.length := hLenI.symm ▸ hk
    obtain ⟨_, rb2, _, _, rb5⟩ :=
      commitCpiCalleeWritable_slot_readback (views := vs) hM hRes hLenI hNdI hSh hDisjV hkI hWk
    have hLenEq : memReadU64 prop (((L.call.inv z).infos[k]'hkI).infoPtr + 16) =
        ((L.call.inv z).infos[k]'hkI).dataLen := rb2.trans (hUnchAd k hkI hWk).2.1
    have hVsEq : vs[k]'(by change k < 7
                           exact hk) = v :=
      Option.some.inj ((List.getElem?_eq_getElem (by change k < 7
                                                     exact hk)).symm.trans hVk)
    have hDlK : ((L.call.inv z).infos[k]'hkI).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
      rw [getElem_eq_of_list_eq hInfos hkI, exp_getElem_dataLen, hVsEq]
    have hDpK : ((L.call.inv z).infos[k]'hkI).dataPtr = AccountView.dataPtr v := by
      have := (hSh k hkI).dataEq
      rw [hVsEq] at this
      exact this
    have hvM : v ∈ vs := List.mem_of_getElem? hVk
    have hNW : ((L.call.inv z).infos[k]'hkI).dataPtr.toNat + ((L.call.inv z).infos[k]'hkI).dataLen.toNat < 2 ^ 64 := by
      rw [hDpK, hDlK]
      have := (P.lens v hvM).1
      omega
    have hSlotNW : (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) k)).toNat +
        ((L.call.inv z).infos[k]'hkI).dataLen.toNat < 2 ^ 64 := by
      obtain ⟨hSpan, _, hStr⟩ := claim_slot_disj wireZ room.2 hWins P.nodup hM
      have hMaxN : ((L.call.inv z).infos[k]'hkI).dataLen.toNat ≤ MAX_ACCOUNT_DATA_LEN.toNat :=
        UInt64.le_iff_toNat_le.mp (hOrigLen k hkI).2
      have hM : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hAdd : (88 + ((L.call.inv z).infos[k]'hkI).dataLen).toNat =
          88 + ((L.call.inv z).infos[k]'hkI).dataLen.toNat := u64_add_toNat_noWrap (by omega)
      have hSp : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) k).toNat +
          (88 + ((L.call.inv z).infos[k]'hkI).dataLen).toNat < 2 ^ 64 :=
        (hSpan k hk (88 + ((L.call.inv z).infos[k]'hkI).dataLen) (by
          rw [hAdd]
          exact hStr k hk)).2
      have h0 : (0 : UInt64).toNat = 0 := rfl
      have hDpS := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs z.mem (L.call.inv z)) k) (off := 0) (by omega)
      rw [u64_add_0] at hDpS
      omega
    have hRes64 := committed_read64 (List.getElem_mem hkI) hWk (hOrigLen k hkI).2 hLenEq
      (hDlK.symm ▸ hOff) hNW hSlotNW rb5
    rw [hDpK] at hRes64
    change memReadU64 t.mem (AccountView.dataPtr v + off) = _
    simpa only [t, hMode] using hRes64
  have hDest' : t.readU64 (AccountView.dataPtr dest + 64) =
      s.readU64 (AccountView.dataPtr dest + 64) + amount :=
    (hReadSlot 5 (by decide) dest 64 rfl (hAllowW 5 (by decide) hMW5)
      (P.destSz.symm ▸ by decide)).trans hSplD'
  have hVault' : t.readU64 (AccountView.dataPtr vault + 64) =
      s.readU64 (AccountView.dataPtr vault + 64) - amount :=
    (hReadSlot 4 (by decide) vault 64 rfl (hAllowW 4 (by decide) hMW4)
      (P.vaultSz.symm ▸ by decide)).trans hSplV'
  have hMktEq' : t.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) =
      s.readU64 (AccountView.dataPtr mkt + MktOff.rewardAccrued) - amount :=
    (hReadSlot 1 (by decide) mkt MktOff.rewardAccrued rfl (hAllowW 1 (by decide) hMW1)
      (P.mktLen.symm ▸ by decide)).trans hMkt'
  have hOut : ∀ x : UInt64, STACK_MEM_HI.toNat ≤ x.toNat →
      (∀ a ∈ vs, ¬ inSpanNat a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) x) →
      t.mem x = s.mem x := by
    intro x hx hNotIn
    have hNone := committed_outside (s := s) (z := z) (inv := L.call.inv z) (prop := prop) (vs := vs)
      hLenI hSh (fun j hj => by rw [getElem_eq_of_list_eq hInfos hj, exp_getElem_dataLen])
      (fun j hj => (hOrigLen j hj).2) (fun j hj hWj =>
        (commitCpiCalleeWritable_slot_readback (views := vs) hM hRes hLenI hNdI hSh hDisjV hj hWj).2.1.trans
          (hUnchAd j hj hWj).2.1) hx hNotIn
    change (if _ then _ else z.mem x) = s.mem x
    rw [hMode, hNone]
    exact hAccZ x hx
  have hReadLen : ∀ (k : Nat) (hk : k < 7) (v : AccountView), vs[k]? = some v →
      cpiMetaAllowsWrite z.mem (L.call.inv z) ((L.call.inv z).infos[k]'(hLenI.symm ▸ hk)) = true →
      t.readU64 (v + ABI.accDataLenOffset) = s.readU64 (v + ABI.accDataLenOffset) := by
    intro k hk v hVk hWk
    have hkI : k < (L.call.inv z).infos.length := hLenI.symm ▸ hk
    obtain ⟨_, _, rb3, _, _⟩ :=
      commitCpiCalleeWritable_slot_readback (cs' := cs') (views := vs) hM hRes hLenI hNdI hSh hDisjV hkI hWk
    have hVsEq : vs[k]'(by change k < 7
                           exact hk) = v :=
      Option.some.inj ((List.getElem?_eq_getElem (by change k < 7
                                                     exact hk)).symm.trans hVk)
    have hDlK : ((L.call.inv z).infos[k]'hkI).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
      rw [getElem_eq_of_list_eq hInfos hkI, exp_getElem_dataLen, hVsEq]
    have hLmEq : ((L.call.inv z).infos[k]'hkI).lamportsPtr + 8 = v + ABI.accDataLenOffset := by
      have hL := (hSh k hkI).lamEq
      rw [hVsEq] at hL
      rw [hL, u64_add_assoc]
      rfl
    have hNW8 : (((L.call.inv z).infos[k]'hkI).lamportsPtr + 8).toNat + 8 < 2 ^ 64 := by
      have hm := (P.mems v (List.mem_of_getElem? hVk)).2
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
      rw [hLmEq, u64_add_toNat_noWrap (by omega), h80]
      omega
    have hCl : memReadU64 t.mem (((L.call.inv z).infos[k]'hkI).lamportsPtr + 8) =
        memReadU64 prop (((L.call.inv z).infos[k]'hkI).lamportsPtr + 8) := by
      simpa only [t, hMode] using committed_read_len (prop := prop) (List.getElem_mem hkI) hWk hNW8
    have hEq := hCl.trans (rb3.trans ((hUnchAd k hkI hWk).2.1.trans hDlK))
    exact hLmEq ▸ hEq
  exact ⟨t, hBody, hDest', hVault', hMktEq', hReadLen 5 (by decide) dest rfl (hAllowW 5 (by decide) hMW5),
    hReadLen 4 (by decide) vault rfl (hAllowW 4 (by decide) hMW4),
    hReadLen 1 (by decide) mkt rfl (hAllowW 1 (by decide) hMW1), hSpZ, hSlotZ, by simp [t, hBaseZ], hOut⟩

end Percolator.Verify.TypedRewardOpenWitnessCpi

#print axioms Percolator.Verify.TypedRewardOpenWitnessCpi.claimBody_linked_succeeds
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessCpi."
