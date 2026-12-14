import Percolator.Verify.TypedRewardOpenWitnessMeta

/-!
Callee slot disjointness, `CoreBaselineOk`, and compiled `Core.dispatch` Op 12 discharge for
the 7-account `cpiClaimReward` CPI.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardOpenWitnessSpl
open Percolator.Verify.TypedRewardOpenWitnessCore
open Percolator.Verify.TypedRewardOpenWitnessMarshal
open Percolator.Verify.TypedRewardOpenWitnessLift
open Percolator.Verify.TypedRewardOpenWitnessMeta

theorem claim_slot_disj {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs}
    {prog : AccountView} {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], AccWindow a)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    (∀ k (hk : k < 7) (sz : UInt64),
      sz.toNat ≤ (specs[k]'(by
        rw [cpiCalleeAccSpecs_length (claim_resolve wire hi wins nodup).1,
          (claim_resolve wire hi wins nodup).2.1]
        exact hk)).stride.toNat →
      inAccMem (accPtr ACC_MEM_LO specs k) sz.toNat) ∧
    (∀ i j (hi7 : i < 7) (hj7 : j < 7), i ≠ j → ∀ (si sj : UInt64),
      si.toNat ≤ (specs[i]'(by
        rw [cpiCalleeAccSpecs_length (claim_resolve wire hi wins nodup).1,
          (claim_resolve wire hi wins nodup).2.1]
        exact hi7)).stride.toNat →
      sj.toNat ≤ (specs[j]'(by
        rw [cpiCalleeAccSpecs_length (claim_resolve wire hi wins nodup).1,
          (claim_resolve wire hi wins nodup).2.1]
        exact hj7)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO specs i) si (accPtr ACC_MEM_LO specs j) sj) ∧
    (∀ k (hk : k < 7),
      88 + ((call.inv u).infos[k]'(by
        rw [(claim_resolve wire hi wins nodup).2.1]
        exact hk)).dataLen.toNat ≤
        (specs[k]'(by
          rw [cpiCalleeAccSpecs_length (claim_resolve wire hi wins nodup).1,
            (claim_resolve wire hi wins nodup).2.1]
          exact hk)).stride.toNat) := by
  intro specs
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, -, -⟩ := claim_resolve wire hi wins nodup
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hLimLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hNoW := hv.noWrap
  refine ⟨fun k hk sz hSz => ?_, fun i j hi7 hj7 hne si sj hSi hSj => ?_, fun k hk => ?_⟩
  · have hP := hv.accPtr_toNat (Nat.le_of_lt (hSLen.symm ▸ hk))
    have hT := accOffsetNat_add_stride_le_total (hSLen.symm ▸ hk)
    dsimp only [specs] at hP hT hSz ⊢
    exact ⟨by omega, by omega⟩
  · have hD := hv.slots_disjoint (hSLen.symm ▸ hi7) (hSLen.symm ▸ hj7) hne
    unfold spansDisjoint at hD ⊢
    dsimp only [specs] at hD hSi hSj ⊢
    rcases hD with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)
  · have := claim_stride_ge88 hM hRes hSpecs (hSLen.symm ▸ hk)
    dsimp only [specs] at this ⊢
    omega

theorem claim_baseline_ok {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs}
    {prog : AccountView} {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], AccWindow a)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (hDexOwn : accOwner s dex = calleeId) (hMktOwn : accOwner s mkt = calleeId)
    (hDexLen : s.readU64 (dex + ABI.accDataLenOffset) = DexOff.size)
    (hMktLen : s.readU64 (mkt + ABI.accDataLenOffset) = MktOff.size) :
    CoreBaselineOk cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) MktOff.size := by
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, -, hInfos⟩ := claim_resolve wire hi wins nodup
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hFields := marshalCpiCalleeState_fields hM
  obtain ⟨hND, _, hOwns, hLens, hW0, hW1, _, _, _, _, _, _⟩ := claim_slot_meta wire hi wins nodup hPriv hM
  have hSLen : (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7 := by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hNoW := hv.noWrap
  have hLimLo : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hSlotData : ∀ k (hk : k < 7),
      STACK_MEM_HI.toNat ≤ (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat ∧
      (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k).toNat + 88 +
        (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat +
        MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      88 + (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat ≤
        ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(hSLen.symm ▸ hk)).stride.toNat := fun k hk => by
    have hkS := hSLen.symm ▸ hk
    have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
    have hT := accOffsetNat_add_stride_le_total hkS
    have hV := hv.slotsValid k hkS
    unfold ValidAccSlot at hV
    rw [(hND ⟨k, hk⟩).2] at hV
    simp only [Bool.false_eq_true, ↓reduceIte] at hV
    have hR80 : memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80) =
        ((call.inv u).infos[k]'(hLenI.symm ▸ hk)).dataLen := by
      rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hV.2.2.2.2.2.2.2.1]
      simp only [hSpecs, List.getElem_map, cpiCalleeAccSpec]
    have hGe := claim_stride_ge88 hM hRes hSpecs hkS
    have hMP : MAX_PERMITTED_DATA_INCREASE.toNat = ABI.maxPermittedDataIncrease.toNat := rfl
    rw [hR80]
    exact ⟨by omega, by omega, by omega⟩
  have hS0 : 224 ≤ ((cpiCalleeAccSpecs u.mem (call.inv u))[0]'(hSLen.symm ▸ (by decide))).stride.toNat := by
    have := (hSlotData 0 (by decide)).2.2
    rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.1, hDexLen] at this
    have : DexOff.size.toNat = 136 := rfl
    omega
  have hS1 : 552 ≤ ((cpiCalleeAccSpecs u.mem (call.inv u))[1]'(hSLen.symm ▸ (by decide))).stride.toNat := by
    have := (hSlotData 1 (by decide)).2.2
    rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.2.1, hMktLen] at this
    have : MktOff.size.toNat = 464 := rfl
    omega
  obtain ⟨-, hDj, -⟩ := claim_slot_disj wire hi wins nodup hM
  have hSlMem : ∀ sl ∈ cs.cpiBaselineSlots, ∃ (k : Nat) (hk7 : k < 7),
      sl = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k,
        ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(hSLen.symm ▸ hk7)).isWritable != 0) := fun sl hsl => by
    rw [hBase.2] at hsl
    obtain ⟨⟨sp, k⟩, hMem, hSlEq⟩ := List.mem_filterMap.mp hsl
    have hSpOpt : (cpiCalleeAccSpecs u.mem (call.inv u))[k]? = some sp :=
      List.mem_zipIdx_iff_getElem?.mp hMem
    obtain ⟨hkS, hSp⟩ := List.getElem?_eq_some_iff.mp hSpOpt
    have hk7 : k < 7 := hSLen ▸ hkS
    subst hSp
    simp only [(hND ⟨k, hk7⟩).2, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hSlEq
    exact ⟨k, hk7, hSlEq.symm⟩
  intro _
  have hRefl : cpiDirectDiffValid cs.mem cs.mem cs.callerProgramId cs.cpiBaselineSlots = true := by
    refine cpiDirectDiffValid_refl cs.mem cs.callerProgramId cs.cpiBaselineSlots fun sl hsl => ?_
    obtain ⟨k, hk7, rfl⟩ := hSlMem sl hsl
    dsimp only
    have := (hSlotData k hk7).2.1
    omega
  refine ⟨cs.mem, hBase.1, hRefl, fun sl hsl => ?_⟩
  obtain ⟨k, hk7, rfl⟩ := hSlMem sl hsl
  dsimp only
  have hkS : k < (cpiCalleeAccSpecs u.mem (call.inv u)).length := hSLen.symm ▸ hk7
  obtain ⟨hLo, hNW, hFit⟩ := hSlotData k hk7
  refine ⟨hLo, by omega, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    refine .inl ⟨?_, ?_, ?_⟩
    · have hW : cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + ABI.accIsWritableOffset) =
          ((cpiCalleeAccSpecs u.mem (call.inv u))[0]'hkS).isWritable := by
        have hV := hv.slotsValid 0 hkS
        unfold ValidAccSlot at hV
        rw [(hND ⟨0, by decide⟩).2] at hV
        exact hV.2.2.1
      rw [← hW]
      exact bne_iff_ne.mpr hW0
    · rw [hFields.2.2.2.1, memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey cs]
      change (pubkeyToBytes (accOwner cs _) == pubkeyToBytes calleeId) = true
      rw [hOwns.1, hDexOwn]
      exact beq_self_eq_true _
    · intro x hx hw
      have hNW0 := (hSlotData 0 (by decide)).2.1
      have hNW1 := (hSlotData 1 (by decide)).2.1
      rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.1, hDexLen] at hNW0
      rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.2.1, hMktLen] at hNW1
      have : DexOff.size.toNat = 136 := rfl
      have : MktOff.size.toNat = 464 := rfl
      have h88 : (88 : UInt64).toNat = 88 := rfl
      have hD0 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) (off := 88) (by omega)
      have hD1 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) (off := 88) (by omega)
      have h80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + 80).toNat =
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat + 80 :=
        u64_add_toNat_noWrap (by
          have : (80 : UInt64).toNat = 80 := rfl
          omega)
      have h01 := hDj 0 1 (by decide) (by decide) (by decide) 224 (88 + MktOff.size)
        (by
          have : (224 : UInt64).toNat = 224 := rfl
          omega) (by
          have : (88 + MktOff.size).toNat = 552 := by decide
          omega)
      unfold inSpan at hx
      unfold coreWriteFoot inSpan at hw
      unfold spansDisjoint at h01
      have : (8 : UInt64).toNat = 8 := rfl
      have : (224 : UInt64).toNat = 224 := rfl
      have : (320 : UInt64).toNat = 320 := rfl
      have : (88 + MktOff.size).toNat = 552 := by decide
      rcases hw with hw | hw
      · omega
      · rcases h01 with d | d
        all_goals omega
  · by_cases hk1 : k = 1
    · subst hk1
      refine .inl ⟨?_, ?_, ?_⟩
      · have hW : cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + ABI.accIsWritableOffset) =
            ((cpiCalleeAccSpecs u.mem (call.inv u))[1]'hkS).isWritable := by
          have hV := hv.slotsValid 1 hkS
          unfold ValidAccSlot at hV
          rw [(hND ⟨1, by decide⟩).2] at hV
          exact hV.2.2.1
        rw [← hW]
        exact bne_iff_ne.mpr hW1
      · rw [hFields.2.2.2.1, memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey cs]
        change (pubkeyToBytes (accOwner cs _) == pubkeyToBytes calleeId) = true
        rw [hOwns.2.1, hMktOwn]
        exact beq_self_eq_true _
      · intro x hx hw
        have hNW0 := (hSlotData 0 (by decide)).2.1
        have hNW1 := (hSlotData 1 (by decide)).2.1
        rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.1, hDexLen] at hNW0
        rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.2.1, hMktLen] at hNW1
        have : DexOff.size.toNat = 136 := rfl
        have : MktOff.size.toNat = 464 := rfl
        have h88 : (88 : UInt64).toNat = 88 := rfl
        have hD0 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) (off := 88) (by omega)
        have hD1 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) (off := 88) (by omega)
        have h80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + 80).toNat =
            (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + 80 :=
          u64_add_toNat_noWrap (by
            have : (80 : UInt64).toNat = 80 := rfl
            omega)
        have h10 := hDj 1 0 (by decide) (by decide) (by decide) (88 + MktOff.size) 224
          (by
            have : (88 + MktOff.size).toNat = 552 := by decide
            omega) (by
            have : (224 : UInt64).toNat = 224 := rfl
            omega)
        unfold inSpan at hx
        unfold coreWriteFoot inSpan at hw
        unfold spansDisjoint at h10
        have : (8 : UInt64).toNat = 8 := rfl
        have : (48 : UInt64).toNat = 48 := rfl
        have : (224 : UInt64).toNat = 224 := rfl
        have : (88 + MktOff.size).toNat = 552 := by decide
        rcases hw with hw | hw
        · rcases h10 with d | d
          all_goals omega
        · omega
    · have hEqS : (88 + memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat =
          88 + (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat :=
        u64_add_toNat_noWrap (by
          have : (88 : UInt64).toNat = 88 := rfl
          omega)
      exact .inr ⟨hDj k 0 hk7 (by decide) hk0 _ 224 (by omega) (by
          have : (224 : UInt64).toNat = 224 := rfl
          omega),
        hDj k 1 hk7 (by decide) hk1 _ (88 + MktOff.size) (by omega) (by
          have : (88 + MktOff.size).toNat = 552 := by decide
          omega)⟩

end Percolator.Verify.TypedRewardOpenWitnessBase

#print axioms Percolator.Verify.TypedRewardOpenWitnessBase.claim_baseline_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessBase."
