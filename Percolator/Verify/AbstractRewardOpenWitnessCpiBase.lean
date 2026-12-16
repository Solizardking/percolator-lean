import Percolator.Verify.AbstractRewardOpenWitnessCpiMeta

/-!
Callee slot disjointness, `CoreBaselineOk`, and header preservation (`lamports`, `dataLen`, `owner`)
for the 7-account `cpiClaimReward` CPI.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessCpiBase

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardOpenWitnessCoreSpl
open Percolator.Verify.AbstractRewardOpenWitnessCpiMarshal
open Percolator.Verify.AbstractRewardOpenWitnessCpiLift
open Percolator.Verify.AbstractRewardOpenWitnessCpiMeta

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
    have hSpOpt : (cpiCalleeAccSpecs u.mem (call.inv u))[k]? = some sp := List.mem_zipIdx_iff_getElem?.mp hMem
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
  have hCoreSlot : ∀ (k0 : Nat) (hk0Lt : k0 < 7) (hEq : k = k0)
      (hWk : cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k0 + ABI.accIsWritableOffset) ≠ 0)
      (hOwnK : accOwner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k0) = calleeId)
      (hAv : ∀ x, inSpan (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k0 + 80) 8 x →
        ¬ coreWriteFoot (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) x),
      (((cpiCalleeAccSpecs u.mem (call.inv u))[k]'hkS).isWritable != 0) = true ∧
      (memReadBytes cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 40) 32 ==
        cs.callerProgramId) = true ∧
      Avoids (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80) 8
        (coreWriteFoot (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0)
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1)) := by
    intro k0 hk0Lt hEq hWk hOwnK hAv
    subst hEq
    refine ⟨?_, ?_, hAv⟩
    · have hV := hv.slotsValid k hkS
      unfold ValidAccSlot at hV
      rw [(hND ⟨k, hk0Lt⟩).2] at hV
      rw [← hV.2.2.1]
      exact bne_iff_ne.mpr hWk
    · rw [hFields.2.2.2.1, memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey cs]
      change (pubkeyToBytes (accOwner cs _) == pubkeyToBytes calleeId) = true
      rw [hOwnK]
      exact beq_self_eq_true _
  have hNW0 := (hSlotData 0 (by decide)).2.1
  have hNW1 := (hSlotData 1 (by decide)).2.1
  rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.1, hDexLen] at hNW0
  rw [memReadU64_eq_readU64 cs, show (80 : UInt64) = ABI.accDataLenOffset from rfl, hLens.2.1, hMktLen] at hNW1
  have : DexOff.size.toNat = 136 := rfl
  have : MktOff.size.toNat = 464 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h48 : (48 : UInt64).toNat = 48 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h320 : (320 : UInt64).toNat = 320 := rfl
  have h552 : (88 + MktOff.size).toNat = 552 := by decide
  have hD0 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0) (off := 88) (by omega)
  have hD1 := dp_add (a := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1) (off := 88) (by omega)
  have h01 := hDj 0 1 (by decide) (by decide) (by decide) 224 (88 + MktOff.size) (by omega) (by omega)
  unfold spansDisjoint at h01
  refine ⟨hLo, by omega, ?_⟩
  by_cases hk0 : k = 0
  · refine .inl (hCoreSlot 0 (by decide) hk0 hW0 (hOwns.1.trans hDexOwn) ?_)
    intro x hx hw
    have h80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0 + 80).toNat =
        (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 0).toNat + 80 :=
      u64_add_toNat_noWrap (by
        have : (80 : UInt64).toNat = 80 := rfl
        omega)
    unfold inSpan at hx
    unfold coreWriteFoot inSpan at hw
    rcases hw with hw | hw
    · omega
    · rcases h01 with d | d
      all_goals omega
  · by_cases hk1 : k = 1
    · refine .inl (hCoreSlot 1 (by decide) hk1 hW1 (hOwns.2.1.trans hMktOwn) ?_)
      intro x hx hw
      have h80 : (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1 + 80).toNat =
          (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 1).toNat + 80 :=
        u64_add_toNat_noWrap (by
          have : (80 : UInt64).toNat = 80 := rfl
          omega)
      unfold inSpan at hx
      unfold coreWriteFoot inSpan at hw
      rcases hw with hw | hw
      · rcases h01 with d | d
        all_goals omega
      · omega
    · have hEqS : (88 + memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat =
          88 + (memReadU64 cs.mem (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k + 80)).toNat :=
        u64_add_toNat_noWrap (by omega)
      exact .inr ⟨hDj k 0 hk7 (by decide) hk0 _ 224 (by omega) (by omega),
        hDj k 1 hk7 (by decide) hk1 _ (88 + MktOff.size) (by omega) (by omega)⟩

theorem claim_hdr_keep {cs cs' : SvmState} {specs : List SerializedAccSpec} (hLen : specs.length = 7)
    (hStr88 : ∀ k (hk : k < 7), 88 ≤ (specs[k]'(hLen.symm ▸ hk)).stride.toNat)
    (hSpan : ∀ k (hk : k < 7) (sz : UInt64),
      sz.toNat ≤ (specs[k]'(hLen.symm ▸ hk)).stride.toNat → inAccMem (accPtr ACC_MEM_LO specs k) sz.toNat)
    (hDj : ∀ i j (hi : i < 7) (hj : j < 7), i ≠ j → ∀ (si sj : UInt64),
      si.toNat ≤ (specs[i]'(hLen.symm ▸ hi)).stride.toNat →
      sj.toNat ≤ (specs[j]'(hLen.symm ▸ hj)).stride.toNat →
      spansDisjoint (accPtr ACC_MEM_LO specs i) si (accPtr ACC_MEM_LO specs j) sj)
    (hS0 : 224 ≤ (specs[0]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hS1 : 552 ≤ (specs[1]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hS4 : 253 ≤ (specs[4]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hS5 : 253 ≤ (specs[5]'(hLen.symm ▸ (by decide))).stride.toNat)
    (hFr : MemStackOr cs cs' (fun x =>
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1) + MktOff.rewardAccrued) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.totalRewards) 8 x ∨
      inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0) + DexOff.vaultBalance) 8 x ∨
      transferBalanceWrites (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5) x)) :
    ∀ k, k < 7 →
      let sl := accPtr ACC_MEM_LO specs k
      cs'.readU64 (sl + ABI.accLamportsOffset) = cs.readU64 (sl + ABI.accLamportsOffset) ∧
      cs'.readU64 (sl + ABI.accDataLenOffset) = cs.readU64 (sl + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (sl + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (sl + ABI.accOwnerOffset + UInt64.ofNat m)) := by
  intro k hk sl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h64 : (64 : UInt64).toNat = 64 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have h88 : (88 : UInt64).toNat = 88 := rfl
  have h224 : (224 : UInt64).toNat = 224 := rfl
  have h253 : (253 : UInt64).toNat = 253 := rfl
  have h552 : (88 + MktOff.size).toNat = 552 := by decide
  have hR304 : MktOff.rewardAccrued.toNat = 304 := rfl
  have hT120 : DexOff.totalRewards.toNat = 120 := rfl
  have hV88 : DexOff.vaultBalance.toNat = 88 := rfl
  have hSlSp : inAccMem sl 88 := hSpan k hk 88 (by
    have := hStr88 k hk
    omega)
  have hSp0 := hSpan 0 (by decide) 224 (by omega)
  have hSp1 := hSpan 1 (by decide) (88 + MktOff.size) (by omega)
  have hSp4 := hSpan 4 (by decide) 253 (by omega)
  have hSp5 := hSpan 5 (by decide) 253 (by omega)
  have hD0a := dp_add (a := accPtr ACC_MEM_LO specs 0) (off := DexOff.totalRewards) (by
    have := hSp0.2
    omega)
  have hD0b := dp_add (a := accPtr ACC_MEM_LO specs 0) (off := DexOff.vaultBalance) (by
    have := hSp0.2
    omega)
  have hD1 := dp_add (a := accPtr ACC_MEM_LO specs 1) (off := MktOff.rewardAccrued) (by
    have := hSp1.2
    omega)
  have hD4 := dp_add (a := accPtr ACC_MEM_LO specs 4) (off := 64) (by
    have := hSp4.2
    omega)
  have hD5 := dp_add (a := accPtr ACC_MEM_LO specs 5) (off := 64) (by
    have := hSp5.2
    omega)
  have hAvSlot (t : Nat) (ht : t < 7) (wt : UInt64) (hWt : wt.toNat ≤ (specs[t]'(hLen.symm ▸ ht)).stride.toNat)
      {p : Ptr} {wp : UInt64} {x : Ptr} (hx1 : sl.toNat ≤ x.toNat) (hx2 : x.toNat < sl.toNat + 88)
      (hp1 : (accPtr ACC_MEM_LO specs t).toNat + 88 ≤ p.toNat)
      (hp2 : p.toNat + wp.toNat ≤ (accPtr ACC_MEM_LO specs t).toNat + wt.toNat) (hw : inSpan p wp x) : False := by
    dsimp only [sl] at hx1 hx2
    unfold inSpan at hw
    by_cases hEq : k = t
    · subst hEq
      omega
    · have hd := hDj k t hk ht hEq 88 wt (by
        have := hStr88 k hk
        omega) hWt
      unfold spansDisjoint at hd
      rcases hd with d | d
      all_goals omega
  have hByte : ∀ x : Ptr, sl.toNat ≤ x.toNat → x.toNat < sl.toNat + 88 → cs'.mem x = cs.mem x := fun x hx1 hx2 => by
    refine hFr x ?_
    rintro (hLo | hW)
    · have := hSlSp.1
      omega
    · unfold transferBalanceWrites at hW
      rcases hW with h1 | h2 | h3 | h4 | h5
      · exact hAvSlot 1 (by decide) (88 + MktOff.size) (by omega) hx1 hx2 (by omega) (by omega) h1
      · exact hAvSlot 0 (by decide) 224 (by omega) hx1 hx2 (by omega) (by omega) h2
      · exact hAvSlot 0 (by decide) 224 (by omega) hx1 hx2 (by omega) (by omega) h3
      · exact hAvSlot 4 (by decide) 253 (by omega) hx1 hx2 (by omega) (by omega) h4
      · exact hAvSlot 5 (by decide) 253 (by omega) hx1 hx2 (by omega) (by omega) h5
  have hSl2 := hSlSp.2
  have hP72 : (sl + ABI.accLamportsOffset).toNat = sl.toNat + 72 := u64_add_toNat_noWrap (by omega)
  have hP80 : (sl + ABI.accDataLenOffset).toNat = sl.toNat + 80 := u64_add_toNat_noWrap (by omega)
  have hP40 : (sl + ABI.accOwnerOffset).toNat = sl.toNat + 40 := u64_add_toNat_noWrap (by omega)
  refine ⟨readU64_eq_of_memEqRange (by omega) fun x hx => hByte x (by
      have := hx.1
      omega) (by
      have := hx.2
      omega),
    readU64_eq_of_memEqRange (by omega) fun x hx => hByte x (by
      have := hx.1
      omega) (by
      have := hx.2
      omega),
    fun m hm => hByte _ (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega) (by
      rw [u64_add_ofNat_toNat_noWrap (by omega)]
      omega)⟩

end Percolator.Verify.AbstractRewardOpenWitnessCpiBase

#print axioms Percolator.Verify.AbstractRewardOpenWitnessCpiBase.claim_baseline_ok
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessCpiBase."
