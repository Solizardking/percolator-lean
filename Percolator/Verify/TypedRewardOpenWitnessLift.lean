import Percolator.Verify.TypedRewardOpenWitnessMarshal

/-!
Lifts caller-side data words/pubkeys, instruction bytes, stride bounds, and caller slot
privileges across `marshalCpiCalleeState` for the 7-account `cpiClaimReward` CPI.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessLift

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardOpenWitnessSpl
open Percolator.Verify.TypedRewardOpenWitnessMarshal

theorem claim_data_pk {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], inAccMem a 88)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, mkt, auth, mint, vault, dest, tok][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 32 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hNW : v.dataPtr.toNat + off.toNat + 32 ≤ 2 ^ 64) :
    readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      readPubkey s (v.dataPtr + off) := by
  have hAt : ∀ (j : UInt64), j.toNat + 8 ≤ 32 →
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off + j) =
        s.readU64 (v.dataPtr + off + j) := fun j hj => by
    have hO : (off + j).toNat = off.toNat + j.toNat := u64_add_toNat_noWrap (by
      have := v.dataPtr.toNat_lt
      omega)
    rw [u64_add_assoc, u64_add_assoc]
    exact claim_data_u64 wire hi mems nodup hM k hk hVk hIk (off := off + j) (by omega) (by omega)
  have h0 : cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU64 (v.dataPtr + off) := by
    simpa only [UInt64.add_zero] using hAt 0 (by decide)
  unfold readPubkey
  rw [h0, hAt 8 (by decide), hAt 16 (by decide), hAt 24 (by decide)]

theorem claim_data_u32 {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], inAccMem a 88)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, mkt, auth, mint, vault, dest, tok][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat + 4 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hNW : v.dataPtr.toNat + off.toNat + 4 ≤ 2 ^ 64) :
    cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU32 (v.dataPtr + off) := by
  have hB : ∀ (j : UInt64), j.toNat < 4 →
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off + j) =
        s.mem (v.dataPtr + off + j) := fun j hj => by
    have hO : (off + j).toNat = off.toNat + j.toNat := u64_add_toNat_noWrap (by
      have := v.dataPtr.toNat_lt
      omega)
    rw [u64_add_assoc, u64_add_assoc]
    exact claim_data_byte wire hi mems nodup hM k hk hVk hIk (off := off + j) (by omega) (by omega)
  have h0 : cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.mem (v.dataPtr + off) := by
    simpa only [UInt64.add_zero] using hB 0 (by decide)
  unfold SvmState.readU32
  rw [h0, hB 1 (by decide), hB 2 (by decide), hB 3 (by decide)]

theorem claim_ix_read {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView} {amount : UInt64}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok]) (hIx9 : ix.len = 9)
    (hBytes : memReadBytes u.mem (call.inv u).dataPtr 9 = [IxOp.claimReward] ++ u64ToLeBytes amount)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.claimReward ∧
    cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = amount := by
  intro specs
  have hDl : (call.inv u).dataLen = 9 := wire.dataLen.trans hIx9
  have hDlN : (call.inv u).dataLen.toNat = 9 := hDl.symm ▸ rfl
  have hAt : ∀ j : Nat, j < 9 →
      cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + UInt64.ofNat j) =
        u.mem ((call.inv u).dataPtr + UInt64.ofNat j) := fun j hj =>
    marshalCpiCalleeState_ix_byte hM (off := j) (by omega)
  simp only [memReadBytes, List.cons_append, List.nil_append, u64ToLeBytes, List.cons.injEq,
    and_true] at hBytes
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8⟩ := hBytes
  have hAdd (p : Ptr) (a b : UInt64) : p + a + b = p + (a + b) := u64_add_assoc p a b
  simp only [hAdd, UInt64.reduceAdd] at hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  have hOp : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.claimReward := by
    have h0 := hAt 0 (by decide)
    rw [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, u64_add_0] at h0
    exact h0.trans hb0
  have hB : ∀ (a : UInt64) (j : Nat), j < 8 →
      a + 1 + UInt64.ofNat j = a + UInt64.ofNat (j + 1) := fun a j hj => by
    rw [u64_add_assoc]
    congr 1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide
  have hAmt : cs.readU64 (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = amount := by
    rw [← memReadU64_eq_readU64 cs]
    apply u64ToLeBytes_injective
    rw [← memReadBytes_8_eq_u64ToLeBytes]
    have hAt' : ∀ (j : UInt64), j.toNat < 8 →
        cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + j) =
          u.mem ((call.inv u).dataPtr + UInt64.ofNat (j.toNat + 1)) := fun j hj => by
      have h1 := hB (afterAccsPtr ACC_MEM_LO specs + 8) j.toNat hj
      rw [UInt64.ofNat_toNat] at h1
      rw [h1]
      exact hAt (j.toNat + 1) (by omega)
    have h0 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1) = amount.toUInt8 := by
      have h1 := hAt' 0 (by decide)
      rw [u64_add_0] at h1
      exact h1.trans hb1
    have hc1 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + 1) = (amount >>> 8).toUInt8 :=
      (hAt' 1 (by decide)).trans hb2
    have hc2 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + 2) = (amount >>> 16).toUInt8 :=
      (hAt' 2 (by decide)).trans hb3
    have hc3 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + 3) = (amount >>> 24).toUInt8 :=
      (hAt' 3 (by decide)).trans hb4
    have hc4 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + 4) = (amount >>> 32).toUInt8 :=
      (hAt' 4 (by decide)).trans hb5
    have hc5 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + 5) = (amount >>> 40).toUInt8 :=
      (hAt' 5 (by decide)).trans hb6
    have hc6 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + 6) = (amount >>> 48).toUInt8 :=
      (hAt' 6 (by decide)).trans hb7
    have hc7 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8 + 1 + 7) = (amount >>> 56).toUInt8 :=
      (hAt' 7 (by decide)).trans hb8
    generalize afterAccsPtr ACC_MEM_LO specs + 8 + 1 = q at h0 hc1 hc2 hc3 hc4 hc5 hc6 hc7 ⊢
    simp only [memReadBytes, u64ToLeBytes, hAdd, UInt64.reduceAdd, h0, hc1, hc2, hc3, hc4, hc5, hc6, hc7]
  exact ⟨hOp, hAmt⟩

theorem claim_stride_ge88 {calleeId : Pubkey} {u cs : SvmState} {inv : CpiInvocation}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv))
    {k : Nat} (hkS : k < (cpiCalleeAccSpecs u.mem inv).length) :
    88 + (inv.infos[k]'(by
      rw [← cpiCalleeAccSpecs_length hRes]
      exact hkS)).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat ≤
      ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride.toNat := by
  have hkI : k < inv.infos.length := by
    rw [← cpiCalleeAccSpecs_length hRes]
    exact hkS
  have hBnd := (marshalCpiCalleeState_fields hM).1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  have hSb := accStride_bounds (inv.infos[k]'hkI).dataLen (hBnd.2.1 _ (List.getElem_mem hkI))
  have hStrEq : ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride =
      ((inv.infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp only [hSpecs, List.getElem_map]
    rfl
  rw [hStrEq]
  have := hSb.1
  omega

theorem claim_slot_priv {calleeId : Pubkey} {u cs : SvmState} {inv : CpiInvocation}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos) (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv))
    (k : Nat) (hk : k < 7) :
    let specs := cpiCalleeAccSpecs u.mem inv
    let hk' : k < specs.length := by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact hk
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ 2 ^ 64 ∧
    cs.callerSlotPrivileges (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
      some ((specs[k]'hk').isSigner != 0, (specs[k]'hk').isWritable != 0) := by
  intro specs hk'
  have hv := marshalCpiCalleeState_valid_input hM
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem inv).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hNoW := hv.noWrap
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have hNonDup : (specs[k]'hk').isDup = false := by
    change ((cpiCalleeAccSpecs u.mem inv)[k]'hk').isDup = false
    simp only [hSpecs, List.getElem_map]
    rfl
  have hCsp : cs.callerSlotPrivileges = pinCpiCallerSlots fun p =>
      let idxs := List.range specs.length
      (idxs.find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
        match specs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
    split at hM
    · cases hM
      rfl
    · cases hM
  have hSlot72 : ∀ j (hj : j < specs.length),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∧
      (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'hj).stride.toNat < 2 ^ 64 ∧
      88 ≤ (specs[j]'hj).stride.toNat ∧
      (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs j).toNat + 72 := by
    intro j hj
    have hPj := hv.accPtr_toNat (Nat.le_of_lt hj)
    have hTj := accOffsetNat_add_stride_le_total hj
    have hSj := claim_stride_ge88 hM hRes hSpecs hj
    dsimp only [specs] at hPj hTj hSj ⊢
    exact ⟨by omega, by omega, by omega, u64_add_toNat_noWrap (by omega)⟩
  obtain ⟨hLoK, hNWK, hSk, hK72⟩ := hSlot72 k hk'
  have hNz : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠ 0 := fun hz => by
    have h0 := congrArg UInt64.toNat hz
    have hLo : 0 < ACC_MEM_LO.toNat := by decide
    rw [hK72] at h0
    simp only [UInt64.toNat_zero] at h0
    omega
  have hEqI : ∀ i : Nat, i < 7 →
      (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
        accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = decide (i = k) := fun i hi7 => by
    have hi' : i < specs.length := hSLen.symm ▸ hi7
    obtain ⟨_, _, hSi, hI72⟩ := hSlot72 i hi'
    by_cases hik : i = k
    · subst hik
      simp
    · have hDj := hv.slots_disjoint hi' hk' hik
      unfold spansDisjoint at hDj
      dsimp only [specs] at hDj hSk hSi hK72 hI72
      have hNe : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠
          accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset := fun he => by
        have hN := congrArg UInt64.toNat he
        dsimp only [specs] at hN
        rw [hK72, hI72] at hN
        rcases hDj with hl | hr
        all_goals omega
      rw [beq_false_of_ne hNe, decide_eq_false hik]
  have hFind : (List.range specs.length).find?
      (fun i => accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
        accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = some k := by
    rw [hSLen]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.find?]
    all_goals rw [hEqI 0 (by decide), hEqI 1 (by decide), hEqI 2 (by decide),
      hEqI 3 (by decide), hEqI 4 (by decide), hEqI 5 (by decide), hEqI 6 (by decide)]
    all_goals decide
  refine ⟨hLoK, by omega, ?_⟩
  rw [hCsp]
  unfold pinCpiCallerSlots
  rw [beq_false_of_ne hNz]
  dsimp only
  rw [hFind]
  simp only [Option.bind_some, List.getElem?_eq_getElem hk', hNonDup, Bool.false_eq_true, ↓reduceIte]

end Percolator.Verify.TypedRewardOpenWitnessLift

#print axioms Percolator.Verify.TypedRewardOpenWitnessLift.claim_slot_priv
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessLift."
