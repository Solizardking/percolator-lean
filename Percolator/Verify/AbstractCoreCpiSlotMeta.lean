import Percolator.Verify.AbstractCoreCpiData

/-! Callee slot validity and metadata for every slot of the seven-account CPI. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto

theorem cpi7_stride_ge88 {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv))
    {k : Nat} (hkS : k < (cpiCalleeAccSpecs u.mem inv).length) :
    88 + (inv.infos[k]'(cpiCalleeAccSpecs_length hRes ▸ hkS)).dataLen.toNat + ABI.maxPermittedDataIncrease.toNat ≤
      ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride.toNat := by
  have hkI : k < inv.infos.length := cpiCalleeAccSpecs_length hRes ▸ hkS
  have hBnd := (marshalCpiCalleeState_fields hM).1
  simp only [CpiCalleeMarshalBounds, hRes] at hBnd
  have := (accStride_bounds (inv.infos[k]'hkI).dataLen (hBnd.2.1 _ (List.getElem_mem hkI))).1
  have hStrEq : ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).stride =
      ((inv.infos[k]'hkI).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
    simp only [hSpecs, List.getElem_map]
    rfl
  rw [hStrEq]
  omega

private theorem cpi7_callerSlotPriv_at {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos) (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv)) (k : Nat) (hk : k < 7) :
    let specs := cpiCalleeAccSpecs u.mem inv
    let hk' : k < specs.length := (cpiCalleeAccSpecs_length hRes).trans hLenI ▸ hk
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + 88 ≤ 2 ^ 64 ∧
    cs.callerSlotPrivileges (accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset) =
      some ((specs[k]'hk').isSigner != 0, (specs[k]'hk').isWritable != 0) := by
  intro specs hk'
  have hv := marshalCpiCalleeState_valid_input hM
  have hNonDup : (specs[k]'hk').isDup = false := by simp [specs, hSpecs, cpiCalleeAccSpec]
  have hCsp : cs.callerSlotPrivileges = pinCpiCallerSlots fun p =>
      ((List.range specs.length).find? fun i => p == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset).bind fun i =>
        match specs[i]? with
        | some spec => if spec.isDup then none else some (spec.isSigner != 0, spec.isWritable != 0)
        | none => none := by
    unfold marshalCpiCalleeState marshalCpiCalleeStateWith at hM
    split at hM
    all_goals cases hM
    rfl
  have hSlot72 : ∀ j (hj : j < specs.length),
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat ∧
      (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'hj).stride.toNat < 2 ^ 64 ∧
      88 ≤ (specs[j]'hj).stride.toNat ∧
      (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat =
        (accPtr ACC_MEM_LO specs j).toNat + 72 := fun j hj => by
    obtain ⟨h1, h2, h3⟩ := cpi7_slot_bnd hv hj (by
      have := cpi7_stride_ge88 hM hRes hSpecs hj
      omega)
    dsimp only [specs] at h1 h2 h3 ⊢
    exact ⟨h1, h2, h3, u64_add_toNat_noWrap (by uomega)⟩
  obtain ⟨hLoK, hNWK, hSk, hK72⟩ := hSlot72 k hk'
  have hNz : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠ 0 := fun hz => by
    rw [hz] at hK72
    uomega
  have hFind : (List.range specs.length).find?
      (fun i => accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ==
        accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = some k :=
    find?_range_eq_some specs.length k hk' _ fun i hi' => by
      obtain ⟨_, _, hSi, hI72⟩ := hSlot72 i hi'
      by_cases hik : i = k
      · simp [hik]
      · have hDj := hv.slots_disjoint hi' hk' hik
        have hNe : accPtr ACC_MEM_LO specs k + ABI.accLamportsOffset ≠
            accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset := fun he => by
          have hNat := congrArg UInt64.toNat he
          dsimp only [specs] at hDj hSk hSi hK72 hI72 hNat
          rw [hK72, hI72] at hNat
          rcases hDj with _ | _
          all_goals omega
        rw [beq_false_of_ne hNe, decide_eq_false hik]
  refine ⟨hLoK, by omega, ?_⟩
  simp [hCsp, pinCpiCallerSlots, beq_false_of_ne hNz, hFind, hk', hNonDup]

theorem cpi7_valid_slot_meta {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    let specs := cpiCalleeAccSpecs u.mem (call.inv u)
    let c0 := accPtr ACC_MEM_LO specs 0
    let c1 := accPtr ACC_MEM_LO specs 1
    let c2 := accPtr ACC_MEM_LO specs 2
    let c3 := accPtr ACC_MEM_LO specs 3
    let c4 := accPtr ACC_MEM_LO specs 4
    let c5 := accPtr ACC_MEM_LO specs 5
    let c6 := accPtr ACC_MEM_LO specs 6
    (∀ k : Fin 7, cs.mem (accPtr ACC_MEM_LO specs k.1) = ABI.nonDupMarker ∧
      (specs[k.1]'(by
        rw [cpiCalleeAccSpecs_length (cpi7_resolve_positional wire hi wins nodup).1,
          (cpi7_resolve_positional wire hi wins nodup).2.1]
        exact k.2)).isDup = false) ∧
    (accKey cs c0 = accKey s dex ∧ accKey cs c1 = accKey s subj ∧ accKey cs c2 = accKey s auth ∧
     accKey cs c3 = accKey s destTok ∧ accKey cs c4 = accKey s mint ∧ accKey cs c5 = accKey s vaultPda ∧
     accKey cs c6 = accKey s tokProg) ∧
    (accOwner cs c0 = accOwner s dex ∧ accOwner cs c1 = accOwner s subj ∧
     accOwner cs c3 = accOwner s destTok ∧ accOwner cs c4 = accOwner s mint ∧
     accOwner cs c5 = accOwner s vaultPda) ∧
    (cs.readU64 (c0 + ABI.accDataLenOffset) = s.readU64 (dex + ABI.accDataLenOffset) ∧
     cs.readU64 (c1 + ABI.accDataLenOffset) = s.readU64 (subj + ABI.accDataLenOffset) ∧
     cs.readU64 (c3 + ABI.accDataLenOffset) = s.readU64 (destTok + ABI.accDataLenOffset) ∧
     cs.readU64 (c4 + ABI.accDataLenOffset) = s.readU64 (mint + ABI.accDataLenOffset) ∧
     cs.readU64 (c5 + ABI.accDataLenOffset) = s.readU64 (vaultPda + ABI.accDataLenOffset)) ∧
    cs.mem (c0 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c1 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c3 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c5 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 ∧
    SplTokenSpecs.accCallerWritable cs c3 = true ∧ SplTokenSpecs.accCallerWritable cs c5 = true ∧
    (∀ k : Fin 7, CallerAccount cs (accPtr ACC_MEM_LO specs k.1)) := by
  intro specs c0 c1 c2 c3 c4 c5 c6
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := cpi7_resolve_positional wire hi wins nodup
  have hSLen : specs.length = 7 := (cpiCalleeAccSpecs_length hRes).trans hLenI
  have hSpecAt : ∀ (k : Nat) (hk : k < 7),
      specs[k]'(hSLen.symm ▸ hk) = cpiCalleeAccSpec u.mem (call.inv u) ((call.inv u).infos[k]'(hLenI.symm ▸ hk)) :=
    fun k hk => by simp only [specs, hSpecs, List.getElem_map]
  have hNonDup : ∀ k : Fin 7, (specs[k.1]'(hSLen.symm ▸ k.2)).isDup = false := fun k => hSpecAt k.1 k.2 ▸ rfl
  have hSlotOk (k : Nat) (hk : k < 7) := cpi7_slot_valid hv (hSLen.symm ▸ hk) (hNonDup ⟨k, hk⟩)
  have hF : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pInfo : Ptr),
      (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v) → AccWindow v →
      accKey cs (accPtr ACC_MEM_LO specs k) = accKey s v ∧
      accOwner cs (accPtr ACC_MEM_LO specs k) = accOwner s v ∧
      cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = s.readU64 (v + ABI.accDataLenOffset) :=
    fun k hk v pInfo hIk wv => by
      obtain ⟨_, hInfo⟩ := List.getElem_of_getElem? hIk
      obtain ⟨_, _, _, hK, hO, _, hL⟩ := hSlotOk k hk
      rw [hSpecAt k hk, hInfo] at hK hO hL
      exact ⟨hK.trans ((memReadPubkey_eq_readPubkey u _).trans (cpi7_above_accKey wire hi wv)),
        hO.trans ((memReadPubkey_eq_readPubkey u _).trans (cpi7_above_accOwner wire hi wv)), hL⟩
  have hW : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pInfo : Ptr),
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? = some (expectedCpiMeta v 1 0) →
      (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v) →
      cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0 ∧
      SplTokenSpecs.accCallerWritable cs (accPtr ACC_MEM_LO specs k) = true := fun k hk v pInfo hMk hIk => by
    have hAllow := cpi7_slot_allows_write wire hi wins nodup hPriv hk hMk hIk (hLenI.symm ▸ hk)
    have hW1 : (specs[k]'(hSLen.symm ▸ hk)).isWritable = 1 := by simp [hSpecAt k hk, cpiCalleeAccSpec, hAllow]
    obtain ⟨_, _, hPrivK⟩ := cpi7_callerSlotPriv_at hM hRes hLenI hSpecs k hk
    exact ⟨by
        change cs.readU8 (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0
        rw [(hSlotOk k hk).2.2.1, hW1]
        decide, by
        unfold SplTokenSpecs.accCallerWritable
        rw [hPrivK, hW1]
        simp⟩
  have hIAll := hInfos ▸ @expectedInfos_get s call.infosPtr dex subj auth destTok mint vaultPda tokProg
  have hM2 : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[2]? =
      some (expectedCpiMeta auth 0 1) := wire.metas ▸ rfl
  have hSg2 : cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 := by
    obtain ⟨hMLne, hMPne, hMLen, hCheck⟩ := cpi7_metas_check wire hRes hPriv
    have hkI : 2 < (call.inv u).infos.length := hLenI.symm ▸ (by decide)
    obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hM2
    obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hIAll.2.2.1
    have hc := (hCheck 2 (hMLen.symm ▸ (by decide)) hkI).2
    simp [hmEl, expectedCpiMeta] at hc
    have hAllow := cpiCalleeIsSigner_implies_cpiMetaAllowsSign u.mem (call.inv u) 2 ((call.inv u).infos[2]'hkI) (by
      have hEq32 : memEq32 u.mem ((call.inv u).infos[2]'hkI).keyPtr (expectedCpiMeta auth 0 1).pubkeyPtr = true :=
        hiEl.symm ▸ (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
      simp [cpiCalleeIsSigner, hMLne, hMPne, hM2, hEq32, hc, show (expectedCpiMeta auth 0 1).isSigner = true from rfl])
    have hS1 : (specs[2]'(hSLen.symm ▸ (by decide))).isSigner = 1 := by
      simp [hSpecAt 2 (by decide), cpiCalleeAccSpec, hAllow]
    change cs.readU8 (c2 + ABI.accIsSignerOffset) ≠ 0
    rw [(hSlotOk 2 (by decide)).2.1, hS1]
    decide
  have f0 := hF 0 (by decide) dex _ hIAll.1 (wins dex (by simp))
  have f1 := hF 1 (by decide) subj _ hIAll.2.1 (wins subj (by simp))
  have f2 := hF 2 (by decide) auth _ hIAll.2.2.1 (wins auth (by simp))
  have f3 := hF 3 (by decide) destTok _ hIAll.2.2.2.1 (wins destTok (by simp))
  have f4 := hF 4 (by decide) mint _ hIAll.2.2.2.2.1 (wins mint (by simp))
  have f5 := hF 5 (by decide) vaultPda _ hIAll.2.2.2.2.2.1 (wins vaultPda (by simp))
  have f6 := hF 6 (by decide) tokProg _ hIAll.2.2.2.2.2.2 (wins tokProg (by simp))
  have w0 := hW 0 (by decide) dex _ (wire.metas ▸ rfl) hIAll.1
  have w1 := hW 1 (by decide) subj _ (wire.metas ▸ rfl) hIAll.2.1
  have w3 := hW 3 (by decide) destTok _ (wire.metas ▸ rfl) hIAll.2.2.2.1
  have w5 := hW 5 (by decide) vaultPda _ (wire.metas ▸ rfl) hIAll.2.2.2.2.2.1
  exact ⟨fun k => ⟨(hSlotOk k.1 k.2).1, hNonDup k⟩, ⟨f0.1, f1.1, f2.1, f3.1, f4.1, f5.1, f6.1⟩,
    ⟨f0.2.1, f1.2.1, f3.2.1, f4.2.1, f5.2.1⟩, ⟨f0.2.2, f1.2.2, f3.2.2, f4.2.2, f5.2.2⟩,
    w0.1, w1.1, w3.1, w5.1, hSg2, w3.2, w5.2, fun ⟨k, hk⟩ => by
      obtain ⟨hLo, hNW, hPrivK⟩ := cpi7_callerSlotPriv_at hM hRes hLenI hSpecs k hk
      exact ⟨hLo, hNW, by simp [specs, hPrivK]⟩⟩

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
