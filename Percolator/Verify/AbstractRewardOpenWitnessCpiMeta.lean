import Percolator.Verify.AbstractRewardOpenWitnessCpiLift

/-!
Callee slot metadata and writable/signer privilege propagation across `marshalCpiCalleeState`
for the 7-account `cpiClaimReward` CPI.
-/

namespace Percolator.Verify.AbstractRewardOpenWitnessCpiMeta

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractRewardFullTrace
open Percolator.Verify.AbstractRewardOpenWitnessCpiMarshal
open Percolator.Verify.AbstractRewardOpenWitnessCpiLift

private theorem getInfoAt {s u : SvmState} {call : CpiCallArgs} {vs : List AccountView}
    (hInfos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr vs)
    {k : Nat} {v : AccountView} {pI : Ptr}
    (hEq : (expectedCpiInfosList s call.infosPtr vs)[k]? = some (expectedCpiInfo s pI v)) :
    (call.inv u).infos[k]? = some (expectedCpiInfo s pI v) :=
  hInfos.symm ▸ hEq

private theorem getMetaAt {u : SvmState} {call : CpiCallArgs} {es : List MetaEntry}
    (hMetas : decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat =
      expectedCpiMetasList es)
    {k : Nat} {v : AccountView} {w sg : UInt8}
    (hEq : (expectedCpiMetasList es)[k]? = some (expectedCpiMeta v w sg)) :
    (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? =
      some (expectedCpiMeta v w sg) :=
  hMetas.symm ▸ hEq

theorem claim_slot_meta {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {prog : AccountView}
    {ix : LeanSVM.ByteSlice} {dex mkt auth mint vault dest tok : AccountView}
    (wire : CpiInvokeSpec s u call prog ix (claimEntries dex mkt auth mint vault dest tok)
      [dex, mkt, auth, mint, vault, dest, tok])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], AccWindow a)
    (nodup : ([dex, mkt, auth, mint, vault, dest, tok].map (accKey s)).Nodup)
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
        rw [cpiCalleeAccSpecs_length (claim_resolve wire hi wins nodup).1,
          (claim_resolve wire hi wins nodup).2.1]
        exact k.2)).isDup = false) ∧
    (accKey cs c0 = accKey s dex ∧ accKey cs c1 = accKey s mkt ∧ accKey cs c2 = accKey s auth ∧
     accKey cs c3 = accKey s mint ∧ accKey cs c4 = accKey s vault ∧ accKey cs c5 = accKey s dest ∧
     accKey cs c6 = accKey s tok) ∧
    (accOwner cs c0 = accOwner s dex ∧ accOwner cs c1 = accOwner s mkt ∧
     accOwner cs c3 = accOwner s mint ∧ accOwner cs c4 = accOwner s vault ∧
     accOwner cs c5 = accOwner s dest) ∧
    (cs.readU64 (c0 + ABI.accDataLenOffset) = s.readU64 (dex + ABI.accDataLenOffset) ∧
     cs.readU64 (c1 + ABI.accDataLenOffset) = s.readU64 (mkt + ABI.accDataLenOffset) ∧
     cs.readU64 (c3 + ABI.accDataLenOffset) = s.readU64 (mint + ABI.accDataLenOffset) ∧
     cs.readU64 (c4 + ABI.accDataLenOffset) = s.readU64 (vault + ABI.accDataLenOffset) ∧
     cs.readU64 (c5 + ABI.accDataLenOffset) = s.readU64 (dest + ABI.accDataLenOffset)) ∧
    cs.mem (c0 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c1 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c4 + ABI.accIsWritableOffset) ≠ 0 ∧ cs.mem (c5 + ABI.accIsWritableOffset) ≠ 0 ∧
    cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 ∧
    SplTokenSpecs.accCallerWritable cs c4 = true ∧ SplTokenSpecs.accCallerWritable cs c5 = true ∧
    (∀ k : Fin 7, CallerAccount cs (accPtr ACC_MEM_LO specs k.1)) := by
  intro specs c0 c1 c2 c3 c4 c5 c6
  have hv := marshalCpiCalleeState_valid_input hM
  obtain ⟨hRes, hLenI, hSpecs, _, hInfos⟩ := claim_resolve wire hi wins nodup
  have hSLen : specs.length = 7 := by
    change (cpiCalleeAccSpecs u.mem (call.inv u)).length = 7
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
  have hND : ∀ k : Fin 7, (specs[k.1]'(hSLen.symm ▸ k.2)).isDup = false := fun k => by
    change ((cpiCalleeAccSpecs u.mem (call.inv u))[k.1]'_).isDup = false
    simp only [hSpecs, List.getElem_map]
    rfl
  have hSl : ∀ k (hk : k < 7),
      let sp := specs[k]'(hSLen.symm ▸ hk)
      cs.mem (accPtr ACC_MEM_LO specs k) = ABI.nonDupMarker ∧
      cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsSignerOffset) = sp.isSigner ∧
      cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) = sp.isWritable ∧
      accKey cs (accPtr ACC_MEM_LO specs k) = sp.key ∧
      accOwner cs (accPtr ACC_MEM_LO specs k) = sp.owner ∧
      cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = sp.dataLen := fun k hk => by
    have hV := hv.slotsValid k (hSLen.symm ▸ hk)
    unfold ValidAccSlot at hV
    rw [hND ⟨k, hk⟩] at hV
    simp only [Bool.false_eq_true, ↓reduceIte] at hV
    exact ⟨hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1⟩
  have hFlds : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pI : Ptr),
      AccWindow v → (call.inv u).infos[k]? = some (expectedCpiInfo s pI v) →
      accKey cs (accPtr ACC_MEM_LO specs k) = accKey s v ∧
      accOwner cs (accPtr ACC_MEM_LO specs k) = accOwner s v ∧
      cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = s.readU64 (v + ABI.accDataLenOffset) := by
    intro k hk v pI hW hIk
    have hV1 := hW.1
    have hV2 := hW.2
    have hK := hSl k hk
    have hIE := Option.some.inj ((List.getElem?_eq_getElem (hLenI.symm ▸ hk)).symm.trans hIk)
    have hK8 : v.keyPtr.toNat = v.toNat + 8 := u64_add_toNat_noWrap (by
      have : ABI.accKeyOffset.toNat = 8 := rfl
      omega)
    have hO40 : v.ownerPtr.toNat = v.toNat + 40 := u64_add_toNat_noWrap (by
      have : ABI.accOwnerOffset.toNat = 40 := rfl
      omega)
    have hKeyEq : (specs[k]'(hSLen.symm ▸ hk)).key = accKey s v := by
      simp only [specs, hSpecs, List.getElem_map, cpiCalleeAccSpec, hIE, expectedCpiInfo]
      exact (memReadPubkey_eq_readPubkey u _).trans (claim_above_pk wire hi (by omega) (by omega))
    have hOwnEq : (specs[k]'(hSLen.symm ▸ hk)).owner = accOwner s v := by
      simp only [specs, hSpecs, List.getElem_map, cpiCalleeAccSpec, hIE, expectedCpiInfo]
      exact (memReadPubkey_eq_readPubkey u _).trans (claim_above_pk wire hi (by omega) (by omega))
    have hDlEq : (specs[k]'(hSLen.symm ▸ hk)).dataLen = s.readU64 (v + ABI.accDataLenOffset) := by
      simp only [specs, hSpecs, List.getElem_map, cpiCalleeAccSpec, hIE, expectedCpiInfo]
    exact ⟨hK.2.2.2.1.trans hKeyEq, hK.2.2.2.2.1.trans hOwnEq, hK.2.2.2.2.2.trans hDlEq⟩
  have hMetasLen : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 := by
    rw [wire.metas]
    rfl
  obtain ⟨_, _, _, hMLZ, resP, hResP, hChk⟩ := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hPriv
  have hResEq : resP = (call.inv u).infos := Option.some.inj (hResP.symm.trans hRes)
  subst hResEq
  have hMLne : (call.inv u).metasLen ≠ 0 := fun h0 => by
    have : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 0 := by
      rw [h0]
      rfl
    omega
  have hMPne := hMLZ hMLne
  have hWrAt : ∀ (k : Nat) (hk : k < 7) (v : AccountView) (pI : Ptr),
      (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? =
        some (expectedCpiMeta v 1 0) →
      (call.inv u).infos[k]? = some (expectedCpiInfo s pI v) →
      cs.mem (accPtr ACC_MEM_LO specs k + ABI.accIsWritableOffset) ≠ 0 ∧
      SplTokenSpecs.accCallerWritable cs (accPtr ACC_MEM_LO specs k) = true := fun k hk v pI hMk hIk => by
    have hkI : k < (call.inv u).infos.length := hLenI.symm ▸ hk
    obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hMk
    obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hIk
    have hc := (hChk k (hMetasLen.symm ▸ hk) hkI).1
    rw [hmEl] at hc
    have hCw : (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 = true := by
      simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
      exact hc.resolve_left (by decide)
    have hCalW : cpiCalleeIsWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) = true := by
      unfold cpiCalleeIsWritable
      have hNeg : (!(cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[k]'hkI)).2 ||
          (call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
        simp [hCw, hMLne, hMPne]
      have hEq32 : memEq32 u.mem ((call.inv u).infos[k]'hkI).keyPtr (expectedCpiMeta v 1 0).pubkeyPtr = true := by
        rw [hiEl]
        exact (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk,
        show (expectedCpiMeta v 1 0).isWritable = true from rfl, hEq32]
      rfl
    have hAllow := cpiMetaAllowsWrite_of_calleeWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) hCalW
    have hW1 : (specs[k]'(hSLen.symm ▸ hk)).isWritable = 1 := by
      simp only [specs, hSpecs, List.getElem_map, cpiCalleeAccSpec, hAllow]
      rfl
    have hMemW := (hSl k hk).2.2.1.trans hW1
    obtain ⟨_, _, hPr⟩ := claim_slot_priv hM hRes hLenI hSpecs k hk
    refine ⟨by
      rw [hMemW]
      decide, ?_⟩
    unfold SplTokenSpecs.accCallerWritable
    rw [hPr, hW1]
    rfl
  have hSg2 : cs.mem (c2 + ABI.accIsSignerOffset) ≠ 0 := by
    have hkI : 2 < (call.inv u).infos.length := hLenI.symm ▸ (by decide)
    have hMk2 := getMetaAt wire.metas (k := 2) (v := auth) (w := 0) (sg := 1) rfl
    have hIk2 := getInfoAt hInfos (k := 2) (v := auth) (pI := call.infosPtr + 56 + 56) rfl
    obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hMk2
    obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hIk2
    have hc := (hChk 2 (hMetasLen.symm ▸ (by decide)) hkI).2
    rw [hmEl] at hc
    have hAuth : ((cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem ((call.inv u).infos[2]'hkI)).1 ||
        cpiSignedBySeeds u.mem (call.inv u).callerProgramId ((call.inv u).infos[2]'hkI).keyPtr
          (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
      simp only [expectedCpiMeta, Bool.or_eq_true, Bool.not_eq_true'] at hc
      rcases hc with (hF | h1) | h2
      · exact absurd hF (by decide)
      · simp [h1]
      · simp [h2]
    have hCalS : cpiCalleeIsSigner u.mem (call.inv u) 2 ((call.inv u).infos[2]'hkI) = true := by
      unfold cpiCalleeIsSigner
      have hNeg : ((call.inv u).metasLen == 0 || (call.inv u).metasPtr == 0) = false := by
        simp [hMLne, hMPne]
      have hEq32 : memEq32 u.mem ((call.inv u).infos[2]'hkI).keyPtr (expectedCpiMeta auth 0 1).pubkeyPtr = true := by
        rw [hiEl]
        exact (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
      simp only [hNeg, Bool.false_eq_true, ↓reduceIte, hMk2,
        show (expectedCpiMeta auth 0 1).isSigner = true from rfl, hEq32, hAuth, Bool.and_self]
    have hAllow := cpiCalleeIsSigner_implies_cpiMetaAllowsSign u.mem (call.inv u) 2 ((call.inv u).infos[2]'hkI) hCalS
    have hS1 : (specs[2]'(hSLen.symm ▸ (by decide))).isSigner = 1 := by
      simp only [specs, hSpecs, List.getElem_map, cpiCalleeAccSpec, hAllow]
      rfl
    rw [(hSl 2 (by decide)).2.1, hS1]
    decide
  have f0 := hFlds 0 (by decide) dex call.infosPtr (wins dex (by simp)) (getInfoAt hInfos rfl)
  have f1 := hFlds 1 (by decide) mkt (call.infosPtr + 56) (wins mkt (by simp)) (getInfoAt hInfos rfl)
  have f2 := hFlds 2 (by decide) auth (call.infosPtr + 56 + 56) (wins auth (by simp)) (getInfoAt hInfos rfl)
  have f3 := hFlds 3 (by decide) mint (call.infosPtr + 56 + 56 + 56) (wins mint (by simp)) (getInfoAt hInfos rfl)
  have f4 := hFlds 4 (by decide) vault (call.infosPtr + 56 + 56 + 56 + 56) (wins vault (by simp)) (getInfoAt hInfos rfl)
  have f5 := hFlds 5 (by decide) dest (call.infosPtr + 56 + 56 + 56 + 56 + 56)
    (wins dest (by simp)) (getInfoAt hInfos rfl)
  have f6 := hFlds 6 (by decide) tok (call.infosPtr + 56 + 56 + 56 + 56 + 56 + 56)
    (wins tok (by simp)) (getInfoAt hInfos rfl)
  have w0 := hWrAt 0 (by decide) dex call.infosPtr (getMetaAt wire.metas rfl) (getInfoAt hInfos rfl)
  have w1 := hWrAt 1 (by decide) mkt (call.infosPtr + 56) (getMetaAt wire.metas rfl) (getInfoAt hInfos rfl)
  have w4 := hWrAt 4 (by decide) vault (call.infosPtr + 56 + 56 + 56 + 56)
    (getMetaAt wire.metas rfl) (getInfoAt hInfos rfl)
  have w5 := hWrAt 5 (by decide) dest (call.infosPtr + 56 + 56 + 56 + 56 + 56)
    (getMetaAt wire.metas rfl) (getInfoAt hInfos rfl)
  have hCA : ∀ k : Fin 7, CallerAccount cs (accPtr ACC_MEM_LO specs k.1) := fun k => by
    obtain ⟨hLo, hNW, hPr⟩ := claim_slot_priv hM hRes hLenI hSpecs k.1 k.2
    refine ⟨hLo, hNW, ?_⟩
    dsimp only [specs]
    simp [hPr]
  exact ⟨fun k => ⟨(hSl k.1 k.2).1, hND k⟩, ⟨f0.1, f1.1, f2.1, f3.1, f4.1, f5.1, f6.1⟩,
    ⟨f0.2.1, f1.2.1, f3.2.1, f4.2.1, f5.2.1⟩, ⟨f0.2.2, f1.2.2, f3.2.2, f4.2.2, f5.2.2⟩,
    w0.1, w1.1, w4.1, w5.1, hSg2, w4.2, w5.2, hCA⟩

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
        exact hk)).stride.toNat → inAccMem (accPtr ACC_MEM_LO specs k) sz.toNat) ∧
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
        exact hk)).dataLen.toNat ≤ (specs[k]'(by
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

end Percolator.Verify.AbstractRewardOpenWitnessCpiMeta

#print axioms Percolator.Verify.AbstractRewardOpenWitnessCpiMeta.claim_slot_meta
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRewardOpenWitnessCpiMeta."
