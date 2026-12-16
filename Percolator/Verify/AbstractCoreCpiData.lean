import Percolator.Verify.AbstractCoreCpiResolve

/-! Callee-side readback of caller account data through the seven-account CPI marshal. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto

theorem cpi7_slot_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hkS : k < specs.length)
    (hNd : (specs[k]'hkS).isDup = false) :
    let sp := specs[k]'hkS
    let p := accPtr ACC_MEM_LO specs k
    cs.mem p = ABI.nonDupMarker ∧
    cs.readU8 (p + ABI.accIsSignerOffset) = sp.isSigner ∧
    cs.readU8 (p + ABI.accIsWritableOffset) = sp.isWritable ∧
    accKey cs p = sp.key ∧ accOwner cs p = sp.owner ∧
    cs.readU64 (p + ABI.accLamportsOffset) = sp.lamports ∧
    cs.readU64 (p + ABI.accDataLenOffset) = sp.dataLen := by
  have hsp := hv.slotsValid k hkS
  unfold ValidAccSlot at hsp
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hsp
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
    hsp.2.2.2.2.2.2.2.1⟩

theorem cpi7_slot_bnd {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hkS : k < specs.length)
    (h88 : 88 ≤ (specs[k]'hkS).stride.toNat) :
    ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs k).toNat ∧
    (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hkS).stride.toNat < 2 ^ 64 ∧
    88 ≤ (specs[k]'hkS).stride.toNat := by
  have hP := hv.accPtr_toNat (Nat.le_of_lt hkS)
  have hT := accOffsetNat_add_stride_le_total hkS
  have hNW := hv.noWrap
  exact ⟨by omega, by omega, h88⟩

theorem cpi7_baseline_slot_mem {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation}
    {cs : SvmState} (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(hSLen.symm ▸ k.2)).isDup = false)
    {sl : UInt64 × Bool} (hsl : sl ∈ cs.cpiBaselineSlots) :
    ∃ (k : Nat) (hk : k < 7),
      sl = (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k,
            ((cpiCalleeAccSpecs u.mem inv)[k]'(hSLen.symm ▸ hk)).isWritable != 0) := by
  rw [(marshalCpiCalleeStateWith_baseline hM).2] at hsl
  unfold cpiBaselineSlotsOf at hsl
  rw [List.mem_filterMap] at hsl
  obtain ⟨⟨sp, k⟩, hkIn, hEqSl⟩ := hsl
  have hkLen : k < (cpiCalleeAccSpecs u.mem inv).length := by
    have := List.mem_zipIdx hkIn
    omega
  have hSpEq : sp = (cpiCalleeAccSpecs u.mem inv)[k]'hkLen := by simpa using (List.mem_zipIdx hkIn).2.2
  have hK7 : k < 7 := by omega
  have hNotDup : sp.isDup = false := hSpEq ▸ hND ⟨k, hK7⟩
  simp only [hNotDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEqSl
  exact ⟨k, hK7, hEqSl.symm.trans (by rw [hSpEq])⟩

section wire7
variable {calleeId : Pubkey} {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    {cs : SvmState}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
include wire

section readback
variable (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
include hi mems nodup hM hk hVk hIk

theorem cpi7_readU64_data
    {off : UInt64} (hFit : off.toNat + 8 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 8 ≤ 2 ^ 64) :
    cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU64 (v.dataPtr + off) := by
  obtain ⟨hRes, hkLen, hNonDup, hDataLen, hDataPtr, hVAbv⟩ :=
    cpi7_slot_info_basics wire hi mems nodup k hk hVk hIk
  have h1 := marshalCpiCalleeState_data_u64 hM hRes hkLen hNonDup
    (hoff := hDataLen.symm ▸ hFit) (hSrcNW := hDataPtr.symm ▸ hSrcNW)
  rw [UInt64.ofNat_toNat, hDataPtr, memReadU64_eq_readU64 u] at h1
  have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  exact h1.trans (cpi7_above_u64 wire hi (by omega) (by omega))

theorem cpi7_data_byte
    {off : UInt64} (hFit : off.toNat < (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat < 2 ^ 64) :
    cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.mem (v.dataPtr + off) := by
  obtain ⟨hRes, hkLen, hNonDup, hDataLen, hDataPtr, hVAbv⟩ :=
    cpi7_slot_info_basics wire hi mems nodup k hk hVk hIk
  have h1 := marshalCpiCalleeState_data_byte hM hRes hkLen hNonDup (hoff := hDataLen.symm ▸ hFit)
  rw [UInt64.ofNat_toNat, hDataPtr] at h1
  have hOffNW : (v.dataPtr + off).toNat = v.dataPtr.toNat + off.toNat := u64_add_toNat_noWrap hSrcNW
  exact h1.trans (wire.above (v.dataPtr + off) (by omega))

theorem cpi7_readPubkey_data
    {off : UInt64} (hFit : off.toNat + 32 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 32 ≤ 2 ^ 64) :
    readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      readPubkey s (v.dataPtr + off) := by
  have hw : ∀ (d : UInt64), d.toNat ≤ 24 →
      cs.readU64 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off + d) =
        s.readU64 (v.dataPtr + off + d) := fun d hd => by
    have hD : (off + d).toNat = off.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    simpa only [u64_add_assoc] using
      cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off + d) (by omega) (by omega)
  unfold readPubkey
  rw [cpi7_readU64_data wire hi mems nodup hM k hk hVk hIk (off := off) (by omega) (by omega),
    hw 8 (by decide), hw 16 (by decide), hw 24 (by decide)]

theorem cpi7_readU32_data
    {off : UInt64} (hFit : off.toNat + 4 ≤ (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat + 4 ≤ 2 ^ 64) :
    cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.readU32 (v.dataPtr + off) := by
  have hb : ∀ (d : UInt64), d.toNat ≤ 3 →
      cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off + d) =
        s.mem (v.dataPtr + off + d) := fun d hd => by
    have hD : (off + d).toNat = off.toNat + d.toNat := u64_add_toNat_noWrap (by omega)
    simpa only [u64_add_assoc] using
      cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off + d) (by omega) (by omega)
  unfold SvmState.readU32
  rw [cpi7_data_byte wire hi mems nodup hM k hk hVk hIk (off := off) (by omega) (by omega),
    hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)]

end readback

theorem cpi7_metas_check
    (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true) :
    (call.inv u).metasLen ≠ 0 ∧ (call.inv u).metasPtr ≠ 0 ∧
    (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 ∧
    ∀ (k : Nat) (hkM : k < (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length)
      (hkI : k < (call.inv u).infos.length),
      let m := (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]'hkM
      let info := (call.inv u).infos[k]'hkI
      (!m.isWritable || (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem info).2) = true ∧
      (!m.isSigner || (cpiCallerPrivileges (call.inv u).callerSlotPrivileges u.mem info).1 ||
        cpiSignedBySeeds u.mem (call.inv u).callerProgramId info.keyPtr
          (call.inv u).seedsPtr (call.inv u).seedsLen) = true := by
  obtain ⟨_, _, _, hMLZ, resP, hResP, hCheck⟩ := (cpiMetasResolveOk_eq_true_iff u.mem (call.inv u)).mp hPriv
  cases Option.some.inj (hResP.symm.trans hRes)
  have hMetasLen : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat).length = 7 := by
    simp [wire.metas, expectedCpiMetasList]
  have hMLne : (call.inv u).metasLen ≠ 0 := fun h0 => by simp [decodeCpiMetas_length, h0] at hMetasLen
  exact ⟨hMLne, hMLZ hMLne, hMetasLen, hCheck⟩

theorem cpi7_slot_allows_write
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    {k : Nat} (hk : k < 7) {v : AccountView} {pInfo : Ptr} {sg : UInt8}
    (hMk : (decodeCpiMetas u.mem (call.inv u).metasPtr (call.inv u).metasLen.toNat)[k]? = some (expectedCpiMeta v 1 sg))
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v)) :
    ∀ (hkI : k < (call.inv u).infos.length),
      cpiMetaAllowsWrite u.mem (call.inv u) ((call.inv u).infos[k]'hkI) = true := fun hkI => by
  obtain ⟨hRes, _, _, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  obtain ⟨hMLne, hMPne, hMLen, hCheck⟩ := cpi7_metas_check wire hRes hPriv
  obtain ⟨_, hmEl⟩ := List.getElem_of_getElem? hMk
  obtain ⟨_, hiEl⟩ := List.getElem_of_getElem? hIk
  have hc := (hCheck k (hMLen.symm ▸ hk) hkI).1
  simp [hmEl, expectedCpiMeta] at hc
  refine cpiMetaAllowsWrite_of_calleeWritable u.mem (call.inv u) k ((call.inv u).infos[k]'hkI) ?_
  have hEq32 : memEq32 u.mem ((call.inv u).infos[k]'hkI).keyPtr (expectedCpiMeta v 1 sg).pubkeyPtr = true :=
    hiEl.symm ▸ (memEq32_iff_memReadPubkey u.mem _ _).mpr rfl
  simp [cpiCalleeIsWritable, hc, hMLne, hMPne, hMk, hEq32, show (expectedCpiMeta v 1 sg).isWritable = true from rfl]

end wire7

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
