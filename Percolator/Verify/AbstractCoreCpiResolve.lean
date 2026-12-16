import Percolator.Verify.AbstractCoreCpiSplBase

/-! Seven-account CPI staging: positional resolution, marshalling and slot basics. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto

/-! ### Section 4: Part 1 #82-A Insurance/Buffer CPI Discharge (Ref #101): `CalleeOk` and `PayContract`

Part 2 (`AbstractVaultCpiDischarge`) discharges #82-B (`CoreVaultWithdrawPaymentContract`)
and adds concrete positive-payout insurance, buffer, and vault regression witnesses. -/

abbrev cpi7E (dex subj auth destTok mint vaultPda tokProg : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]

abbrev cpi7V (dex subj auth destTok mint vaultPda tokProg : AccountView) : List AccountView :=
  [dex, subj, auth, destTok, mint, vaultPda, tokProg]

theorem expectedCpiInfosList_getElem_dataLen (s : SvmState) (p : Ptr) (views : List AccountView)
    (k : Nat) (hk : k < (expectedCpiInfosList s p views).length) :
    ((expectedCpiInfosList s p views)[k]'hk).dataLen =
      s.readU64 ((views[k]'(by
        rw [← CpiCommitAuto.expectedCpiInfosList_length s p views]
        exact hk)) + ABI.accDataLenOffset) := by
  induction views generalizing p k with
  | nil => simp [expectedCpiInfosList] at hk
  | cons a rest ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih (p + 56) k' (by simpa [expectedCpiInfosList] using hk)

theorem expectedCpiInfosList_mem_dataLen {s : SvmState} {p : Ptr} {views : List AccountView}
    {info : CpiAccountInfo} (h : info ∈ expectedCpiInfosList s p views) :
    ∃ a ∈ views, info.dataLen = s.readU64 (a + ABI.accDataLenOffset) := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp h
  have hkV : k < views.length := (CpiCommitAuto.expectedCpiInfosList_length s p views) ▸ hk
  exact ⟨views[k]'hkV, List.getElem_mem hkV, expectedCpiInfosList_getElem_dataLen s p views k hk⟩

section above
variable {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {entries : List MetaEntry} {views : List AccountView}
    (wire : CpiInvokeSpec s u call program ix entries views) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
include wire hi

private theorem cpi7_above_pubkey
    {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hnw : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey u p = readPubkey s p :=
  readPubkey_eq_of_memEqRange hnw fun x hx => wire.above x (Nat.le_trans hi (Nat.le_trans hp hx.1))

theorem cpi7_above_u64
    {p : Ptr} (hp : STACK_MEM_HI.toNat ≤ p.toNat) (hnw : p.toNat + 8 ≤ 2 ^ 64) :
    u.readU64 p = s.readU64 p :=
  readU64_eq_of_memEqRange hnw fun x hx => wire.above x (Nat.le_trans hi (Nat.le_trans hp hx.1))

theorem cpi7_above_accKey
    {a : AccountView} (wa : AccWindow a) : accKey u a = accKey s a := by
  obtain ⟨_, _⟩ := wa
  have : (AccountView.keyPtr a).toNat = a.toNat + 8 := u64_add_toNat_noWrap (by uomega)
  exact cpi7_above_pubkey wire hi (by uomega) (by uomega)

theorem cpi7_above_accOwner
    {a : AccountView} (wa : AccWindow a) : accOwner u a = accOwner s a := by
  obtain ⟨_, _⟩ := wa
  have : (AccountView.ownerPtr a).toNat = a.toNat + 40 := u64_add_toNat_noWrap (by uomega)
  exact cpi7_above_pubkey wire hi (by uomega) (by uomega)

private theorem expectedCpiInfosList_map_key :
    ∀ (p : Ptr) (vs : List AccountView), (∀ a ∈ vs, AccWindow a) →
      (expectedCpiInfosList s p vs).map (cpiInfoKey u.mem) = vs.map (accKey s)
  | _, [], _ => rfl
  | p, a :: rest, wins =>
    congr (congrArg List.cons ((memReadPubkey_eq_readPubkey u _).trans
      (cpi7_above_accKey wire hi (wins a List.mem_cons_self))))
      (expectedCpiInfosList_map_key (p + 56) rest fun b hb => wins b (List.mem_cons_of_mem _ hb))

private theorem expectedCpiMetasList_map_key :
    ∀ (es : List MetaEntry), (∀ a ∈ es.map (·.1), AccWindow a) →
      (expectedCpiMetasList es).map (cpiMetaKey u.mem) = es.map (fun e => accKey s e.1)
  | [], _ => rfl
  | (a, _, _) :: rest, wins =>
    congr (congrArg List.cons ((memReadPubkey_eq_readPubkey u _).trans
      (cpi7_above_accKey wire hi (wins a List.mem_cons_self))))
      (expectedCpiMetasList_map_key rest fun b hb => wins b (List.mem_cons_of_mem _ hb))

end above

theorem cpi7_isProgInv {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg : AccountView} {entries : List MetaEntry} {views : List AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (hProgMem : inAccMem percProg 88)
    (wire : CpiInvokeSpec s u call percProg ix entries views) :
    isProgInv (accKey s percProg) u.mem (call.inv u) :=
  (isProgInv_iff_readPubkey (accKey s percProg) u (call.inv u)).mpr
    (wire.programPtr ▸ cpi7_above_accKey wire hHi (AccWindow.of_inAccMem88 hProgMem))

theorem cpi7_resolve_positional {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup) :
    let inv := call.inv u
    resolveCpiInfos u.mem inv = some inv.infos ∧
    inv.infos.length = 7 ∧
    cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) ∧
    (inv.infos.map (cpiInfoKey u.mem)).Nodup ∧
    inv.infos = expectedCpiInfosList s call.infosPtr [dex, subj, auth, destTok, mint, vaultPda, tokProg] := by
  intro inv
  have hMapI : inv.infos.map (cpiInfoKey u.mem) =
      [dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s) :=
    wire.infos ▸ expectedCpiInfosList_map_key wire hi call.infosPtr _ wins
  have hNdI : (inv.infos.map (cpiInfoKey u.mem)).Nodup := hMapI ▸ nodup
  have hMapM : (decodeCpiMetas u.mem inv.metasPtr inv.metasLen.toNat).map (cpiMetaKey u.mem) =
      inv.infos.map (cpiInfoKey u.mem) := by
    rw [wire.metas, hMapI]
    exact expectedCpiMetasList_map_key wire hi _ wins
  have hRes : resolveCpiInfos u.mem inv = some inv.infos := by
    simpa only [resolveCpiInfos, hMapM] using cpi_resolveKeys_positional_of_nodup (cpiInfoKey u.mem) inv.infos hNdI
  have hSpecs : cpiCalleeAccSpecs u.mem inv = inv.infos.map (cpiCalleeAccSpec u.mem inv) := by
    simpa only [cpiCalleeAccSpecs, hRes] using cpiCalleeAccSpecsOf_eq_map_of_nodup u.mem inv inv.infos hNdI
  exact ⟨hRes, wire.infos ▸ rfl, hSpecs, hNdI, wire.infos⟩

theorem cpi7_marshal_some {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hLenMax : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg],
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hIx9 : ix.len = 9) (calleeId : Pubkey) :
    ∃ cs, marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs := by
  obtain ⟨hRes, hLenI, hSpecs, -, hInfos⟩ := cpi7_resolve_positional wire hi wins nodup
  have hInfoMax : ∀ info ∈ (call.inv u).infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hMem => by
    obtain ⟨a, ha, hEq⟩ := expectedCpiInfosList_mem_dataLen (hInfos ▸ hMem)
    exact hEq ▸ hLenMax a ha
  obtain ⟨hTotLe, hDataSmall⟩ := totalAccsBytes_map_le (mem := u.mem) (inv := call.inv u) (call.inv u).infos hInfoMax
  have hBnd : CpiCalleeMarshalBounds u.mem (call.inv u) := by
    simp only [CpiCalleeMarshalBounds, hRes, hLenI, hSpecs]
    have hDl : (call.inv u).dataLen.toNat = 9 := by simp [wire.dataLen, hIx9]
    exact ⟨by omega, hDataSmall, by uomega⟩
  unfold marshalCpiCalleeState marshalCpiCalleeStateWith
  rw [(cpiCalleeMarshalBoundsBool_eq_true_iff u.mem (call.inv u)).mpr hBnd]
  exact ⟨_, rfl⟩

theorem expectedInfos_get {s : SvmState} {p : Ptr}
    {dex subj auth destTok mint vaultPda tokProg : AccountView} :
    let infos := expectedCpiInfosList s p [dex, subj, auth, destTok, mint, vaultPda, tokProg]
    infos[0]? = some (expectedCpiInfo s p dex) ∧
    infos[1]? = some (expectedCpiInfo s (p + 56) subj) ∧
    infos[2]? = some (expectedCpiInfo s (p + 56 + 56) auth) ∧
    infos[3]? = some (expectedCpiInfo s (p + 56 + 56 + 56) destTok) ∧
    infos[4]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56) mint) ∧
    infos[5]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56 + 56) vaultPda) ∧
    infos[6]? = some (expectedCpiInfo s (p + 56 + 56 + 56 + 56 + 56 + 56) tokProg) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cpi7_slot_info_basics {s u : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      (cpi7E dex subj auth destTok mint vaultPda tokProg)
      (cpi7V dex subj auth destTok mint vaultPda tokProg))
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ cpi7V dex subj auth destTok mint vaultPda tokProg, inAccMem a 88)
    (nodup : ((cpi7V dex subj auth destTok mint vaultPda tokProg).map (accKey s)).Nodup)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : (cpi7V dex subj auth destTok mint vaultPda tokProg)[k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v)) :
    ∃ (hRes : resolveCpiInfos u.mem (call.inv u) = some (call.inv u).infos)
      (hkLen : k < (call.inv u).infos.length),
      ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by
        rw [cpiCalleeAccSpecs_length hRes]
        exact hkLen)).isDup = false ∧
      ((call.inv u).infos[k]'hkLen).dataLen = s.readU64 (v + ABI.accDataLenOffset) ∧
      ((call.inv u).infos[k]'hkLen).dataPtr = v.dataPtr ∧
      STACK_MEM_HI.toNat ≤ v.dataPtr.toNat := by
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi
    (fun a ha => AccWindow.of_inAccMem88 (mems a ha)) nodup
  obtain ⟨_, hInfoK⟩ := List.getElem_of_getElem? hIk
  have hkLen : k < (call.inv u).infos.length := hLenI.symm ▸ hk
  obtain ⟨_, hW2⟩ := mems v (List.mem_of_getElem? hVk)
  have := dataPtr_toNat_of_lt (a := v) hW2
  exact ⟨hRes, hkLen, by simp [hSpecs, cpiCalleeAccSpec], by simp [hInfoK, expectedCpiInfo],
    by simp [hInfoK, expectedCpiInfo], by omega⟩

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
