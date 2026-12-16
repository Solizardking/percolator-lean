import Percolator.Verify.AbstractCoreCpiBaseline

/-! Commit-side diff, unchanged-slot adaptation and caller view geometry of the seven-account CPI. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto Percolator.InsuranceModule

theorem cpi7_diff_ok {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hInfoMax : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < 7 →
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset)) :
    cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes calleeId) cs.cpiBaselineSlots = true := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hBase := marshalCpiCalleeStateWith_baseline hM
  have hSLen : (cpiCalleeAccSpecs u.mem inv).length = 7 := (cpiCalleeAccSpecs_length hRes).trans hLenI
  rw [hBs (by simp [hBase.1])]
  refine cpiDirectDiffValid_refl cs'.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => by
    obtain ⟨k, hK7, rfl⟩ := cpi7_baseline_slot_mem hM hSLen (fun k => hND k) hsl
    dsimp only
    have hkI : k < inv.infos.length := hLenI.symm ▸ hK7
    have hDL := (cpi7_slot_valid hv (hSLen.symm ▸ hK7) (hND ⟨k, hK7⟩)).2.2.2.2.2.2
    have hR : ((cpiCalleeAccSpecs u.mem inv)[k]'(hSLen.symm ▸ hK7)).dataLen = (inv.infos[k]'hkI).dataLen := by
      simp [hSpecs, cpiCalleeAccSpec]
    have := UInt64.le_iff_toNat_le.mp (hInfoMax _ (List.getElem_mem hkI))
    have : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    rw [memReadU64_eq_readU64 cs', show (80 : UInt64) = ABI.accDataLenOffset from rfl, hUnch k hK7, hDL, hR]
    uomega

theorem cpi7_unch_adapt {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs cs' : SvmState}
    (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
    (hRes : resolveCpiInfos u.mem inv = some inv.infos)
    (hLenI : inv.infos.length = 7)
    (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
    (hND : ∀ k : Fin 7, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
      rw [cpiCalleeAccSpecs_length hRes, hLenI]
      exact k.2)).isDup = false)
    (hUnch : ∀ k, k < 7 →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∀ i (hi : i < inv.infos.length), cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat m)) := by
  intro i hi _
  have hv := marshalCpiCalleeState_valid_input hM
  have hiS : i < (cpiCalleeAccSpecs u.mem inv).length := (cpiCalleeAccSpecs_length hRes).symm ▸ hi
  obtain ⟨u1, u2, u3⟩ := hUnch i (hLenI ▸ hi)
  have hSpecAt : (cpiCalleeAccSpecs u.mem inv)[i]'hiS = cpiCalleeAccSpec u.mem inv (inv.infos[i]'hi) := by
    simp only [hSpecs, List.getElem_map]
  obtain ⟨_, _, _, _, hOwn, hLam, hDL⟩ := cpi7_slot_valid hv hiS (hND ⟨i, hLenI ▸ hi⟩)
  rw [hSpecAt] at hOwn hLam hDL
  refine ⟨u1.trans hLam, u2.trans hDL, fun m hm => (u3 m hm).trans (cpi7_byte_at 32 (by decide) hm ?_).symm⟩
  rw [memReadBytes_32_eq_pubkeyToBytes_mem, memReadBytes_32_eq_pubkeyToBytes_mem, memReadPubkey_eq_readPubkey cs]
  exact congrArg pubkeyToBytes hOwn.symm

theorem cpi7_callee_succeeds {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {fallback : VerifyCpiHandler}
    {cs cs' : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hProgMem : inAccMem percProg 88)
    (hHandler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s percProg) Core.dispatch fallback)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs')
    (hDiff : cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem
      (pubkeyToBytes (accKey s percProg)) cs.cpiBaselineSlots = true) :
    s.cpiHandler u.mem (call.inv u) = (0, commitCpiCalleeWritable u.mem (call.inv u) cs') := by
  rw [hHandler]
  exact calleeLinkedCpiHandler_callee_succeeds (accKey s percProg)
    (calleeEntryOfProgram Core.dispatch) fallback u.mem (call.inv u) cs cs'
    (cpi7_isProgInv hHi hProgMem wire) hPriv hM
    ((calleeEntryOfProgram_ok0_iff Core.dispatch cs cs').mpr hDisp) hDiff

theorem cpi7_views_geom {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (hLens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : ([dex, mkt, pool, destTok, mint, vault, tokProg]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hLenI : (call.inv u).infos.length = 7)
    (hInfos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr
      [dex, mkt, pool, destTok, mint, vault, tokProg]) :
    let views := [dex, mkt, pool, destTok, mint, vault, tokProg]
    (∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(by
          change j < 7
          rw [← hLenI]
          exact hj))) ∧
    (∀ (j1 j2 : Nat) (h1 : j1 < (call.inv u).infos.length) (h2 : j2 < (call.inv u).infos.length),
      j1 ≠ j2 →
      ((views[j1]'(by
          change j1 < 7
          rw [← hLenI]
          exact h1)).toNat + 88 + ((call.inv u).infos[j1]'h1).dataLen.toNat ≤
        (views[j2]'(by
            change j2 < 7
            rw [← hLenI]
            exact h2)).toNat ∨
       (views[j2]'(by
           change j2 < 7
           rw [← hLenI]
           exact h2)).toNat + 88 + ((call.inv u).infos[j2]'h2).dataLen.toNat ≤
        (views[j1]'(by
            change j1 < 7
            rw [← hLenI]
            exact h1)).toNat) ∧
      (((call.inv u).infos[j1]'h1).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j2]'h2).infoPtr.toNat ∨
       ((call.inv u).infos[j2]'h2).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j1]'h1).infoPtr.toNat)) ∧
    (∀ i (hi : i < (call.inv u).infos.length),
      ((call.inv u).infos[i]'hi).dataLen = memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) ∧
      ((call.inv u).infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN) := by
  intro views
  have hGeom := CpiCommitAuto.CpiSlotsGeom.of_expected (s := s) (p := call.infosPtr) (views := views)
    wire.infosEnd hMems (fun a ha => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hLens a ha).1)
    (fun j1 j2 h1 h2 hne => pairwise_ne_of_symm (fun _ _ h => h.symm) hSlotsDisj h1 h2 hne)
  have hLt7 : ∀ {k : Nat}, k < (call.inv u).infos.length → k < views.length := fun {k} hk =>
    show k < 7 from hLenI ▸ hk
  have hDlEq : ∀ (k : Nat) (hk : k < (call.inv u).infos.length),
      ((call.inv u).infos[k]'hk).dataLen =
        s.readU64 ((views[k]'(hLt7 hk)) + ABI.accDataLenOffset) := fun k hk => by
    rw [getElem_eq_of_eq hInfos hk]
    exact expectedCpiInfosList_getElem_dataLen s call.infosPtr views k (hInfos ▸ hk)
  have hSh : ∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (views[j]'(hLt7 hj)) := fun j hj => by
    rw [getElem_eq_of_eq hInfos hj]
    exact InfoSlotShape.ofAuto (hGeom.shape j (hInfos ▸ hj))
  refine ⟨hSh, fun j1 j2 h1 h2 hne => ?_, fun i hi => ?_⟩
  · rw [getElem_eq_of_eq hInfos h1, getElem_eq_of_eq hInfos h2]
    exact hGeom.disjoint j1 j2 (hInfos ▸ h1) (hInfos ▸ h2) hne
  · have hIn : views[i]'(hLt7 hi) ∈ views := List.getElem_mem _
    obtain ⟨hV1, hV2⟩ := hMems _ hIn
    obtain ⟨_, _, hPtr80, _, _⟩ := (hSh i hi).toAuto.ptrs
    have hEq80 : ((call.inv u).infos[i]'hi).lamportsPtr + 8 = (views[i]'(hLt7 hi)) + ABI.accDataLenOffset :=
      UInt64.toNat_inj.mp (by
        have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
        rw [hPtr80, u64_add_toNat_noWrap (by omega), h80])
    have := u64_add_toNat_noWrap (a := views[i]'(hLt7 hi)) (b := ABI.accDataLenOffset) (by uomega)
    rw [hDlEq i hi, hEq80, memReadU64_eq_readU64 u]
    exact ⟨(cpi7_above_u64 wire hHi (by uomega) (by uomega)).symm, (hLens _ hIn).2⟩

theorem pool_off_fits (kind : UInt8) :
    (poolAuthOff kind).toNat + 32 ≤ MktOff.size.toNat ∧
    (poolCashOff kind).toNat + 8 ≤ MktOff.size.toNat ∧
    (if kind == 0 then DexOff.totalInsurance else DexOff.totalBuffer).toNat + 8 ≤ DexOff.size.toNat := by
  unfold poolAuthOff poolCashOff
  split
  all_goals decide

/-- The serialized data length of a non-duplicate callee slot bounds any value read back from its header. -/
theorem cpi7_spec_len_le {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hSLen : specs.length = 7)
    (hND : ∀ k : Fin 7, (specs[k.1]'(hSLen.symm ▸ k.2)).isDup = false) (k : Nat) (hk : k < 7) (v : UInt64)
    (hEq : cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) = v) :
    v.toNat ≤ (specs[k]'(hSLen.symm ▸ hk)).dataLen.toNat :=
  ((cpi7_slot_valid hv (hSLen.symm ▸ hk) (hND ⟨k, hk⟩)).2.2.2.2.2.2.symm.trans hEq) ▸ Nat.le_refl _

/-- Data readbacks of callee slot `k` against the caller view (shared by the pool and vault premises). -/
theorem cpi7_slot_reads {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {percProg dex mkt pool destTok mint vault tokProg : AccountView} {cs : SvmState}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg], inAccMem a 88)
    (nodup : ([dex, mkt, pool, destTok, mint, vault, tokProg].map (accKey s)).Nodup)
    (lens : ∀ a ∈ [dex, mkt, pool, destTok, mint, vault, tokProg],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (wire : CpiInvokeSpec s u call percProg ix
      [(dex, 1, 0), (mkt, 1, 0), (pool, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vault, 1, 0), (tokProg, 0, 0)]
      [dex, mkt, pool, destTok, mint, vault, tokProg])
    (hM : marshalCpiCalleeState (accKey s percProg) u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo len : Ptr}
    (hVk : [dex, mkt, pool, destTok, mint, vault, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    (hLen : s.readU64 (v + ABI.accDataLenOffset) = len) :
    let ck := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k
    (∀ (off : UInt64), off.toNat + 1 ≤ len.toNat →
      cs.mem (AccountView.dataPtr ck + off) = s.mem (AccountView.dataPtr v + off)) ∧
    (∀ (off : UInt64), off.toNat + 4 ≤ len.toNat →
      cs.readU32 (AccountView.dataPtr ck + off) = s.readU32 (AccountView.dataPtr v + off)) ∧
    (∀ (off : UInt64), off.toNat + 8 ≤ len.toNat →
      cs.readU64 (AccountView.dataPtr ck + off) = s.readU64 (AccountView.dataPtr v + off)) ∧
    (∀ (off : UInt64), off.toNat + 32 ≤ len.toNat →
      readPubkey cs (AccountView.dataPtr ck + off) = readPubkey s (AccountView.dataPtr v + off)) := by
  have hNW := (lens v (List.mem_of_getElem? hVk)).1
  rw [hLen] at hNW
  exact ⟨
    fun _ hF => cpi7_data_byte wire hHi mems nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega),
    fun _ hF => cpi7_readU32_data wire hHi mems nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega),
    fun _ hF => cpi7_readU64_data wire hHi mems nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega),
    fun _ hF => cpi7_readPubkey_data wire hHi mems nodup hM k hk hVk hIk (hLen.symm ▸ hF) (by omega)⟩

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
