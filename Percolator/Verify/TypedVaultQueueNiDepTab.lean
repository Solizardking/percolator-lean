import Percolator.Verify.TypedVaultQueueNiDepApply
import Percolator.Verify.TypedVaultQueueNiDepCoreRun
import LeanSVM.Verify.Hygiene

/-! # Caller-Table Memory Preservation and CPI-7 Signer/Byte Helpers for Op 2 Witness -/

namespace Percolator.Verify.TypedVaultQueueNiDepTab

open LeanSVM LeanSVM.Verify LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.TxForward
open Percolator PercolatorVault Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedVaultQueueNiFixture Percolator.Verify.TypedVaultQueueNiDepPre
open Percolator.Verify.TypedVaultQueueNiDepApply Percolator.Verify.TypedVaultQueueNiDepCoreRun

def depViews : List AccountView :=
  [depPtr 4, depPtr 5, depPtr 2, depPtr 3, depPtr 6, depPtr 7, depPtr 8]

theorem depTab_ge2 {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) {x : Ptr}
    (hGe : (depPtr 2).toNat ≤ x.toNat) : table.mem x = vDepS0.mem x := by
  have hB : STACK_MEM_HI.toNat ≤ (depPtr 2).toNat ∧
      (AccountView.dataPtr (depPtr 0)).toNat + PvOff.size.toNat ≤ (depPtr 2).toNat ∧
      (AccountView.dataPtr (depPtr 1)).toNat + PvRecOff.size.toNat ≤ (depPtr 2).toNat := by
    decide +kernel
  exact hFr x (fun hBad => hBad.elim (fun hL => by omega) fun hF =>
    hF.elim (fun h1 => by unfold inSpan at h1
                          omega)
            (fun h0 => by unfold inSpan at h0
                          omega))

theorem depSlot_ge2 (k : Fin 10) (hk : 2 ≤ k.1) :
    (depPtr 2).toNat ≤ (depPtr k.1).toNat ∧ (depPtr k.1).toNat + 88 < 2 ^ 64 ∧
    (depPtr k.1).toNat + 88 + (depSpec k).dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
    (depSpec k).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
  have hAll : ∀ i : Fin 10, 2 ≤ i.1 →
      (depPtr 2).toNat ≤ (depPtr i.1).toNat ∧ (depPtr i.1).toNat + 88 < 2 ^ 64 ∧
      (depPtr i.1).toNat + 88 + (depSpec i).dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      (depSpec i).dataLen ≤ MAX_ACCOUNT_DATA_LEN := by
    decide +kernel
  exact hAll k hk

theorem depTab_key {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) (k : Fin 10) (hk : 2 ≤ k.1) :
    accKey table (depPtr k.1) = (depSpec k).key := by
  have hB := depSlot_ge2 k hk
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have hK : (AccountView.keyPtr (depPtr k.1)).toNat = (depPtr k.1).toNat + 8 :=
    u64_add_toNat_noWrap (by omega)
  exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    depTab_ge2 hFr (by unfold inSpan at hx
                       omega)).trans (depSlotInfo k).2.2.2.1

theorem depTab_owner {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) (k : Fin 10) (hk : 2 ≤ k.1) :
    accOwner table (depPtr k.1) = (depSpec k).owner := by
  have hB := depSlot_ge2 k hk
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have hO : (AccountView.ownerPtr (depPtr k.1)).toNat = (depPtr k.1).toNat + 40 :=
    u64_add_toNat_noWrap (by omega)
  exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    depTab_ge2 hFr (by unfold inSpan at hx
                       omega)).trans (depSlotInfo k).2.2.2.2.1

theorem depTab_dataLen {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) (k : Fin 10) (hk : 2 ≤ k.1) :
    table.readU64 (depPtr k.1 + ABI.accDataLenOffset) = (depSpec k).dataLen := by
  have hB := depSlot_ge2 k hk
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hL : (depPtr k.1 + ABI.accDataLenOffset).toNat = (depPtr k.1).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  exact (readU64_eq_of_memEqRange (by omega) fun x hx =>
    depTab_ge2 hFr (by unfold inSpan at hx
                       omega)).trans (depSlotInfo k).2.2.2.2.2.2

theorem depTab_u8 {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) (k : Fin 10) (hk : 2 ≤ k.1)
    (off : Nat) (hOff : off < (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size)
    (hNw : (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off).toNat = (depPtr k.1).toNat + 88 + off) :
    table.readU8 (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayRead (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off := by
  have hB := depSlot_ge2 k hk
  exact (depTab_ge2 hFr (by omega)).trans (depU8 k off hOff)

theorem depTab_u32 {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) (k : Fin 10) (hk : 2 ≤ k.1)
    (off : Nat) (hOff : off + 4 ≤ (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size)
    (hNw : (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off).toNat = (depPtr k.1).toNat + 88 + off)
    (hLt : (depPtr k.1).toNat + 88 + off + 4 ≤ 2 ^ 64) :
    table.readU32 (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayReadU32 (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off := by
  have hB := depSlot_ge2 k hk
  exact (readU32_eq_of_memEqRange (by omega) fun x hx =>
    depTab_ge2 hFr (by unfold inSpan at hx
                       omega)).trans (depU32 k off hOff)

theorem depTab_u64 {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) (k : Fin 10) (hk : 2 ≤ k.1)
    (off : Nat) (hOff : off + 8 ≤ (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size)
    (hNw : (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off).toNat = (depPtr k.1).toNat + 88 + off)
    (hLt : (depPtr k.1).toNat + 88 + off + 8 ≤ 2 ^ 64) :
    table.readU64 (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayReadU64 (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off := by
  have hB := depSlot_ge2 k hk
  exact (readU64_eq_of_memEqRange (by omega) fun x hx =>
    depTab_ge2 hFr (by unfold inSpan at hx
                       omega)).trans (depU64 k off hOff)

theorem depTab_pub {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) (k : Fin 10) (hk : 2 ≤ k.1)
    (off : Nat) (hOff : off + 32 ≤ (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data.size)
    (hNw : (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off).toNat = (depPtr k.1).toNat + 88 + off)
    (hLt : (depPtr k.1).toNat + 88 + off + 32 ≤ 2 ^ 64) :
    readPubkey table (AccountView.dataPtr (depPtr k.1) + UInt64.ofNat off) =
      byteArrayReadPubkey (vChain0.acctOrEmpty (vDepMetas[k.1]'k.2).key).data off := by
  have hB := depSlot_ge2 k hk
  exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    depTab_ge2 hFr (by unfold inSpan at hx
                       omega)).trans (depPub k off hOff)

theorem depMems : ∀ a ∈ depViews, inAccMem a 88 := by
  intro a ha
  simp only [depViews, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨by decide +kernel, by decide +kernel⟩

theorem depWins : ∀ a ∈ depViews, AccWindow a := fun a ha => AccWindow.of_inAccMem88 (depMems a ha)

theorem depNodup {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) :
    (depViews.map (accKey table)).Nodup := by
  simp only [depViews, List.map_cons, List.map_nil,
    depTab_key hFr ⟨4, by decide⟩ (by decide), depTab_key hFr ⟨5, by decide⟩ (by decide),
    depTab_key hFr ⟨2, by decide⟩ (by decide), depTab_key hFr ⟨3, by decide⟩ (by decide),
    depTab_key hFr ⟨6, by decide⟩ (by decide), depTab_key hFr ⟨7, by decide⟩ (by decide),
    depTab_key hFr ⟨8, by decide⟩ (by decide)]
  decide +kernel

theorem depLens {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) :
    ∀ a ∈ depViews,
      a.dataPtr.toNat + (table.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      table.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN := by
  intro a ha
  simp only [depViews, List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [depTab_dataLen hFr ⟨4, by decide⟩ (by decide)]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [depTab_dataLen hFr ⟨5, by decide⟩ (by decide)]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [depTab_dataLen hFr ⟨2, by decide⟩ (by decide)]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [depTab_dataLen hFr ⟨3, by decide⟩ (by decide)]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [depTab_dataLen hFr ⟨6, by decide⟩ (by decide)]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [depTab_dataLen hFr ⟨7, by decide⟩ (by decide)]
    exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [depTab_dataLen hFr ⟨8, by decide⟩ (by decide)]
    exact ⟨by decide +kernel, by decide +kernel⟩

theorem depSlotsDisj {table : SvmState} (hFr : MemStackOr vDepS0 table depFoot) :
    depViews.Pairwise fun a b =>
      a.toNat + 88 + (table.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (table.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat := by
  have hL : ∀ k : Fin 10, 2 ≤ k.1 → table.readU64 (depPtr k.1 + ABI.accDataLenOffset) = (depSpec k).dataLen :=
    fun k hk => depTab_dataLen hFr k hk
  simp only [depViews, List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, false_implies, implies_true, and_true, hL ⟨4, by decide⟩ (by decide),
    hL ⟨5, by decide⟩ (by decide), hL ⟨2, by decide⟩ (by decide), hL ⟨3, by decide⟩ (by decide),
    hL ⟨6, by decide⟩ (by decide), hL ⟨7, by decide⟩ (by decide), hL ⟨8, by decide⟩ (by decide)]
  decide +kernel

theorem cpi7_readU8_data {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (mems : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], inAccMem a 88)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs)
    (k : Nat) (hk : k < 7) {v : AccountView} {pInfo : Ptr}
    (hVk : [dex, subj, auth, destTok, mint, vaultPda, tokProg][k]? = some v)
    (hIk : (call.inv u).infos[k]? = some (expectedCpiInfo s pInfo v))
    {off : UInt64} (hFit : off.toNat < (s.readU64 (v + ABI.accDataLenOffset)).toNat)
    (hSrcNW : v.dataPtr.toNat + off.toNat < 2 ^ 64) :
    cs.mem (AccountView.dataPtr (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) k) + off) =
      s.mem (v.dataPtr + off) := by
  have wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a :=
    fun a ha => AccWindow.of_inAccMem88 (mems a ha)
  obtain ⟨hRes, hLenI, hSpecs, _, _⟩ := cpi7_resolve_positional wire hi wins nodup
  obtain ⟨_, hInfoK⟩ := List.getElem_of_getElem? hIk
  have hkLen : k < (call.inv u).infos.length := by
    rw [hLenI]
    exact hk
  have hNonDup : ((cpiCalleeAccSpecs u.mem (call.inv u))[k]'(by
      rw [cpiCalleeAccSpecs_length hRes]
      exact hkLen)).isDup = false := by
    simp only [hSpecs, List.getElem_map]
    rfl
  have h1 := marshalCpiCalleeState_data_byte hM hRes hkLen hNonDup (off := off.toNat) (by
    rw [hInfoK]
    exact hFit)
  rw [UInt64.ofNat_toNat, hInfoK] at h1
  have hW := mems v (List.mem_of_getElem? hVk)
  have hVD := dataPtr_toNat_of_lt (a := v) (by have := hW.2
                                               omega)
  have hAdd := u64_add_toNat_noWrap (a := v.dataPtr) (b := off) hSrcNW
  exact h1.trans (wire.above (v.dataPtr + off) (by have := hW.1
                                                   omega))

theorem cpi7_callee_signer2 {calleeId : Pubkey} {s u cs : SvmState} {call : CpiCallArgs} {program : AccountView}
    {ix : LeanSVM.ByteSlice} {dex subj auth destTok mint vaultPda tokProg : AccountView}
    (wire : CpiInvokeSpec s u call program ix
      [(dex, 1, 0), (subj, 1, 0), (auth, 0, 1), (destTok, 1, 0), (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
      [dex, subj, auth, destTok, mint, vaultPda, tokProg])
    (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (wins : ∀ a ∈ [dex, subj, auth, destTok, mint, vaultPda, tokProg], AccWindow a)
    (nodup : ([dex, subj, auth, destTok, mint, vaultPda, tokProg].map (accKey s)).Nodup)
    (hPriv : cpiPrivilegesValid u.mem (call.inv u) = true)
    (hM : marshalCpiCalleeState calleeId u.mem (call.inv u) = some cs) :
    SplTokenSpecs.accCallerSigner cs (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem (call.inv u)) 2) = true := by
  have hv := marshalCpiCalleeState_valid_input hM
  have hMeta := cpi7_valid_slot_meta wire hi wins nodup hPriv hM
  obtain ⟨hSLen, _, _, _, _, hStr88⟩ := cpi7_slot_str_disj hi wins nodup hM wire
  let specs := cpiCalleeAccSpecs u.mem (call.inv u)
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
  have hSlot72 (j : Nat) (hj : j < 7) :
      (accPtr ACC_MEM_LO specs j + ABI.accLamportsOffset).toNat = (accPtr ACC_MEM_LO specs j).toNat + 72 ∧
      ACC_MEM_LO.toNat ≤ (accPtr ACC_MEM_LO specs j).toNat := by
    have hj' : j < specs.length := by rw [hSLen]
                                      exact hj
    have hP : (accPtr ACC_MEM_LO specs j).toNat = ACC_MEM_LO.toNat + 8 + accOffsetNat specs j :=
      hv.accPtr_toNat (Nat.le_of_lt hj')
    have hT : accOffsetNat specs j + (specs[j]'hj').stride.toNat ≤ totalAccsBytes specs :=
      accOffsetNat_add_stride_le_total hj'
    have hS : 88 ≤ (specs[j]'hj').stride.toNat := hStr88 j hj
    have hNoW : ACC_MEM_LO.toNat + 8 + totalAccsBytes specs + 8 + (call.inv u).dataLen.toNat + 32 < 2 ^ 64 := hv.noWrap
    have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
    exact ⟨u64_add_toNat_noWrap (by omega), by omega⟩
  have hEqI (i : Nat) (hi7 : i < 7) :
      (accPtr ACC_MEM_LO specs 2 + ABI.accLamportsOffset == accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) =
        decide (i = 2) := by
    by_cases h2 : i = 2
    · subst h2
      simp
    · have hi' : i < specs.length := by rw [hSLen]
                                        exact hi7
      have h2' : 2 < specs.length := by rw [hSLen]
                                        decide
      have hDj : (accPtr ACC_MEM_LO specs i).toNat + (specs[i]'hi').stride.toNat ≤ (accPtr ACC_MEM_LO specs 2).toNat ∨
          (accPtr ACC_MEM_LO specs 2).toNat + (specs[2]'h2').stride.toNat ≤ (accPtr ACC_MEM_LO specs i).toNat :=
        hv.slots_disjoint hi' h2' h2
      have hSi : 88 ≤ (specs[i]'hi').stride.toNat := hStr88 i hi7
      have hS2 : 88 ≤ (specs[2]'h2').stride.toNat := hStr88 2 (by decide)
      have hA := hSlot72 i hi7
      have hB := hSlot72 2 (by decide)
      have hNe : accPtr ACC_MEM_LO specs 2 + ABI.accLamportsOffset ≠
          accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset := fun hEq => by
        have hN := congrArg UInt64.toNat hEq
        omega
      rw [beq_false_of_ne hNe, decide_eq_false h2]
  have hNz : accPtr ACC_MEM_LO specs 2 + ABI.accLamportsOffset ≠ 0 := fun hZ => by
    have h0 := congrArg UInt64.toNat hZ
    have hB := hSlot72 2 (by decide)
    have hLo : 0 < ACC_MEM_LO.toNat := by decide
    have hZ0 : (0 : UInt64).toNat = 0 := rfl
    omega
  have hFind : (List.range specs.length).find?
      (fun i => accPtr ACC_MEM_LO specs 2 + ABI.accLamportsOffset ==
        accPtr ACC_MEM_LO specs i + ABI.accLamportsOffset) = some 2 := by
    rw [hSLen]
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.find?_cons,
      hEqI 0 (by decide), hEqI 1 (by decide), hEqI 2 (by decide)]
    rfl
  have h2L : 2 < specs.length := by
    rw [hSLen]
    decide
  have hNd2 : (specs[2]'h2L).isDup = false := (hMeta.1 ⟨2, by decide⟩).2
  have hSg2 : (specs[2]'h2L).isSigner ≠ 0 := by
    have hSv := hv.slotsValid 2 h2L
    rw [ValidAccSlot, hNd2] at hSv
    rw [← hSv.2.1]
    exact hMeta.2.2.2.2.2.2.2.2.1
  change SplTokenSpecs.accCallerSigner cs (accPtr ACC_MEM_LO specs 2) = true
  unfold SplTokenSpecs.accCallerSigner
  rw [hCsp, pinCpiCallerSlots, ite_eq_right (by simpa only [beq_iff_eq] using hNz)]
  dsimp only
  rw [hFind]
  simp only [Option.bind_some, List.getElem?_eq_getElem h2L, hNd2, Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
  exact hSg2

end Percolator.Verify.TypedVaultQueueNiDepTab

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueNiDepTab."
