import Percolator.Verify.AbstractToken2022VaultCpiSlots
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Guard
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
noncomputable def mirrorExecTransferChecked_prep
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7}
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount decimals signersPtr sA = .ok () sPost) :
    MirrorTransferPrep b src dst mint auth a signersPtr amount hCpi s0 sA sPost := by
  classical
  apply Classical.choice
  as_aux_lemma =>
    unfold mirrorExecTransferChecked at hExec
    iterate 4 replace hExec := LeanSVM.Verify.bind_loadU64_ok hExec
    rw [u64_add_0, hA0, hA1, hA2, hA3] at hExec
    obtain ⟨buf, s1, hAlloc, hExec⟩ := (bind_ok_iff ..).mp hExec
    have ⟨hBufEq, hBufHi, hs1Eq⟩ := stackAlloc_ok (n := 344) (by decide) (hASp ▸ hALo) hAlloc
    have hBuf344 : buf.toNat + 344 = a.toNat := hASp ▸ hBufHi
    have hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat := by omega
    obtain ⟨_, sD0, hD0, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sD1, hD1, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sD2, hD2, hExec⟩ := (bind_ok_iff ..).mp hExec
    rw [writeMetasList_bind4, writeInfosList_bind4] at hExec
    obtain ⟨_, sM, hM, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sI, hI, hExec⟩ := (bind_ok_iff ..).mp hExec
    obtain ⟨_, sPrep, hIx, hExec⟩ := (bind_ok_iff ..).mp hExec
    have hSys := cpi_require_rc0_elim (err := id) hExec
    obtain ⟨hNz, _, _, _, _, hSpPost, hHandPost, hCallerPost, _, _, _, _⟩ :=
      sysInvokeSignedC_ok0_elim _ _ _ _ _ _ _ hSys
    have h344Lt : (344 : UInt64) < sA.stackSp := UInt64.lt_iff_toNat_lt.mpr (by
      have : buf.toNat ≠ 0 := fun hz => hNz (UInt64.toNat_inj.mp hz)
      have : (344 : UInt64).toNat = 344 := rfl
      rw [hASp]
      omega)
    have bg : CpiInvokeAuto.CpiScratchBudget sA 344 buf :=
      ⟨⟨hASp ▸ hALo, hASp ▸ hAHi⟩, h344Lt, hBufEq.trans (by rw [hASp])⟩
    rw [hs1Eq] at hD0
    have sc0 : CpiInvokeAuto.CpiScratchFrame buf sA.stackSp sA { sA with stackSp := buf } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
    obtain ⟨sc1, br1, -⟩ := bg.step_op_u64 sc0 (k := 328) (by decide) hD0 hD1
    have hD2' : storeU8 (buf + 337) 0 decimals sD1 = .ok () sD2 := by
      simpa only [storeU8, u64_add_0, u64_add_assoc, UInt64.reduceAdd] using hD2
    obtain ⟨_, wD2⟩ := bg.storeU8_step (k := 337) (by decide) hD2'
    have br2 : CpiInvokeAuto.BytesReady sD2 (buf + 328) ([12] ++ u64ToLeBytes amount) :=
      br1.preserveSpan bg (k1 := 328) (k2 := 337) (w1 := 9) (w2 := 1) (by decide) (by decide)
        rfl (Or.inl (by decide)) wD2
    have scD2 : CpiInvokeAuto.CpiScratchFrame buf sA.stackSp sA sD2 := by
      refine sc1.stepSpan (bg.fit (k := 337) (w := 1) (by decide)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ wD2 ?_
      all_goals
        cases hD2
        rfl
    let entries : List CpiInvokeAuto.MetaEntry :=
      [(b.slotPtr src.val, 1, 0), (b.slotPtr mint.val, 0, 0), (b.slotPtr dst.val, 1, 0), (b.slotPtr auth.val, 0, 1)]
    let views := [b.slotPtr src.val, b.slotPtr mint.val, b.slotPtr dst.val, b.slotPtr auth.val]
    let L := CpiInvokeAuto.metasFirstLayout buf entries views signersPtr (if signersPtr == 0 then 0 else 1)
    have windows : ∀ acc ∈ views, CpiInvokeAuto.AccWindow acc := fun acc ha => by
      simp only [views, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl
      all_goals exact CpiInvokeAuto.AccWindow.of_inAccMem88 ((inAccMem_slot (nd _)).mono (by omega))
    have fitL : L.Fits buf sA.stackSp := by
      apply bg.fits_metasFirst
      all_goals dsimp only [entries, views, List.length_cons, List.length_nil]
      all_goals decide
    obtain ⟨wire, mPtrEq, scU, wAllMem⟩ := bg.marshal_metasFirst_within (L := L) (wAll := 328) (kM := 40)
      (kI := 104) (b.slotPtr 6) ⟨buf + 328, 10⟩ fitL scD2 windows rfl rfl rfl rfl rfl (by decide) (by decide)
      (by
        dsimp only [L, CpiInvokeAuto.metasFirstLayout, entries, List.length_cons, List.length_nil]
        decide)
      (by
        dsimp only [L, CpiInvokeAuto.metasFirstLayout, views, List.length_cons, List.length_nil]
        decide) hM hI hIx
    have hdr := CpiInvokeAuto.IxHdrReady.of_write (bg.hi0 (w := 40) (by decide)) hIx
    have signed := CpiInvokeAuto.signedCall_of_run (call := L.call) hSys
    have hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x := fun x hx =>
      scU.outside x (by
        unfold inSpanNat at hx
        rw [hASp]
        omega)
    have hStackLt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
    have hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x := fun x hx =>
      (scU.agreeAccMem (hASp ▸ hAHi) x (Nat.le_trans hStackLt hx)).trans (hAbvA x hx)
    have brPrep : CpiInvokeAuto.BytesReady sPrep (buf + 328) ([12] ++ u64ToLeBytes amount) :=
      br2.preserveSpan bg (k1 := 328) (k2 := 0) (w1 := 9) (w2 := 328) (by decide) (by decide) rfl
        (Or.inr (by decide)) (by simpa only [u64_add_0] using wAllMem)
    have hB := brPrep.2
    change memReadBytes sPrep.mem (buf + 328) (1 + 8) = 12 :: u64ToLeBytes amount at hB
    rw [memReadBytes_add] at hB
    change sPrep.mem (buf + 328) :: memReadBytes sPrep.mem (buf + 328 + 1) 8 =
      12 :: u64ToLeBytes amount at hB
    have ⟨hOp12, hBytesAmt⟩ := List.cons.inj hB
    have brU64 : CpiInvokeAuto.BytesReady sPrep (buf + 328 + 1) (u64ToLeBytes amount) :=
      ⟨by
        rw [u64_add_assoc]
        exact Nat.le_of_lt (bg.lim (k := 329) (w := 8) (by decide)), hBytesAmt⟩
    have hAmt : memReadU64 sPrep.mem (buf + 328 + 1) = amount :=
      (memReadU64_eq_readU64 sPrep _).trans brU64.to_readU64
    have hTok := b.slot_info (nd 6)
    have h6v : (6 : Fin 7).val = 6 := rfl
    rw [h6v] at hTok
    have hkp := keyPtr_toNat_of_lt (a := b.slotPtr 6) (by omega)
    have hProgKey22 : readPubkey sPrep (L.call.inv sPrep).progKeyPtr = splToken2022ProgId := by
      rw [wire.programPtr]
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hPrepAbv x (by
        unfold inSpan at hx
        omega)).trans hTok22
    have hInfoPtr : L.call.infosPtr = buf + 104 := by
      dsimp only [L, CpiInvokeAuto.metasFirstLayout, entries, List.length_cons, List.length_nil]
      rfl
    have hInvInfos : (L.call.inv sPrep).infos =
        [tcInfo sA (buf + 104) (b.slotPtr src.val), tcInfo sA (buf + 160) (b.slotPtr mint.val),
         tcInfo sA (buf + 216) (b.slotPtr dst.val), tcInfo sA (buf + 272) (b.slotPtr auth.val)] := by
      have hw := wire.infos
      rw [hInfoPtr] at hw
      change (L.call.inv sPrep).infos = expectedCpiInfosList sA (buf + 104) views at hw
      simpa only [views, expectedCpiInfosList, expectedCpiInfo, u64_add_assoc, UInt64.reduceAdd] using hw
    have hMetas := wire.metas
    simp only [L, CpiInvokeAuto.metasFirstLayout, entries, expectedCpiMetasList, expectedCpiMeta,
      show ((1 : UInt8) != 0) = true from rfl, show ((0 : UInt8) != 0) = false from rfl] at hMetas
    have hHandCall := signed.success
    rw [scU.handler, hAH, hHand0] at hHandCall
    exact ⟨⟨buf, sPrep, CpiInvokeAuto.proposal L.call sPrep, L.call.inv sPrep, rfl,
      hBufEq.trans (by rw [hASp]), hBufNW, hBuf344, hPrepOut, hPrepAbv, scU.sp,
      scU.handler.trans (hAH.trans hHand0), scU.caller.trans hAC, scU.privileges.trans hAPriv, scU.origDataLens,
      hSys, signed.privileges, hHandCall, hSpPost, hHandPost, hCallerPost,
      signed.writeback, wire.programPtr, mPtrEq, hdr.2.2.2.1, hInvInfos, hMetas, hProgKey22,
      (isProgInv_iff_readPubkey splToken2022ProgId sPrep _).mpr hProgKey22,
      wire.dataPtr ▸ hOp12, wire.dataPtr ▸ hAmt⟩⟩
private theorem alloc_store4_ptrs
    {n : UInt64} {v0 v1 v2 v3 : UInt64} {s0 t : SvmState} {k : Ptr → SolanaM Unit}
    (hAlign : (n + 7 &&& 18446744073709551608) = n) (hn : 32 ≤ n.toNat)
    (hLo : n.toNat ≤ s0.stackSp.toNat) (hHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : (do
      let a ← stackAlloc n
      storeU64 a 0 v0
      storeU64 a 8 v1
      storeU64 a 16 v2
      storeU64 a 24 v3
      k a) s0 = .ok () t) :
    ∃ a sA0, a.toNat + n.toNat = s0.stackSp.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA0.cpiHandler = s0.cpiHandler ∧ sA0.callerProgramId = s0.callerProgramId ∧
      sA0.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA0.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧ sA0.stackSp = a ∧
      (∀ x, ¬ inSpanNat a 32 x → sA0.mem x = s0.mem x) ∧
      sA0.readU64 a = v0 ∧ sA0.readU64 (a + 8) = v1 ∧
      sA0.readU64 (a + 16) = v2 ∧ sA0.readU64 (a + 24) = v3 ∧ k a sA0 = .ok () t := by
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨a, s1, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, hAHi, hs1⟩ := stackAlloc_ok (n := n) hAlign hLo hAlloc
  obtain ⟨_, s2, hW0, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s3, hW1, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, s4, hW2, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, sA0, hW3, hK⟩ := (bind_ok_iff ..).mp run
  have hsA0 : sA0 = writePubkey s1 a ⟨v0, v1, v2, v3⟩ := by
    rw [storeU64_ok_elim hW3, storeU64_ok_elim hW2, storeU64_ok_elim hW1, storeU64_ok_elim hW0, u64_add_0]
    rfl
  have hS4 := store4_u64_spec (a := a) (v0 := v0) (v1 := v1) (v2 := v2) (v3 := v3) (s := s1) (by omega)
  refine ⟨a, sA0, by omega, by omega, hsA0 ▸ hs1 ▸ rfl, hsA0 ▸ hs1 ▸ rfl, hsA0 ▸ hs1 ▸ rfl,
    hsA0 ▸ hs1 ▸ rfl, hsA0 ▸ hs1 ▸ rfl,
    fun x hx => hsA0 ▸ hs1 ▸ hS4.2.2.2.2 x hx, hsA0.symm ▸ hS4.1, hsA0.symm ▸ hS4.2.1, hsA0.symm ▸ hS4.2.2.1,
    hsA0.symm ▸ hS4.2.2.2.1, hK⟩
theorem unsigned_prep_sA
    (b : Slots c metas signers ix pid) {src dst mint auth : Fin 7}
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState}
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    ∃ a sA, a.toNat + 32 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧ sA.stackSp = a ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      mirrorExecTransferChecked (b.slotPtr 6) a amount dec 0 sA = .ok () t := by
  have h32 : (32 : UInt64).toNat = 32 := rfl
  obtain ⟨a, sA, hSpEq, hAHi, hH, hC, hP, -, hSp, hOut, r0, r1, r2, r3, hExec⟩ :=
    alloc_store4_ptrs (n := 32) (by decide) (by decide) (by omega) hSpHi run
  exact ⟨a, sA, hSpEq, by omega, hAHi, hH, hC, hP, hSp,
    stack_preserves_above_accLo (by omega) hOut, r0, r1, r2, r3, hExec⟩
theorem tcs_def (tokProg source mint dest pdaAuthority : AccountView) (amount : UInt64)
    (decimals : UInt8) (tagU32 : UInt32) (keySeedPtr : Ptr) (bump : UInt8) :
    CPI.tokenTransferCheckedSigned tokProg source mint dest pdaAuthority amount decimals tagU32 keySeedPtr bump =
      (do
        let sbuf ← stackAlloc 104
        storeU64 sbuf 0 source
        storeU64 sbuf 8 mint
        storeU64 sbuf 16 dest
        storeU64 sbuf 24 pdaAuthority
        storeU32 (sbuf + 32) 0 tagU32
        storeU8 (sbuf + 32) 4 bump
        storeU64 (sbuf + 40) 0 (sbuf + 32)
        storeU64 (sbuf + 40) 8 4
        storeU64 (sbuf + 40) 16 keySeedPtr
        storeU64 (sbuf + 40) 24 32
        storeU64 (sbuf + 40) 32 (sbuf + 32 + 4)
        storeU64 (sbuf + 40) 40 1
        storeU64 (sbuf + 88) 0 (sbuf + 40)
        storeU64 (sbuf + 88) 8 3
        mirrorExecTransferChecked tokProg sbuf amount decimals (sbuf + 88)) := rfl
/-- `pda3_stores_bind_ok` with the original-data-length table tracked alongside the caller privileges: the upstream
    lemma is run on the bare stores, whose result state is the one the continuation `k` starts from. -/
private theorem pda3_stores_lens {k : SolanaM Unit} {sbuf keySeedPtr : Ptr} {tagU32 : UInt32} {bump : UInt8}
    {s sPost : SvmState} (hNW : sbuf.toNat + 72 ≤ 2 ^ 64)
    (hOk : (do
      storeU32 sbuf 0 tagU32
      storeU8 sbuf 4 bump
      storeU64 (sbuf + 8) 0 sbuf
      storeU64 (sbuf + 8) 8 4
      storeU64 (sbuf + 8) 16 keySeedPtr
      storeU64 (sbuf + 8) 24 32
      storeU64 (sbuf + 8) 32 (sbuf + 4)
      storeU64 (sbuf + 8) 40 1
      storeU64 (sbuf + 56) 0 (sbuf + 8)
      storeU64 (sbuf + 56) 8 3
      k) s = .ok () sPost) :
    ∃ s', s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId ∧
      s'.callerSlotPrivileges = s.callerSlotPrivileges ∧ s'.callerSlotOrigDataLens = s.callerSlotOrigDataLens ∧
      Pda3BufAt s' sbuf tagU32 keySeedPtr bump ∧
      (∀ x : UInt64, ¬ inSpanNat sbuf 72 x → s'.mem x = s.mem x) ∧ k s' = .ok () sPost := by
  obtain ⟨s', hSp, hH, hC, -, -, hP, hBuf, hOut, hk⟩ := pda3_stores_bind_ok (k := pure ()) hNW rfl
  cases hk
  exact ⟨_, hSp, hH, hC, hP, rfl, hBuf, hOut, hOk⟩
theorem signed_prep_sA
    (b : Slots c metas signers ix pid) {src dst mint auth : Fin 7}
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 t : SvmState}
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    ∃ a sA, a.toNat + 104 = s0.stackSp.toNat ∧ 344 ≤ a.toNat ∧ a.toNat ≤ STACK_MEM_HI.toNat ∧
      sA.cpiHandler = s0.cpiHandler ∧ sA.callerProgramId = s0.callerProgramId ∧
      sA.callerSlotPrivileges = s0.callerSlotPrivileges ∧
      sA.callerSlotOrigDataLens = s0.callerSlotOrigDataLens ∧ sA.stackSp = a ∧
      (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x) ∧
      sA.readU64 a = b.slotPtr src.val ∧ sA.readU64 (a + 8) = b.slotPtr mint.val ∧
      sA.readU64 (a + 16) = b.slotPtr dst.val ∧ sA.readU64 (a + 24) = b.slotPtr auth.val ∧
      Pda3BufAt sA (a + 32) tagU32 keySeedPtr bump ∧
      mirrorExecTransferChecked (b.slotPtr 6) a amount dec (a + 32 + 56) sA = .ok () t := by
  have h104 : (104 : UInt64).toNat = 104 := rfl
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  rw [tcs_def] at run
  obtain ⟨a, sA0, hSpEq, hAHi, hH0, hC0, hP0, hL0, hSp0, hOut0, r0, r1, r2, r3, run⟩ :=
    alloc_store4_ptrs (n := 104) (by decide) (by decide) (by omega) hSpHi run
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  rw [show a + 40 = a + 32 + 8 from (u64_add_assoc a 32 8).symm,
    show a + 88 = a + 32 + 56 from (u64_add_assoc a 32 56).symm] at run
  obtain ⟨sA, hASp, hAH, hAC, hAPriv, hALens, hPdaBuf, hPdaOut, hExec⟩ := pda3_stores_lens (by omega) run
  have hAOut : ∀ x, ¬ inSpanNat a 104 x → sA.mem x = s0.mem x := fun x hx => by
    rw [hPdaOut x fun hin => hx (by
      unfold inSpanNat at hin ⊢
      omega), hOut0 x fun hin => hx ⟨hin.1, by
      unfold inSpanNat at hin
      omega⟩]
  have hEq0 (p : Ptr) (hp : p.toNat + 8 ≤ a.toNat + 32) : sA.readU64 p = sA0.readU64 p :=
    readU64_eq_of_memEqRange (by omega) fun x hx =>
      hPdaOut x (fun hin => by
        unfold inSpan at hx
        unfold inSpanNat at hin
        have : (8 : UInt64).toNat = 8 := rfl
        omega)
  have r8 := ptr_add (b := a) 8 8 (by omega)
  have r16 := ptr_add (b := a) 16 16 (by omega)
  have r24 := ptr_add (b := a) 24 24 (by omega)
  exact ⟨a, sA, hSpEq, by omega, hAHi, hAH.trans hH0, hAC.trans hC0, hAPriv.trans hP0, hALens.trans hL0,
    hASp.trans hSp0,
    stack_preserves_above_accLo (by omega) hAOut, (hEq0 a (by omega)).trans r0,
    (hEq0 _ (by omega)).trans r1, (hEq0 _ (by omega)).trans r2, (hEq0 _ (by omega)).trans r3, hPdaBuf, hExec⟩
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
