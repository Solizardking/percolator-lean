/-
  Percolator.Verify.AbstractOpenOwnerInitDex — `initDex` CPI isolation and
  payer-account stutter when the payer slot is a live open portfolio.
-/
import Percolator.Verify.AbstractOpenOwnerTok22
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractOpenOwnerInitDex

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator TypedChainComposition TypedCoreNoninterference TypedCoreOwnerScopedNi
open Core.Kernels Core.Kernels.Specs AbstractCoreExactRules AbstractVaultSpecs
open AbstractSimpleSpecs TypedToken2022Guard FrameAuto WireAuto.CpiBufAuto
open Percolator.TypedAccounts Core.SimpleOps AbstractOpenOwnerBase

private def openSystemEntries (src dst : AccountView) : List MetaEntry :=
  [(src, 1, 1), (dst, 1, 0)]

private def openSystemLayout (buf : Ptr) (src dst : AccountView) : CpiBufLayout :=
  metasFirstLayout buf (openSystemEntries src dst) [src, dst] 0 0

private def openSystemMarshal (sys src dst : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 200
  storeU32 (buf + 184) 0 2
  storeU64 (buf + 184) 4 amount
  marshalLayout .metasFirst (openSystemLayout buf src dst) sys ⟨buf + 184, 12⟩
  let rc ← sysInvokeSignedC buf (buf + 72) 2 0 0
  SolanaM.require (rc == 0) rc

private theorem openSystemMarshal_shape (sys src dst : AccountView) (amount : UInt64) :
    CPI.systemTransfer sys src dst amount = openSystemMarshal sys src dst amount := by
  simp only [CPI.systemTransfer, openSystemMarshal, marshalLayout, openSystemLayout, metasFirstLayout,
    openSystemEntries, writeMetasList, writeInfosList, bind_assoc, pure_bind, u64_add_assoc,
    UInt64.reduceAdd, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceMul, UInt64.reduceOfNat]

private theorem open_system_wire {sys src dst : AccountView} {amount : UInt64} {s t : SvmState}
    (room : StackRoom s 201) (windows : ∀ a ∈ [src, dst], AccWindow a)
    (run : CPI.systemTransfer sys src dst amount s = .ok () t) :
    ∃ buf prep, CpiInvokeSpec s prep (openSystemLayout buf src dst).call sys ⟨buf + 184, 12⟩
      (openSystemEntries src dst) [src, dst] ∧
      SignedCpiCallSpec (openSystemLayout buf src dst).call prep t ∧ prep.readU32 (buf + 184) = 2 := by
  rw [openSystemMarshal_shape] at run
  unfold openSystemMarshal at run
  obtain ⟨buf, _, alloc, run⟩ := (bind_ok_iff ..).mp run
  have scratch := CpiScratchFrame.of_alloc (by decide : (((200 : UInt64) + 7) &&& 0xfffffffffffffff8) = 200) alloc
  have ⟨low, high, stackLt, n200, n4, n8⟩ :
      201 ≤ s.stackSp.toNat ∧ s.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧ STACK_MEM_HI.toNat < 2 ^ 64 ∧
      (200 : UInt64).toNat = 200 ∧ (4 : UInt64).toNat = 4 ∧ (8 : UInt64).toNat = 8 :=
    ⟨room.1, room.2, by decide, rfl, rfl, rfl⟩
  obtain ⟨bufEq, endEq, _⟩ := SplTokenSpecs.stackAlloc_ok (n := 200) (by decide) (by omega) alloc
  have budget : CpiScratchBudget s 200 buf := ⟨room.mono (by decide), UInt64.lt_iff_toNat_lt.mpr (by omega), bufEq⟩
  have off184 : (buf + 184).toNat = buf.toNat + 184 := u64_add_toNat_noWrap (by
    change buf.toNat + 184 < 2 ^ 64
    omega)
  obtain ⟨_, opState, op, run⟩ := (bind_ok_iff ..).mp run
  have scratch := scratch.step_storeU32 (by simpa only [u64_add_0] using
    (show buf.toNat ≤ (buf + 184).toNat ∧ (buf + 184).toNat + 4 ≤ s.stackSp.toNat by omega)) op
  obtain ⟨_, dataState, amt, run⟩ := (bind_ok_iff ..).mp run
  have off4 : (buf + 184 + 4).toNat = buf.toNat + 188 :=
    (u64_add_toNat_noWrap (by
      change (buf + 184).toNat + 4 < 2 ^ 64
      omega)).trans (congrArg (· + 4) off184)
  have scratch := scratch.step_storeU64 (by omega) amt
  obtain ⟨_, prep, marshalled, invoked⟩ := (bind_ok_iff ..).mp run
  have fit : (openSystemLayout buf src dst).Fits buf s.stackSp :=
    CpiBufLayout.Fits.of_metasFirst (Nat.le_refl _) (by
      change buf.toNat + 40 + 16 * 2 + 56 * 2 ≤ s.stackSp.toNat
      omega) room.2 (by simp [openSystemEntries]) (by simp)
  unfold marshalLayout at marshalled
  obtain ⟨_, _, hm, marshalled⟩ := (bind_ok_iff ..).mp marshalled
  obtain ⟨_, _, hi, hx⟩ := (bind_ok_iff ..).mp marshalled
  have out := budget.marshal_metasFirst_within (L := openSystemLayout buf src dst) sys ⟨buf + 184, 12⟩
    fit scratch windows rfl rfl rfl (wM := 32) (wI := 112) (wAll := 184)
    rfl rfl (by decide) (by decide) (by decide) (by decide : 72 + 112 ≤ 184) hm hi hx
  refine ⟨buf, prep, out.1, signedCall_of_run (cpi_require_rc0_elim (err := id) invoked), ?_⟩
  rw [readU32_eq_of_memEqRange (s2 := dataState) (by omega) (fun x hx => out.2.2.2 x (by
      simp only [inSpan, inSpanNat, u64_add_0] at hx ⊢
      omega)), SplTokenSpecs.storeU64_ok_elim amt,
    readU32_eq_of_memEqRange (s2 := opState) (by omega) (fun x hx =>
      mem_writeU64_outside_span _ _ x _ (by omega) (by
        unfold inSpan at hx ⊢
        omega)), SplTokenSpecs.storeU32_ok_elim op, u64_add_0, readU32_writeU32_same]

private theorem open_system_source_empty {c metas signers ix pid hCpi t amount}
    (b : Lifecycle.InitDexAccs.Bundle c metas signers ix pid)
    (policy : CpiPolicyAgave pid hCpi) (sys : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (run : CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3) amount
      (b.tx.sPreCpi hCpi) = .ok () t) : (b.tx.acct 1).data.size = 0 := by
  have nd := b.allNonDup
  have room := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (k := 201) (by decide)
  have window (i : Fin 6) : AccWindow (b.tx.slotPtr i.val) :=
    ⟨Nat.le_trans (by decide) (b.tx.slot_info (nd i)).1, Nat.le_of_lt (header_end_lt (nd i))⟩
  obtain ⟨buf, prep, wire, call, opcode⟩ := open_system_wire room (by
    intro a member
    rcases (by simpa using member : a = b.tx.slotPtr 1 ∨ a = b.tx.slotPtr 3) with rfl | rfl
    · exact window 1
    · exact window 3) run
  let inv := (openSystemLayout buf (b.tx.slotPtr 1) (b.tx.slotPtr 3)).call.inv prep
  have info := b.tx.slot_info (nd 5)
  simp only [show (5 : Fin 6).val = 5 from rfl] at info
  have keyOff := keyPtr_toNat_of_lt (a := b.tx.slotPtr 5) (Nat.lt_trans (by omega) info.2.1)
  have program : isSystemProgInv prep.mem inv :=
    (isSystemProgInv_iff_readPubkey prep inv).mpr (wire.programPtr ▸
      (readPubkey_eq_of_memEqRange (by omega) fun x hx => wire.above x (Nat.le_trans room.2 (by
        have accAbove : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
        unfold inSpan at hx
        have := info.1
        omega))).trans sys)
  have h1Ne3 : memEq32 prep.mem (AccountView.keyPtr (b.tx.slotPtr 1))
      (AccountView.keyPtr (b.tx.slotPtr 3)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hEq
    have hpk := (memEq32_iff_readPubkey prep _ _).mp hEq
    have hK (j : Fin 6) : readPubkey prep (AccountView.keyPtr (b.tx.slotPtr j.val)) = b.tx.key j := by
      have hj := b.tx.slot_info (nd j)
      have hkj := keyPtr_toNat_of_lt (a := b.tx.slotPtr j.val) (Nat.lt_trans (by omega) hj.2.1)
      have accAbove : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
      have hAbove : memEqRange prep.mem (b.tx.sPreCpi hCpi).mem (AccountView.keyPtr (b.tx.slotPtr j.val)) 32 :=
        fun x hx => wire.above x (Nat.le_trans room.2 (by
          unfold inSpan at hx
          have := hj.1
          omega))
      exact (readPubkey_eq_of_memEqRange (by omega) hAbove).trans ((b.tx.sPreCpi_readPubkey hCpi _).symm ▸ hj.2.2.2.1)
    exact b.tx.key_ne (by decide : (1 : Fin 6) ≠ 3) (nd 1) (nd 3) ((hK 1).symm.trans (hpk.trans (hK 3)))
  obtain ⟨_, _, hLe255, hPtrNe, _⟩ := (cpiMetasResolveOk_eq_true_iff prep.mem inv).mp call.privileges
  let infoPtr := (openSystemLayout buf (b.tx.slotPtr 1) (b.tx.slotPtr 3)).call.infosPtr
  have hInfos : inv.infos = [expectedCpiInfo (b.tx.sPreCpi hCpi) infoPtr (b.tx.slotPtr 1),
      expectedCpiInfo (b.tx.sPreCpi hCpi) (infoPtr + 56) (b.tx.slotPtr 3)] := by
    rw [wire.infos]
    rfl
  have hMetas : decodeCpiMetas prep.mem inv.metasPtr inv.metasLen.toNat =
      expectedCpiMetasList (openSystemEntries (b.tx.slotPtr 1) (b.tx.slotPtr 3)) := wire.metas
  have hResolved : resolveDefaultCpiInfos prep.mem inv = some inv.infos := by
    refine resolveDefaultCpiInfos_aligned prep.mem inv hPtrNe hLe255
      (by simp [hInfos, expectedCpiInfo, h1Ne3]) (by
        rw [hMetas, hInfos]
        rfl) ?_
    intro i hi _
    rcases i with _ | _ | i
    · simp only [hInfos, hMetas, expectedCpiInfo, expectedCpiMetasList, openSystemEntries, List.getElem_cons_zero]
      exact memEq32_self prep.mem _
    · simp only [hInfos, hMetas, expectedCpiInfo, expectedCpiMetasList, openSystemEntries,
        List.getElem_cons_succ, List.getElem_cons_zero]
      exact memEq32_self prep.mem _
    · exact absurd hi (by simp [hInfos])
  rw [hInfos] at hResolved
  have facts := defaultCpiHandler_systemTransfer_ok prep.mem _ inv
    (expectedCpiInfo (b.tx.sPreCpi hCpi) _ (b.tx.slotPtr 1))
    (expectedCpiInfo (b.tx.sPreCpi hCpi) _ (b.tx.slotPtr 3)) [] program
    (wire.dataLen ▸ UInt64.le_refl 12) (wire.dataPtr ▸ opcode) hResolved
    ((policy.1 prep.mem inv (.inr program)).symm.trans (wire.handler ▸ call.success))
  have empty : (b.tx.sPreCpi hCpi).readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) = 0 := facts.2.2.2.1
  have length := (b.tx.slot_info (nd 1)).2.2.2.2.2.2.1
  change b.tx.sPre.readU64 (b.tx.slotPtr 1 + ABI.accDataLenOffset) = UInt64.ofNat (b.tx.acct 1).data.size at length
  rw [b.tx.sPreCpi_readU64 hCpi _, length] at empty
  have bound := (b.tx.slot_info (nd 1)).2.1
  have empty := congrArg UInt64.toNat empty
  rwa [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at empty

private theorem open_init_cpis_frame (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi) (hNe22 : p ≠ splToken2022ProgId)
    (h22 : Token2022NoOwnerEscalation p hCpi) {s2 s3 s4 : SvmState} {bump : UInt8}
    (tokId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splToken2022ProgId)
    (sysId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump (b.tx.sPreCpi hCpi) = .ok () s2)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump s2 = .ok () s3)
    (hInit : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) s3 = .ok () s4) :
    MemStackOr b.tx.sPre s4 (fun x => inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) := by
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ⟨i0, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b.tx.slot_info (nd ⟨0, by decide⟩), b.tx.slot_info (nd ⟨2, by decide⟩), b.tx.slot_info (nd ⟨3, by decide⟩),
      b.tx.slot_info (nd ⟨4, by decide⟩), b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i2 i3 i4 i5
  have ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
      keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega), ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
      dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  have hH1 : (b.tx.sPreCpi hCpi).cpiHandler = hCpi := rfl
  have hLow : 1024 ≤ (b.tx.sPreCpi hCpi).stackSp.toNat := (by decide : 1024 ≤ STACK_MEM_HI.toNat)
  have hHigh : (b.tx.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  let V (x : Ptr) := inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  have tokKey : b.tx.key 4 = splTokenProgId ∨ b.tx.key 4 = splToken2022ProgId :=
    tokId.imp (fun h => (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h))
      (fun h => (b.tx.lift_read_keyPtr (nd 4)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h))
  have sysKey : b.tx.key 5 = systemProgId :=
    (b.tx.lift_read_keyPtr (nd 5)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans sysId)
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad])
  have keyAt {s} (fr : MemStackOr b.tx.sPre s V) (i : Fin 6) (hne : i ≠ 3) :
      accKey s (b.tx.slotPtr i.val) = b.tx.key i :=
    have head := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
    (b.tx.slot_hdr_info_of_unchanged (nd i) (fr.accMemUnchanged (slot_spanValid head (nd i))
      (Avoids.span (slots_disjoint head hVault hne (nd i) (nd 3))))).1
  have ⟨n80, n165, n200, n213, n224⟩ : (80 : UInt64).toNat = 80 ∧ (165 : UInt64).toNat = 165 ∧
      (200 : UInt64).toNat = 200 ∧ (213 : UInt64).toNat = 213 ∧ (224 : UInt64).toNat = 224 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have h88 : (b.tx.slotPtr 3 + 88).toNat = (b.tx.slotPtr 3).toNat + 88 := data3
  obtain ⟨sp2, _, h2, _, _, _, _, _, s2Len, _, _, allocFr⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) sysId i3.1 (by omega) (by omega) (by omega) hAlloc
  have N2 : MemStackOr b.tx.sPre s2 V := allocFr.weaken fun _ hx => by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (b.tx.slotPtr 3 + 88) 165 _ at hx
    simp only [V, inSpanNat, inSpan, UInt64.reduceToNat, h80, h88, own3] at hx ⊢
    rcases hx with h | h
    all_goals omega
  have sp2' : s2.stackSp.toNat = (b.tx.sPreCpi hCpi).stackSp.toNat - 200 := by
    rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, s3Own, _, assignFr⟩ := systemAssignSigned_memStackOr hPol (h2.trans hH1)
    (by omega) (by omega) i5.1 (by omega) ((keyAt N2 5 (by decide)).trans sysKey) i3.1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have N3 : MemStackOr b.tx.sPre s3 V := N2.trans_same (assignFr.weaken fun _ hx => by
    simp only [V, inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega)
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  apply N3.trans_same
  rcases tokKey with tk1 | tk22
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, initFr⟩ := tokenInitializeAccount3_memStackOr hPol
      (h3.trans (h2.trans hH1)) (by omega) (by omega) i4.1 (by omega)
      ((keyAt N3 4 (by decide)).trans tk1) i3.1 (by omega) i2.1 (by omega) (by omega) (by omega) hInit
    exact initFr.weaken fun _ hx => by
      simp only [V, inSpanNat, inSpan, data3, own3, UInt64.reduceToNat] at hx ⊢
      omega
  · have s3Len : s3.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) = 165 :=
      (assignFr.readU64_disjoint (slot_spanValid (slot_subspan (nd ⟨3, by decide⟩)
        (off := ABI.accDataLenOffset) (w := 8) (by simp [slotSize, ABI.accDataLenOffset, pad]))
        (nd ⟨3, by decide⟩)) fun _ hx hin => by
          simp only [inSpan, inSpanNat, h80, own3, UInt64.reduceToNat] at hx hin
          omega).symm ▸ s2Len
    have vKey3 : accKey s3 (b.tx.slotPtr 3) = b.tx.key 3 :=
      (N3.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hK hv => by
        change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hK
        simp only [V, inSpan, k3, own3, UInt64.reduceToNat] at hK hv
        omega).trans (b.tx.lift_read_keyPtr (nd 3))
    have hNe32 : accKey s3 (b.tx.slotPtr 3) ≠ accKey s3 (b.tx.slotPtr 2) := fun eq =>
      b.tx.key_ne (by decide) (nd 3) (nd 2) (vKey3.symm.trans (eq.trans (keyAt N3 2 (by decide))))
    exact (tokenInitializeAccount3_tok22_frame hPol hNe22 h22 (h3.trans (h2.trans hH1)) (by omega) (by omega)
      i4.1 (by omega) ((keyAt N3 4 (by decide)).trans tk22) i3.1 (by omega) s3Len
      (s3Own.trans ((keyAt N2 4 (by decide)).trans tk22)) i2.1 (by omega) hNe32 (by omega) (by omega) hInit).2.1

theorem open_initDex_payer_stutter {c metas signers ix pid hCpi post}
    (b0 : Lifecycle.InitDexAccs.Bundle c metas signers ix pid)
    (payerSize : (b0.tx.acct 1).data.size = portfolioLayout.totalSize.toNat)
    (policy : CpiPolicyAgave pid hCpi) (ne22 : pid ≠ splToken2022ProgId)
    (guard : Token2022NoOwnerEscalation pid hCpi)
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    MemStackOr b0.tx.sPre post (fun x => inSpan (AccountView.ownerPtr (b0.tx.slotPtr 3)) 213 x ∨
      inSpan b0.dexData Dex.size x) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound b0.tx.hB (TypedSimpleWire.initDex_unpack_default unpack)
  have nd := b.allNonDup
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkSigner_ok run
  obtain ⟨_, run⟩ := PeelFrameAuto.bind_checkWritable_ok run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨⟨⟩, _, fresh, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _, old, hOld, _, size, _, hv⟩ := freshChecked b.tx (nd 0) (by decide) fresh
  obtain ⟨⟨⟩, _, checked, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨tokId, rfl⟩ := (kernel_checkToken_iff ..).mp checked
  obtain ⟨⟨⟩, _, checked, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨sysId, rfl⟩ := (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp checked
  svm_peel_body run
  obtain ⟨⟨⟩, _, mintCheck, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨rfl, _⟩ := Token2022Specs.requireCollateralMint_sound mintCheck
  obtain ⟨_, _, lam, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, rfl⟩ := (rawLoadU64_ok_iff (b.tx.slotPtr 3 + ABI.accLamportsOffset) _ _ _).mp lam
  obtain ⟨top, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  have noTopup : top = b.tx.sPreCpi hCpi := by
    split at topup
    · exact absurd ((open_system_source_empty b policy sysId topup).symm.trans payerSize) (by decide)
    · exact ((pure_ok_iff ..).mp topup).2
  subst top
  obtain ⟨⟨⟩, s2, alloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s3, assign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, s4, init, run⟩ := (bind_ok_iff ..).mp run
  have fit : Dex.size.toNat ≤ (b.tx.acct 0).data.size :=
    Nat.le_of_eq (size.symm.trans (congrArg (·.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup hOld).symm))
  exact (open_init_cpis_frame b policy ne22 guard tokId sysId alloc assign init).trans
    (genesisRecord hv (b.tx.keyPtr_spanValid (nd 2)) (b.tx.keyPtr_spanValid (nd 3))
      (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
      (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) run).2

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractOpenOwnerInitDex."
end Percolator.Verify.AbstractOpenOwnerInitDex
