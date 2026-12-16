import Percolator.Verify.AbstractSimpleSpecsB
namespace Percolator.Verify.AbstractSimpleSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.SymExec LeanSVM.Verify.SvmPeel LeanSVM.Verify.FrameAuto
open PeelFrameAuto WireAuto.CpiBufAuto Percolator.TypedAccounts Percolator.Core.SimpleOps TypedToken2022Guard
theorem genesisRecord {base mint vault : Ptr} {bump decimals freeze : UInt8}
    {s t : SvmState} (hv : SpanValid base Dex.size) (hm : SpanValid mint 32) (hvault : SpanValid vault 32)
    (dm : spansDisjoint base Dex.size mint 32) (dv : spansDisjoint base Dex.size vault 32) (run : (do
      zeroWordsRun base (Dex.size >>> 3)
      Dex.set_magic base MAGIC_DEX
      Dex.set_vaultBump base bump
      Dex.set_decimals base decimals
      Dex.set_allowFreeze base freeze
      Dex.copy_quoteMint base mint
      Dex.copy_vaultPda base vault
      Dex.set_nextMarketId base 1) s = .ok () t) : Dex.read t base = { zeroDex with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze
      quoteMint := readPubkey s mint, vaultPda := readPubkey s vault, nextMarketId := 1 } ∧
      MemStackOr s t (inSpan base Dex.size) := by
  obtain ⟨⟨⟩, s0, zero, run⟩ := (bind_ok_iff ..).mp run
  have hz := Dex.zeroInit base hv (by simpa [zeroWordsRun] using zero)
  svm_symexec run 4
  have f4 : MemStackOr s s0₄ (inSpan base Dex.size) :=
    MemStackOr.trans_same (fun _ hx => hz.2.1 _ (fun hi => hx (Or.inr hi))) (by svm_frame_close)
  have u4 : Dex.read s0₄ base = { Dex.read s0 base with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze } := by svm_struct_update
  obtain ⟨⟨⟩, s5, ⟨rm, wm⟩, run⟩ := via run (Dex.read_after_copy_quoteMint _ _ _ _ hv
    (spansDisjoint_sub_left hv (by decide) dm) (Nat.le_of_lt hm.2))
  have f5 := f4.trans_same (fieldWithin hv (by decide) wm)
  obtain ⟨⟨⟩, s6, ⟨rv, wv⟩, run⟩ := via run (Dex.read_after_copy_vaultPda _ _ _ _ hv
    (spansDisjoint_sub_left hv (by decide) dv) (Nat.le_of_lt hvault.2))
  rw [Dex.set_nextMarketId_read _ _ hv run, rv, readPubkey_eq_of_memStackOr_span hvault (spansDisjoint_symm dv) f5,
    rm, readPubkey_eq_of_memStackOr_span hm (spansDisjoint_symm dm) f4, u4, hz.1]
  exact ⟨rfl, (f5.trans_same (fieldWithin hv (by decide) wv)).trans_same (Dex.set_nextMarketId_memStackOr_struct
    _ _ _ _ hv run)⟩
private theorem initVaultCpis (b : Lifecycle.InitDexAccs.Bundle c metas signers ix p)
    {hCpi : VerifyCpiHandler} (hPol : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ (p ≠ splToken2022ProgId ∧ Token2022NoOwnerEscalation p hCpi))
    {top s2 s3 s4 : SvmState} {bump : UInt8} {rent cur : UInt64}
    (tokId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splTokenProgId ∨
      accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 4) = splToken2022ProgId)
    (sysId : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 5) = systemProgId)
    (topup : (if cur < rent then CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3)
      (rent - cur) else pure ()) (b.tx.sPreCpi hCpi) = .ok () top)
    (hAlloc : CPI.systemAllocateSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) 165 TAG_DEX_VAULT
      (AccountView.keyPtr (b.tx.slotPtr 0)) bump top = .ok () s2)
    (hAssign : CPI.systemAssignSigned (b.tx.slotPtr 5) (b.tx.slotPtr 3) (AccountView.keyPtr (b.tx.slotPtr 4))
      TAG_DEX_VAULT (AccountView.keyPtr (b.tx.slotPtr 0)) bump s2 = .ok () s3)
    (hInit : CPI.tokenInitializeAccount3 (b.tx.slotPtr 4) (b.tx.slotPtr 3) (b.tx.slotPtr 2)
      (AccountView.keyPtr (b.tx.slotPtr 3)) s3 = .ok () s4) :
    (b.tx.acct 3).data.size = 0 ∧ s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
      MemStackOr b.tx.sPre s4 (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
        inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧ AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 ∧
      readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr (2 : Fin 6))) = b.tx.key 2 ∧
      readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr (3 : Fin 6))) = b.tx.key 3 := by
  have nd := b.allNonDup
  have pad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, pad])
  have ⟨i0, i1, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b.tx.slot_info (nd ⟨0, by decide⟩), b.tx.slot_info (nd ⟨1, by decide⟩), b.tx.slot_info (nd ⟨2, by decide⟩),
    b.tx.slot_info (nd ⟨3, by decide⟩), b.tx.slot_info (nd ⟨4, by decide⟩), b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i2 i3 i4 i5
  have ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
    keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega), ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
    dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  obtain ⟨topFr, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre top (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      top.cpiHandler = hCpi ∧ 1024 ≤ top.stackSp.toNat ∧ top.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    split at topup
    · have hKey13 : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 1) ≠ accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr 3) := by
        rw [TxSlotBundle.sPreCpi, serializeTxWithCpi_accKey, serializeTxWithCpi_accKey]
        intro he
        exact b.tx.key_ne (by decide : (⟨1, by decide⟩ : Fin 6) ≠ ⟨3, by decide⟩)
          (nd ⟨1, by decide⟩) (nd ⟨3, by decide⟩) (i1.2.2.2.1.symm.trans (he.trans i3.2.2.2.1))
      obtain ⟨sp, h, _, _, _, _, _, _, _, _, _, mem⟩ := systemTransfer_ok hPol rfl
        (by decide : 200 ≤ STACK_MEM_HI.toNat) (Nat.le_refl _) i5.1 (by omega) sysId i1.1 (by omega) i3.1 (by omega)
        (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) hKey13 topup
      have hTop : top.stackSp.toNat = (STACK_MEM_HI - 200).toNat := congrArg UInt64.toNat sp
      exact ⟨mem, h, hTop ▸ by decide, hTop ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp topup
      exact ⟨fun _ _ => rfl, rfl, show 1024 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
  let W (x : Ptr) := inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
    inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x
  have toW {a c : SvmState} {Q : Ptr → Prop} (fr : MemStackOr a c Q)
      (sub : ∀ x, Q x → inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) : MemStackOr a c W :=
    fr.weaken fun _ hx => Or.inr (sub _ hx)
  have ⟨n8, n72, n213, n80, n165, n200, n224⟩ : (8 : UInt64).toNat = 8 ∧ ABI.accLamportsOffset.toNat = 72 ∧
    (213 : UInt64).toNat = 213 ∧ (80 : UInt64).toNat = 80 ∧ (165 : UInt64).toNat = 165 ∧
    (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have lam3 : (b.tx.slotPtr 3 + ABI.accLamportsOffset).toNat = (b.tx.slotPtr 3).toNat + 72 :=
    u64_add_toNat_noWrap (by omega)
  have W1 : MemStackOr b.tx.sPre top W := topFr.weaken fun _ => Or.imp_right fun hx => by
    unfold inSpan at hx ⊢
    omega
  have keyOf {i : Fin 6} {v} (h : accKey (b.tx.sPreCpi hCpi) (b.tx.slotPtr i.val) = v) : b.tx.key i = v :=
    (b.tx.lift_read_keyPtr (nd i)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans h)
  have sysKey : b.tx.key 5 = systemProgId := keyOf sysId
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, pad])
  have head (i : Fin 6) := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, pad])
  have hdr {s} (fr : MemStackOr b.tx.sPre s W) (i : Fin 6) (h : i.val ∉ [1, 3]) :
      AccMemUnchanged b.tx.sPre s (b.tx.slotPtr i.val) 88 := fr.accMemUnchanged (slot_spanValid (head i) (nd i))
    (Avoids.or (Avoids.span (slots_disjoint (head i) (fits 1) (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)))
      (Avoids.span (slots_disjoint (head i) hVault (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  obtain ⟨sp2, _, h2, _, _, preLen, _, _, s2Len, _, _, allocFr⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have h80 : (b.tx.slotPtr 3 + 80).toNat = (b.tx.slotPtr 3).toNat + 80 := u64_add_toNat_noWrap (by omega)
  have W2 : MemStackOr b.tx.sPre s2 W := W1.trans_same (toW allocFr fun _ hx => by
    change inSpanNat (b.tx.slotPtr 3 + 80) 8 _ ∨ inSpanNat (AccountView.dataPtr (b.tx.slotPtr 3)) 165 _ at hx
    simp only [inSpanNat, inSpan, UInt64.reduceToNat, h80, data3] at hx ⊢
    omega)
  have sp2' : s2.stackSp.toNat = top.stackSp.toNat - 200 := by rw [sp2, u64_sub_toNat_noWrap (by omega), n200]
  obtain ⟨sp3, _, h3, _, s3Own, _, assignFr⟩ := systemAssignSigned_memStackOr hPol (h2.trans hH1)
    (by omega) (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have W3 : MemStackOr b.tx.sPre s3 W := W2.trans_same (toW assignFr fun _ hx => by
    simp only [inSpanNat, inSpan, UInt64.reduceToNat] at hx ⊢
    omega)
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), n224]
  obtain ⟨lenLe, W4⟩ := tokenInitializeAccount3_initVault_step b.tx nd hPol hGuard (h3.trans (h2.trans hH1))
    (by omega) (by omega) (tokId.imp keyOf keyOf) W3 (keyAt W3) (keyAt W2) s2Len s3Own assignFr hInit
  have d31 := slots_disjoint (slot_subspan (off := ABI.accKeyOffset) (w := 32) (nd 3)
    (by simp [slotSize, ABI.accKeyOffset, pad])) (fits 1) (by decide) (nd 3) (nd 1)
  have vaultKey : readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr 3)) = b.tx.key 3 := by
    refine (W4.readPubkey_disjoint (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fun x hKey h => ?_).trans
      (b.tx.lift_read_keyPtr (i := 3) (nd 3))
    refine h.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hKey) fun hv => ?_
    change inSpan (AccountView.keyPtr (b.tx.slotPtr 3)) 32 x at hKey
    simp only [inSpan, k3, own3, UInt64.reduceToNat] at hKey hv
    omega
  have length : top.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) =
      b.tx.sPre.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) := by
    have lenSpan := slot_subspan (b := b.tx) (i := 3) (off := ABI.accDataLenOffset) (w := 8) (nd 3)
      (by simp [slotSize, ABI.accDataLenOffset, pad])
    exact topFr.readU64_disjoint (FrameAuto.slot_spanValid lenSpan (nd 3))
      (Avoids.or (Avoids.span (slots_disjoint lenSpan (fits 1) (by decide) (nd 3) (nd 1)))
        (Avoids.span (fields_disjoint (slot_spanValid (head 3) (nd 3)) (by decide) (by decide) (by decide))))
  have empty := congrArg UInt64.toNat (preLen.symm.trans (length.trans i3.2.2.2.2.2.2.1))
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at empty
  exact ⟨empty.symm, lenLe, W4, hdr W4 0 (by decide), keyAt W4 2 (by decide), vaultKey⟩
/-- Initialization effect for legacy SPL Token (`defaultCpiHandler`) and Token-2022 under
    `Token2022NoOwnerEscalation`: mint acceptance, vault CPI isolation (`dataLen ≤ 165`), genesis `Dex` record. -/
theorem initDex_effect {c metas signers ix p t hCpi} (bounds : AgaveTxBounds c metas signers ix)
    (policy : CpiPolicyAgave p hCpi)
    (hGuard : hCpi = defaultCpiHandler ∨ (p ≠ splToken2022ProgId ∧ Token2022NoOwnerEscalation p hCpi))
    (unpackAt : ∀ {v}, Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) =
      .ok v (serializeTxWithCpi c metas signers ix p hCpi) →
      Lifecycle.InitDexAccs.unpack ACC_MEM_LO (serializeTx c metas signers ix p) =
        .ok v (serializeTx c metas signers ix p))
    (run : handleInitDex ACC_MEM_LO (serializeTxWithCpi c metas signers ix p hCpi) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
        CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent (b.tx.sPreCpi hCpi) = .ok () sTop) ∧
      (∃ bump decimals freeze, Dex.read t b.dexData = { zeroDex with
        magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
        quoteMint := readPubkey b.tx.sPre (AccountView.keyPtr b.mintPtr)
        vaultPda := readPubkey b.tx.sPre (AccountView.keyPtr b.vaultPdaPtr) }) ∧
      ∃ old s4, c.accts b.dexKey = some old ∧ old.data.size = Dex.size.toNat ∧ byteArrayReadU32 old.data 0 = 0 ∧
        metaIsWritable metas b.dexKey = true ∧ metaIsWritable metas b.vaultPdaKey = true ∧
        (b.tx.acct 3).data.size = 0 ∧ s4.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset) ≤ 165 ∧
        MemStackOr b.tx.sPre s4 (fun x => inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨
          inSpan (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 x) ∧
        AccMemUnchanged b.tx.sPre s4 (b.tx.slotPtr 0) 88 ∧ MemStackOr s4 t (inSpan b.dexData Dex.size) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, unpack, run⟩ := bind_pureM_ok
    (PureM.bind (PureM.parseStrict6 _ _) fun _ => PureM.pure _) run
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Lifecycle.InitDexAccs.unpack_sound bounds (unpackAt unpack)
  have nd := b.allNonDup
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨signed, run⟩ := bind_checkSigner_ok run
  obtain ⟨writable, run⟩ := bind_checkWritable_ok run
  replace run := (SvmPeel.bind_require_ok run).2
  obtain ⟨⟨⟩, _, ⟨rfl, dexWrt, old, hOld, _, size, magic, hv⟩, run⟩ := via run (freshChecked b.tx (nd 0) (by decide))
  obtain ⟨⟨⟩, _, ⟨hTokId, rfl⟩, run⟩ := via run (AbstractVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨hSysId, rfl⟩, run⟩ := via run (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  svm_peel_body run
  have rentMin := of_decide_eq_true (Bool.and_eq_true_iff.mp hreq).2
  obtain ⟨⟨⟩, sf, ⟨rfl, _⟩, run⟩ := via run Token2022Specs.requireCollateralMint_sound
  obtain ⟨beforeLamports, _, ⟨lamEq, rfl⟩, run⟩ :=
    via run (rawLoadU64_ok_iff (b.tx.slotPtr 3 + ABI.accLamportsOffset) _ _ _).mp
  obtain ⟨sTop, topup, run⟩ := KernelSpecs.do_if_jp_ok run
  obtain ⟨⟨⟩, sAlloc, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sAssign, hAssign, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨⟨⟩, sGen, hInit3, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨vsz, len, mem, header, mint, vault⟩ :=
    initVaultCpis b policy hGuard hTokId hSysId topup hAlloc hAssign hInit3
  have fit := acctFit b.tx hOld size
  obtain ⟨readback, tail⟩ := genesisRecord hv (b.tx.keyPtr_spanValid (nd 2)) (b.tx.keyPtr_spanValid (nd 3))
    (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
    (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) run
  rw [mint.trans (b.tx.lift_read_keyPtr (i := 2) (nd 2)).symm,
    vault.trans (b.tx.lift_read_keyPtr (i := 3) (nd 3)).symm] at readback
  refine ⟨b, (ConstructiveChainAuto.slotFacts b.tx (k := 1) (by decide) (nd 1)).signer.mp signed,
    fun hz => ⟨_, sTop, rentMin, ?_⟩, ⟨_, _, _, readback⟩, old, sGen, hOld, size, magic, dexWrt,
    (ConstructiveChainAuto.slotFacts b.tx (k := 3) (by decide) (nd 3)).writable.mp writable,
    vsz, len, mem, header, tail⟩
  rw [lamEq.trans ((b.tx.slot_info (nd 3)).2.2.2.2.2.1.trans hz)] at topup
  change CPI.systemTransfer (b.tx.slotPtr 5) (b.tx.slotPtr 1) (b.tx.slotPtr 3) _ (b.tx.sPreCpi hCpi) = .ok () sTop
  simpa only [UInt64.lt_of_lt_of_le (by decide : (0 : UInt64) < 2_039_280) rentMin, ↓reduceIte, UInt64.sub_zero]
    using topup
/-- A successful initialization installs the full genesis record after the vault CPIs. -/
theorem handleInitDex_spec {c metas signers ix p t} (bounds : AgaveTxBounds c metas signers ix)
    (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      ((c.acctOrEmpty b.vaultPdaKey).lamports = 0 → ∃ rent sTop, (2_039_280 : UInt64) ≤ rent ∧
          CPI.systemTransfer b.sysProgPtr b.adminPtr b.vaultPdaPtr rent b.tx.sPre = .ok () sTop) ∧
      ∃ (start : {s : SvmState // s = b.tx.sPre}) (bump decimals freeze : UInt8), Dex.read t b.dexData = { zeroDex with
          magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze, nextMarketId := 1
          quoteMint := readPubkey start.val (AccountView.keyPtr b.mintPtr)
          vaultPda := readPubkey start.val (AccountView.keyPtr b.vaultPdaPtr) } ∧ Conserved (Dex.read t b.dexData) := by
  obtain ⟨b, sig, rent, ⟨bump, dec, freeze, record⟩, _⟩ := initDex_effect bounds
    (defaultCpiHandler_satisfies_cpiPolicyAgave p) (Or.inl rfl) (fun {_} h => h) run
  exact ⟨b, sig, rent, ⟨b.tx.sPre, rfl⟩, bump, dec, freeze, record,
    (congrArg Conserved record).mpr (rfl : (0 : Nat) = 0)⟩
def mktFields (m : Market) := (m.magic, m.status, m.adlLong, m.kLong)
end Percolator.Verify.AbstractSimpleSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractSimpleSpecs."
