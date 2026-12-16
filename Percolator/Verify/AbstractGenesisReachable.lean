import Percolator.Verify.AbstractGenesisReachableB
namespace Percolator.Verify.AbstractGenesisReachable
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Math
open Percolator.Verify.AbstractSimpleSpecs (dataKeyDisj via freshChecked)
open Percolator Percolator.TypedAccounts Percolator.Core.SimpleOps
open Percolator.Verify.TypedChainComposition
open TxForward FrameAuto TxCommitFrame HandlerAuto WireAuto WireAuto.CpiBufAuto SymExec LeanSVM.Verify.SvmPeel
local notation "vaultW " b:max => (fun x : Ptr => inSpan (TxSlotBundle.slotPtr b 1 + ABI.accLamportsOffset) 8 x ∨
  inSpan (AccountView.ownerPtr (TxSlotBundle.slotPtr b 3)) 213 x)
private theorem pre_ok {α : Type} {m : SolanaM α} (hf : CpiHandlerFree m) {c metas signers ix p hCpi} {a : α}
    (h : m (serializeTxWithCpi c metas signers ix p hCpi) = .ok a (serializeTxWithCpi c metas signers ix p hCpi)) :
    m (serializeTx c metas signers ix p) = .ok a (serializeTx c metas signers ix p) :=
  hf defaultCpiHandler _ _ _ h
private theorem genesis_core (w : TypedWorld) {c0 : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {sPost : SvmState} {mintKey payer tp : Pubkey} {S : UInt8 → Prop}
    (keys : InitDexKeys w metas mintKey payer) (hB : AgaveTxBounds c0 metas signers ix)
    (hPol : CpiPolicyAgave w.progId hCpi) (nonempty : 0 < ix.size) (opcode : byteArrayRead ix 0 = IxOp.initDex)
    (hRun : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c0 metas signers ix w.progId hCpi) = .ok () sPost)
    (mintOwn : ∃ a, c0.accts mintKey = some a ∧ a.owner = tp)
    (noMarket0 : ∀ k a, c0.accts k = some a → ¬ IsMktAcct w.progId a)
    (noPortfolio0 : ∀ k a, c0.accts k = some a → ¬ IsPflAcct w.progId a)
    (tok : ∀ a : ChainAcct, a.owner = tp → a.data.size = 165 → S a.splState → a.isCollateralTokenFor tp)
    (rb : ∀ {tokProg acc mint : AccountView} {s0 s1 : SvmState},
      CPI.tokenInitializeAccount3 tokProg acc mint (AccountView.keyPtr acc) s0 = .ok () s1 → s0.cpiHandler = hCpi →
      224 ≤ s0.stackSp.toNat → s0.stackSp.toNat ≤ STACK_MEM_HI.toNat → ACC_MEM_LO.toNat ≤ tokProg.toNat →
      tokProg.toNat + 88 < 2 ^ 64 → accKey s0 tokProg = tp → ACC_MEM_LO.toNat ≤ acc.toNat →
      acc.toNat + 253 < 2 ^ 64 → ACC_MEM_LO.toNat ≤ mint.toNat → mint.toNat + 170 < 2 ^ 64 →
      accOwner s1 acc = tp ∧ s1.readU64 (acc + ABI.accDataLenOffset) = 165 ∧
      splMint s1 acc = accKey s0 mint ∧ splOwner s1 acc = accKey s0 acc ∧ splBalance s1 acc = 0 ∧
      S (splState s1 acc) ∧ s1.readU32 (AccountView.dataPtr acc + 72) = 0 ∧
      s1.readU32 (AccountView.dataPtr acc + 129) = 0 ∧
      MemStackOr s0 s1 (fun x => inSpanNat (AccountView.dataPtr acc) 165 x)) :
    TypedChainGlobalInvAtFor tp w.progId w.vaultKey (commitTx c0 metas signers sPost) w.dexKey ∧
      GenesisFields w (commitTx c0 metas signers sPost) mintKey := by
  rw [dispatch_initDex hB nonempty opcode] at hRun
  unfold handleInitDex at hRun
  obtain ⟨⟨_, _, _, _, _, _, _, _⟩, hUnp, hRun⟩ := bind_pureM_ok (TypedSimpleWire.pureM_unpack_initDex _) hRun
  obtain ⟨_, b, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ :=
    Lifecycle.InitDexAccs.unpack_sound hB (pre_ok (TypedSimpleWire.cpiFree_unpack_initDex _) hUnp)
  have nd := b.allNonDup
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  obtain ⟨_, hRun⟩ := PeelFrameAuto.bind_checkSigner_ok hRun
  obtain ⟨hWV, hRun⟩ := PeelFrameAuto.bind_checkWritable_ok hRun
  have hWrtV := (ConstructiveChainAuto.slotFacts b.tx (k := 3) (by decide) (nd 3)).writable.mp hWV
  replace hRun := (SvmPeel.bind_require_ok hRun).2
  obtain ⟨⟨⟩, _, ⟨rfl, hWrtD, oldD, hd, hDOwn, sd, -, vd⟩, hRun⟩ := via hRun (freshChecked b.tx (nd 0) (by decide))
  replace vd : SpanValid (AccountView.dataPtr (b.tx.slotPtr 0)) Dex.size := vd
  obtain ⟨⟨⟩, _, ⟨-, rfl⟩, hRun⟩ := via hRun (AbstractVaultSpecs.kernel_checkToken_iff ..).mp
  obtain ⟨⟨⟩, _, ⟨sysId, rfl⟩, hRun⟩ := via hRun (checkSystemProgWithErr_ok_iff _ PErr.invalidSysProg _ _).mp
  have sysKey : b.tx.key 5 = systemProgId :=
    (b.tx.lift_read_keyPtr (nd 5)).symm.trans ((serializeTxWithCpi_accKey ..).symm.trans sysId)
  iterate 5 svm_step_one hRun
  obtain ⟨⟨⟩, sf, hMint, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨rfl, hMintOwn, _⟩ := LeanSVM.Verify.Token2022Specs.requireCollateralMint_sound hMint
  have keyIs (i : Fin 6) {k} (hk : metas[i.val]?.map TxAccMeta.key = some k) : b.tx.key i = k :=
    Option.some.inj ((congrArg (Option.map TxAccMeta.key)
      (List.getElem?_eq_getElem (Nat.lt_of_lt_of_le i.isLt b.tx.hLen))).symm.trans hk)
  have tokKey : b.tx.key 4 = tp := by
    obtain ⟨mA, hmA, hmOwn⟩ := mintOwn
    have eq2 : b.tx.acct 2 = mA :=
      (congrArg c0.acctOrEmpty (keyIs 2 keys.mint)).trans (AgaveAuto.acctOrEmpty_eq_of_lookup hmA)
    have hR (p : Ptr) : readPubkey (b.tx.sPreCpi hCpi) p = readPubkey b.tx.sPre p := rfl
    have hOwn2 : readPubkey (b.tx.sPreCpi hCpi) (AccountView.ownerPtr (b.tx.slotPtr 2)) = tp :=
      (hR _).trans ((b.tx.slot_info (nd 2)).2.2.2.2.1.trans ((congrArg ChainAcct.owner eq2).trans hmOwn))
    exact (b.tx.lift_read_keyPtr (nd 4)).symm.trans
      ((serializeTxWithCpi_accKey ..).symm.trans (hMintOwn.symm.trans hOwn2))
  obtain ⟨_, _, hRun⟩ := bind_pureM_ok (PureM.lamports _) hRun
  obtain ⟨top, transfer, hRun⟩ := Percolator.Verify.KernelSpecs.do_if_jp_ok hRun
  obtain ⟨i0, i1, i2, i3, i4, i5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨b.tx.slot_info (nd ⟨0, by decide⟩), b.tx.slot_info (nd ⟨1, by decide⟩), b.tx.slot_info (nd ⟨2, by decide⟩),
      b.tx.slot_info (nd ⟨3, by decide⟩), b.tx.slot_info (nd ⟨4, by decide⟩), b.tx.slot_info (nd ⟨5, by decide⟩)⟩
  dsimp only at i0 i1 i2 i3 i4 i5
  have kConst : ABI.maxPermittedDataIncrease.toNat = 10240 ∧ (165 : UInt64).toNat = 165 ∧
      (200 : UInt64).toNat = 200 ∧ (224 : UInt64).toNat = 224 := ⟨rfl, rfl, rfl, rfl⟩
  have fits (i : Fin 6) : WithinSlot b.tx i (b.tx.slotPtr i.val + ABI.accLamportsOffset) 8 :=
    slot_subspan (nd i) (by simp [slotSize, ABI.accLamportsOffset, ABI.maxPermittedDataIncrease])
  obtain ⟨topFrame, hH1, hLow, hHigh⟩ : MemStackOr b.tx.sPre top (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ inSpan (b.tx.slotPtr 3 + ABI.accLamportsOffset) 8 x) ∧
      top.cpiHandler = hCpi ∧ 1024 ≤ top.stackSp.toNat ∧ top.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    let hSp : b.tx.sPre.stackSp = STACK_MEM_HI := rfl
    split at transfer
    · obtain ⟨stack, handler, _, _, _, _, _, _, _, _, _, mem⟩ := systemTransfer_ok hPol rfl
        (show 200 ≤ STACK_MEM_HI.toNat by decide) (show STACK_MEM_HI.toNat ≤ STACK_MEM_HI.toNat by decide)
        i5.1 (by omega) sysId i1.1 (by omega) i3.1 (by omega)
        (slots_disjoint (fits 1) (fits 3) (by decide) (nd 1) (nd 3)) (fun he => b.tx.key_ne
          (by decide : (1 : Fin 6) ≠ 3) (nd 1) (nd 3) (i1.2.2.2.1.symm.trans (((serializeTxWithCpi_accKey ..).symm.trans
            (he.trans (serializeTxWithCpi_accKey ..))).trans i3.2.2.2.1))) transfer
      let h200 : top.stackSp = STACK_MEM_HI - 200 := stack.trans (congrArg (· - 200) hSp)
      exact ⟨mem, handler, h200 ▸ by decide, h200 ▸ by decide⟩
    · obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp transfer
      exact ⟨fun _ _ => rfl, rfl, hSp ▸ by decide, hSp ▸ Nat.le_refl _⟩
  obtain ⟨k0, k3, k4, own3, data3⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨keyPtr_toNat_of_lt (a := b.tx.slotPtr 0) (by omega),
    keyPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega), keyPtr_toNat_of_lt (a := b.tx.slotPtr 4) (by omega),
    ownerPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega),
    dataPtr_toNat_of_lt (a := b.tx.slotPtr 3) (by omega)⟩
  have W1 : MemStackOr b.tx.sPre top (vaultW b.tx) := by svm_frame_close
  have hVault : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have hdr {s} (fr : MemStackOr b.tx.sPre s (vaultW b.tx)) (i : Fin 6) (h : i.val ∉ [1, 3]) :=
    have head := slot_base_span (i := i) (b := b.tx) (w := 88) (by simp [slotSize, kConst.1])
    fr.accMemUnchanged (FrameAuto.slot_spanValid head (nd i)) (Avoids.or
      (Avoids.span (slots_disjoint head (fits 1) (fun eq => h (eq ▸ by decide)) (nd i) (nd 1)))
      (Avoids.span (slots_disjoint head hVault (fun eq => h (eq ▸ by decide)) (nd i) (nd 3))))
  have keyAt {s} fr (i : Fin 6) h := (b.tx.slot_hdr_info_of_unchanged (s := s) (nd i) (hdr fr i h)).1
  have d31 := slots_disjoint (slot_subspan (nd 3) (off := 8) (w := 32)
      (by simp [slotSize, ABI.maxPermittedDataIncrease])) (fits 1) (by decide) (nd 3) (nd 1)
  obtain ⟨⟨⟩, s2, hAlloc, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨sp2, _, h2, _, _, _, _, _, _, _, _, allocFrame⟩ := systemAllocateSigned_memStackOr hPol hH1
    (by omega) hHigh i5.1 (by omega) (keyAt W1 5 (by decide) |>.trans sysKey) i3.1 (by omega) (by omega)
    (by omega) hAlloc
  have W2 : MemStackOr b.tx.sPre s2 (vaultW b.tx) := by svm_frame_close
  have sp2' : s2.stackSp.toNat = top.stackSp.toNat - 200 := by rw [sp2, u64_sub_toNat_noWrap (by omega), kConst.2.2.1]
  obtain ⟨⟨⟩, s3, hAssign, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨sp3, _, h3, _, _, _, assignFrame⟩ := systemAssignSigned_memStackOr hPol (h2.trans hH1)
    (by omega) (by omega) i5.1 (by omega) (keyAt W2 5 (by decide) |>.trans sysKey) i3.1 (by omega)
    (by omega) (by omega) (by omega) (by omega) hAssign
  have sp3' : s3.stackSp.toNat = s2.stackSp.toNat - 224 := by rw [sp3, u64_sub_toNat_noWrap (by omega), kConst.2.2.2]
  have W3 : MemStackOr b.tx.sPre s3 (vaultW b.tx) := by svm_frame_close
  obtain ⟨⟨⟩, s4, hInit, hRun⟩ := (bind_ok_iff ..).mp hRun
  obtain ⟨own, len, mint, auth, bal, state, del, close, initFrame⟩ :=
    rb hInit (h3.trans (h2.trans hH1)) (by omega) (by omega) i4.1 (by omega)
      ((keyAt W3 4 (by decide)).trans tokKey) i3.1 (by omega) i2.1 (by omega)
  have W4 : MemStackOr b.tx.sPre s4 (vaultW b.tx) := by svm_frame_close
  have vaultKey {s} (fr : MemStackOr b.tx.sPre s (vaultW b.tx)) :
      readPubkey s (AccountView.keyPtr (b.tx.slotPtr 3)) = b.tx.key 3 :=
    (TypedSimpleWire.readPubkey_eq_of_disj_W (pk := AccountView.keyPtr (b.tx.slotPtr 3))
      (b.tx.keyPtr_spanValid (i := 3) (nd 3)) fr fun x hKey h =>
        h.elim (not_inSpan_of_spansDisjoint (spansDisjoint_symm d31) hKey) fun hv => by
          simp only [inSpan, UInt64.reduceToNat] at hKey hv
          omega).trans (b.tx.lift_read_keyPtr (i := 3) (nd 3))
  have fit : Dex.size.toNat ≤ (b.tx.acct 0).data.size := Nat.le_of_eq (TypedSimpleWire.acct_eq b.tx hd ▸ sd).symm
  obtain ⟨record, tailFrame⟩ := AbstractSimpleSpecs.genesisRecord vd (b.tx.keyPtr_spanValid (i := 2) (nd 2))
    (b.tx.keyPtr_spanValid (i := 3) (nd 3)) (dataKeyDisj b.tx (by decide : (2 : Fin 6) ≠ 0) (nd 0) (nd 2) fit)
    (dataKeyDisj b.tx (by decide : (3 : Fin 6) ≠ 0) (nd 0) (nd 3) fit) hRun
  have hdrTail : AccMemUnchanged s4 sPost (b.tx.slotPtr 0) 88 := by svm_frame_close
  have dRead := (readback_of_header (i := 0) ⟨nd 0, hWrtD⟩ ((hdr W4 0 (by decide)).trans hdrTail)).1
  have dKey := keyIs 0 keys.dex
  have vKey := keyIs 3 keys.vault
  have mKey := keyIs 2 keys.mint
  have old := TypedSimpleWire.acct_eq b.tx hd
  have dSize : (postAcct b.tx sPost 0).data.size = Dex.size.toNat := (commitSlot_dataSize dRead).trans (old ▸ sd)
  have dRec : dexOf (postAcct b.tx sPost 0) = _ :=
    (commitSlot_readStruct dRead (svm_codec Percolator.Dex) fit).trans record
  have hvPost : (commitTx c0 metas signers sPost).accts w.vaultKey =
      some (readChainAcctFromSlot sPost w.vaultKey (b.tx.slotPtr 3) (b.tx.acct 3).executable) :=
    vKey ▸ commitTx_writable_at_slot c0 metas signers sPost hWrtV
      (Nat.lt_of_lt_of_le (by decide : 3 < 6) b.tx.hLen) rfl (b.tx.hNonDup _ (nd 3))
  have vaultSlot : WithinSlot b.tx 3 (b.tx.slotPtr 3) 253 := slot_base_span (by simp [slotSize, kConst.1])
  have vaultValid := FrameAuto.slot_spanValid vaultSlot (nd 3)
  have vaultSame := tailFrame.accMemUnchanged vaultValid fun _ hv hw => not_inSpan_of_spansDisjoint
    (slots_disjoint (slot_data_span (nd 0) (Nat.le_trans fit (Nat.le_add_right ..))) vaultSlot (by decide) (nd 0)
      (nd 3)) hv hw
  have hdPost : (commitTx c0 metas signers sPost).accts w.dexKey = some (postAcct b.tx sPost 0) := dKey ▸ dRead.lookup
  have vLen : (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat = 165 := by
    rw [← vaultSame.readU64 (off := ABI.accDataLenOffset) vaultValid (by decide), len, kConst.2.1]
  have dataValid := FrameAuto.slot_spanValid (slot_data_span (w := 165) (nd 3) (by simp [kConst.1])) (nd 3)
  have same := vaultSame.subspan vaultValid (off := 88) (subSz := 165) (by decide)
  have vBound : (AccountView.dataPtr (b.tx.slotPtr 3)).toNat +
      (sPost.readU64 (b.tx.slotPtr 3 + ABI.accDataLenOffset)).toNat < 2 ^ 64 := by omega
  have vMint := (readChainAcctFromSlot_readPubkey sPost w.vaultKey _ (b.tx.acct 3).executable 0 (by omega) vBound).trans
    ((same.readPubkey (off := 0) dataValid (by decide)).symm.trans mint)
  have vAmount := (readChainAcctFromSlot_readU64 sPost w.vaultKey _ (b.tx.acct 3).executable 64 (by omega)
    (by omega)).trans ((same.readU64 (off := 64) dataValid (by decide)).symm.trans bal)
  have vClose := (readChainAcctFromSlot_readU32 sPost w.vaultKey _ (b.tx.acct 3).executable 129 (by omega) vBound).trans
    ((same.readU32 (off := 129) dataValid (by decide)).symm.trans close)
  let D : Pubkey → Prop := fun k => k = w.dexKey ∨ k = w.vaultKey
  have frame := TypedSimpleWire.accountFrame_of_avoid (p := w.progId) (D := D) hB (W4.trans tailFrame)
    fun j hj hnd clean x hx write => by
      rcases write with (h | h) | h
      · exact TypedSimpleWire.lamports_disj_inSlotHeaderOrData b.tx (nd 1) j hj hnd x hx h
      · exact TypedSimpleWire.disj_of_inDirtySlots b.tx D (dirty := [3]) (fun i hi => Or.inr ((congrArg b.tx.key
          (Fin.ext (List.mem_singleton.mp hi))).trans vKey)) j hj hnd clean x hx
          ⟨3, by decide, nd 3, TypedSimpleWire.withinSlot_full hVault h⟩
      · exact TypedSimpleWire.disj_of_inDirtyDataSlots b.tx D (dirty := [0]) (fun i hi => Or.inl ((congrArg b.tx.key
          (Fin.ext (List.mem_singleton.mp hi))).trans dKey)) j hj hnd clean x hx
          (TypedSimpleWire.inDirtyDataSlots_sub b.tx (nd 0) (List.mem_singleton_self _) fit h)
  have excludes (S : Nat) (R : ByteArray → Prop) (hS : S ≠ 0 ∧ S ≠ Dex.size.toNat ∧ S ≠ 165)
      (before : ∀ k a, c0.accts k = some a → ¬ (a.owner = w.progId ∧ a.data.size = S ∧ R a.data)) (k : Pubkey)
      (a' : ChainAcct) (hk : (commitTx c0 metas signers sPost).accts k = some a')
      (hP : a'.owner = w.progId ∧ a'.data.size = S ∧ R a'.data) : False := by
    by_cases h : D k
    · rcases h with rfl | rfl
      · exact hS.2.1 (hP.2.1.symm.trans (Option.some.inj (hk.symm.trans hdPost) ▸ dSize))
      · exact hS.2.2 (hP.2.1.symm.trans (Option.some.inj (hk.symm.trans hvPost) ▸
          (readChainAcctFromSlot_size ..).trans vLen))
    · cases hOld : c0.accts k with
      | none => exact hS.1 (hP.2.1.symm.trans (TypedSimpleWire.AccountFrame.absent frame k h hOld a' hk).2)
      | some old =>
        obtain ⟨kept, hKept, hOwner, hData⟩ := TypedSimpleWire.AccountFrame.present frame k old h hOld
        cases Option.some.inj (hKept.symm.trans hk)
        exact before k old hOld ⟨hOwner ▸ hP.1, hData ▸ hP.2.1, hData ▸ hP.2.2⟩
  obtain ⟨noMarket, noPortfolio⟩ :
      (∀ k a, (commitTx c0 metas signers sPost).accts k = some a → ¬ IsMktAcct w.progId a) ∧
      ∀ k a, (commitTx c0 metas signers sPost).accts k = some a → ¬ IsPflAcct w.progId a :=
    ⟨excludes _ (fun d => (Market.readBytes d).magic = MAGIC_MARKET) (by decide) noMarket0,
      excludes _ (fun d => (PortfolioHeader.readBytes d).magic = MAGIC_PORTFOLIO) (by decide) noPortfolio0⟩
  obtain ⟨mint3, mint4, hd, hv⟩ : accKey s3 (b.tx.slotPtr 2) = mintKey ∧
      readPubkey s4 (AccountView.keyPtr (b.tx.slotPtr (2 : Fin 6))) = mintKey ∧ _ ∧ _ :=
    ⟨(keyAt W3 2 (by decide)).trans mKey, (keyAt W4 2 (by decide)).trans mKey,
      TypedSimpleWire.acctOrEmpty_some_eq hdPost, TypedSimpleWire.acctOrEmpty_some_eq hvPost⟩
  have hInv : TypedChainGlobalInvAtFor tp w.progId w.vaultKey (commitTx c0 metas signers sPost) w.dexKey :=
    ⟨postAcct b.tx sPost 0, _, hdPost, ⟨dRead.owner_eq.trans (old ▸ hDOwn), dSize, congrArg Dex.magic dRec⟩,
      (congrArg Dex.vaultPda dRec).trans ((vaultKey W4).trans vKey),
      (congrArg DexBucketsConserved dRec).mpr (rfl : (0 : Nat) = 0), hvPost,
      tok _ ((vaultSame.readPubkey (off := ABI.accOwnerOffset) vaultValid (by decide)).symm.trans own)
        ((readChainAcctFromSlot_size ..).trans vLen)
        ((congrArg S ((readChainAcctFromSlot_byte sPost w.vaultKey _ _ 108 (by omega)).trans
          (same.readU8 (off := 108) dataValid (by decide)).symm)).mpr state),
      vMint.trans (mint3.trans (by rw [dRec, mint4])),
      (readChainAcctFromSlot_readPubkey sPost w.vaultKey _ _ 32 (by omega) vBound).trans
        ((same.readPubkey (off := 32) dataValid (by decide)).symm.trans (auth.trans ((vaultKey W3).trans vKey))),
      (readChainAcctFromSlot_readU32 sPost w.vaultKey _ _ 72 (by omega) vBound).trans
        ((same.readU32 (off := 72) dataValid (by decide)).symm.trans del), dRec ▸ Nat.zero_le _,
      fun k a h ha _ => (noMarket k a h ha).elim, fun k a h ha _ => (noPortfolio k a h ha).elim⟩
  refine ⟨hInv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, noMarket, noPortfolio⟩
  all_goals simp only [hd, hv, dRec, ChainAcct.splMint, ChainAcct.splAmount,
    ChainAcct.splCloseAuthOpt, vMint, mint3, mint4, vAmount, vClose]
  all_goals rfl
/-- A successful InitDex establishes the chain invariant and the initial ledger and vault fields. -/
theorem genesis_initDex_establishes_globalInv (w : TypedWorld) {c0 c1 : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey} (genesis : CleanGenesis w c0 mintKey payer)
    (step : InitDexStep w c0 signers mintKey payer c1) :
    w.Inv c1 ∧ GenesisFields w c1 mintKey := by
  obtain @⟨metas, ix, hCpi, sPost, keys, hB, -, -, hPol, nonempty, opcode, hRun⟩ := step
  obtain ⟨mA, hmA, hmOwn, -⟩ := genesis.mint
  obtain ⟨inv, fields⟩ := genesis_core w (S := (· = 1)) keys hB hPol nonempty opcode hRun ⟨mA, hmA, hmOwn⟩
    genesis.noMarket genesis.noPortfolio (fun _ o z s => ⟨Or.inl ⟨o, z, s⟩, o⟩)
    fun {_ acc _ _ _} hOk hHand hSpLo hSpHi hTokLo hTokNW hTokId hAccLo hAccNW hMintLo hMintNW => by
      have key := keyPtr_toNat_of_lt (a := acc) (by omega)
      obtain ⟨_, _, _, _, own, len, _, mint, auth, bal, state, del, _, frame⟩ :=
        tokenInitializeAccount3_memStackOr hPol hHand hSpLo hSpHi hTokLo hTokNW hTokId hAccLo hAccNW hMintLo
          hMintNW (by omega) (by omega) hOk
      exact ⟨own, len, mint, auth, bal, state, del, closeAuth_zero hPol hOk hHand hSpLo hSpHi hTokLo hTokNW hTokId
        hAccLo hAccNW hMintLo (by omega), frame⟩
  exact ⟨(typedChainGlobalInvAt_v1_iff ..).mp inv, fields⟩
/-- A clean InitDex establishes the finite account sums, with an empty list of live rows. -/
theorem genesis_initDex_establishes_fullInv (w : TypedWorld) {c0 c1 : Chain} {signers : List Pubkey}
    {mintKey payer : Pubkey} (genesis : CleanGenesis w c0 mintKey payer)
    (step : InitDexStep w c0 signers mintKey payer c1) :
    TypedChainSums.TypedChainFullInvAt w.progId w.vaultKey c1 w.dexKey :=
  let ⟨inv, fields⟩ := genesis_initDex_establishes_globalInv w genesis step
  ⟨inv, TypedChainSums.TypedChainBucketSumsConserved.of_empty (fun k a h => fields.noPortfolio k a h.1 h.2.1)
    (fun k a h => fields.noMarket k a h.1 h.2.1) fields.capital
    (by simp [TypedChainSums.dexMarketCredit, fields.insurance, fields.buffer, fields.rewards])⟩
/-- Every subsequent Agave trace with vault seed coverage preserves invariants, authorities and frozen rules. -/
theorem from_genesis_initDex_agaveTrace_preserves_globalInv (w : TypedWorld) {c0 c1 cN : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey} (genesis : CleanGenesis w c0 mintKey payer)
    (step : InitDexStep w c0 signers mintKey payer c1) {trace : w.AgaveTrace c1 cN}
    (scope : VaultScopedTrace w trace) : w.Inv cN ∧ TypedChainGlobalInv cN w.dexKey ∧ w.Frozen c1 cN := by
  obtain ⟨inv, frozen⟩ := TypedComposition.programAgaveTrace_preserves_globalInv w scope
    (genesis_initDex_establishes_globalInv w genesis step).1
  exact ⟨inv, TypedChainGlobalInvAt.toInv inv, frozen⟩
/-- A successful InitDex establishes the chain invariant and the initial ledger and vault fields. -/
theorem genesis_initDex_token2022_establishes_globalInv (w : TypedWorld) {c0 c1 : Chain}
    {signers : List Pubkey} {mintKey payer : Pubkey} (genesis : CleanToken2022Genesis w c0 mintKey payer)
    (step : Token2022InitDexStep w c0 signers mintKey payer c1) :
    TypedToken2022GlobalInvAt w.progId w.vaultKey c1 w.dexKey ∧ GenesisFields w c1 mintKey := by
  obtain @⟨metas, ix, hCpi, sPost, keys, hB, -, -, hp, nonempty, opcode, hRun⟩ := step
  obtain ⟨mA, hmA, hmOwn, -⟩ := genesis.mint
  exact genesis_core w (S := fun x => x = 1 ∨ x = 2) keys hB hp.toAgave nonempty opcode hRun ⟨mA, hmA, hmOwn⟩
    genesis.noMarket genesis.noPortfolio (fun a o z s => (isCollateralTokenFor_2022_iff a).mpr ⟨o, z, s⟩)
    fun hOk hHand hSpLo hSpHi hTokLo hTokNW hTokId hAccLo hAccNW hMintLo hMintNW =>
      init22_readback hp hOk hHand hSpLo hSpHi hTokLo hTokNW hTokId hAccLo hAccNW hMintLo (by omega)
namespace Token2022FixtureGenesis
open Percolator.Verify.Token2022InitFixture
/-- Concrete 275-byte, three-extension test-92 initialization establishes both genesis guarantees. -/
theorem test92_token2022_genesis_establishes_globalInv :
    ∃ t, Token2022InitDexStep concreteTypedWorld chain [payerKey] mintKey payerKey
      (commitTx chain metas [payerKey] t) ∧
      TypedToken2022GlobalInvAt concreteTypedWorld.progId concreteTypedWorld.vaultKey
        (commitTx chain metas [payerKey] t) concreteTypedWorld.dexKey ∧
      GenesisFields concreteTypedWorld (commitTx chain metas [payerKey] t) mintKey := by
  obtain ⟨t, step, _⟩ := test92_token2022_genesis_step_exists
  exact ⟨t, step, genesis_initDex_token2022_establishes_globalInv
    concreteTypedWorld test92_clean_token2022_genesis step⟩
end Token2022FixtureGenesis
end Percolator.Verify.AbstractGenesisReachable
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractGenesisReachable."
