import Percolator.Verify.AbstractVaultSpecsFresh
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Verify.AbstractToken2022VaultCpi
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
theorem empty_frame_read {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} {i : Fin 7} {s t : SvmState}
    (h : MemStackOr s t (TxCommitFrame.dirtyData b [])) (hv : SpanValid (b.dataPtr i.val) codec.size) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  stackOnly_preserves_readStruct codec (h.weaken fun _ ⟨_, hi, _, _⟩ => List.not_mem_nil hi) hv
/-! ## General (native / delegated / any-state) SPL transfer layer -/
svm_struct VaultTokenFields where
  | mint : pubkey @ 0
  | wallet : pubkey @ 32
  | amount : u64 @ 64
  | delegateOpt : u32 @ 72
  | closeOpt : u32 @ 129
  | state : u8 @ 108
/-- The SPL receipt together with its interpretation at the serialized account keys. -/
structure TokenEffectGen (b : Slots c metas signers ix pid)
    (src dst mint auth : Fin 7) (amount : UInt64) (s t : SvmState) : Prop where
  spl : SplTransferPostGen s t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val) amount
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcWritable : metaIsWritable metas (b.key src) = true
  dstWritable : metaIsWritable metas (b.key dst) = true
  srcOwner : (b.acct src).owner = splTokenProgId
  dstOwner : (b.acct dst).owner = splTokenProgId
  mintKey : accKey s (b.slotPtr mint.val) = b.key mint
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcRead : VaultTokenFields.read s (b.dataPtr src.val) = VaultTokenFields.readBytes (b.acct src).data
  dstRead : VaultTokenFields.read s (b.dataPtr dst.val) = VaultTokenFields.readBytes (b.acct dst).data
  distinct : accKey s (b.slotPtr src.val) ≠ accKey s (b.slotPtr dst.val)
  auth : (b.acct src).splOwner = b.key auth ∨ (b.acct src).splDelegateOpt = 1
private theorem xfer_core (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7}
    {s t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (priv : s.callerSlotPrivileges = b.sPre.callerSlotPrivileges) (hsrc : src ∉ dirty) (hdst : dst ∉ dirty)
    {amount : UInt64} {h : VerifyCpiHandler} (hne : src ≠ dst)
    (post : SplTransferPostGen {s with cpiHandler := h} t (b.slotPtr src.val) (b.slotPtr mint.val) (b.slotPtr dst.val)
      (b.slotPtr auth.val) amount) : TokenEffectGen b src dst mint auth amount s t := by
  have post : SplTransferPostGen s t _ _ _ _ amount := { post with effect := post.effect }
  obtain ⟨hSW, hDW, hSO, hDO, hSL, hDL, _, _, ms, md⟩ := post.pre
  have slotHdr i := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  have side (i : Fin 7) (clean : i ∉ dirty) (len : s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
      (mintEq : readPubkey s (b.dataPtr i.val) = accKey s (b.slotPtr mint.val)) : (b.acct i).data.size = 165 ∧
        VaultTokenFields.read s (b.dataPtr i.val) = VaultTokenFields.readBytes (b.acct i).data ∧
        (b.acct i).splMint = b.key mint := by
    have sz := (AgaveAuto.readAccDataLen_of_dataFrame pre (nd i)).symm.trans (congrArg UInt64.toNat len)
    have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := sz ▸ by decide
    have inside := FrameAuto.slot_data_span (nd i) (Nat.le_trans fit (Nat.le_add_right _ _))
    have rd := (VaultTokenFields.read_eq_of_mem_agree (FrameAuto.slot_spanValid inside (nd i))
      (AgaveAuto.cleanSlot_unchanged pre inside (nd i) clean)).trans
      (VaultTokenFields.readBytes_eq_read_pre b (nd i) fit).symm
    exact ⟨sz, rd, (congrArg VaultTokenFields.mint rd).symm.trans
      (by simpa [VaultTokenFields.read] using mintEq.trans (slotHdr mint).1)⟩
  obtain ⟨szS, rS, mS⟩ := side src hsrc hSL ms
  obtain ⟨szD, rD, mD⟩ := side dst hdst hDL md
  have distinct := (slotHdr src).1 ▸ (slotHdr dst).1 ▸ b.key_ne hne (nd src) (nd dst)
  refine ⟨post, szS, szD, (callerFlags b nd src priv).2.mp hSW, (callerFlags b nd dst priv).2.mp hDW,
    (slotHdr src).2.1.symm.trans hSO, (slotHdr dst).2.1.symm.trans hDO, (slotHdr mint).1, mS, mD, rS, rD, distinct, ?_⟩
  exact (post.distinct distinct).1.imp (fun h => (congrArg VaultTokenFields.wallet rS).symm.trans
    (h.trans (slotHdr auth).1)) ((congrArg VaultTokenFields.delegateOpt rS).symm.trans ·)
theorem transfer_effect_user (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (htok : b.key 6 = splTokenProgId) (policy : CpiPolicyAgave pid hCpi) {amount : UInt64} {dec : UInt8}
    {t : SvmState} (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec (b.sPreCpi hCpi) = .ok () t) :
    TokenEffectGen b 3 5 4 2 amount b.sPre t := by
  have pre : MemStackOr b.sPre (b.sPreCpi hCpi) (TxCommitFrame.dirtyData b []) := fun _ _ => rfl
  have ctx := AgaveAuto.TransferContext.of_bundle ⟨6, 3, 4, 5, 2, nd 6, nd 3, nd 4, nd 5, nd 2, by decide, htok⟩ pre
  have post := spl_transfer_checked_postgen_spec (show CpiPolicyAgave (bytesToPubkey (pubkeyToBytes pid)) hCpi from
    (bytesToPubkey_pubkeyToBytes pid).symm ▸ policy) ⟨show 376 ≤ STACK_MEM_HI.toNat by decide, Nat.le_refl _⟩
    (TransferGeometry.of_context ctx).1 (fun _ => ctx.disjoint) run
  exact xfer_core b nd (s := b.sPre) (h := hCpi) (dirty := []) (fun _ _ => rfl) rfl (by decide) (by decide)
    (by decide) post.1
theorem transfer_effect_signed (b : Slots c metas signers ix pid)
    (nd : ∀ i, b.nonDup i = true) {src dst mint auth : Fin 7} (hne : src ≠ dst) (htok : b.key 6 = splTokenProgId)
    {s t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (hsrc : src ∉ dirty) (hdst : dst ∉ dirty) {lens : UInt64 → Option UInt64}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges lens s)
    {amount : UInt64} {dec : UInt8} {bump : UInt8}
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val)
      (b.slotPtr mint.val) (b.slotPtr dst.val) (b.slotPtr auth.val)
      amount dec TAG_DEX_VAULT (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () t) :
    TokenEffectGen b src dst mint auth amount s t ∧ (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (readPubkey s (AccountView.keyPtr (b.slotPtr 0))) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨_, hCpiS, hCaller, hPriv, -, room⟩ := signer
  have ctx := AgaveAuto.TransferContext.of_bundle
    ⟨6, src, mint, dst, auth, nd 6, nd src, nd mint, nd dst, nd auth, hne, htok⟩ pre
  have info := b.slot_info (nd 0)
  have key := keyPtr_toNat_of_lt (a := b.slotPtr (0 : Fin 7).val) (by omega)
  obtain ⟨post, _, priv, _⟩ := spl_transfer_checked_signed_postgen_spec
    (by rwa [hCpiS, hCaller, bytesToPubkey_pubkeyToBytes]) room
    (TransferGeometry.of_context ctx).1 (key ▸ Nat.le_trans info.1 (Nat.le_add_right _ 8)) (b.keyPtr_spanValid (nd 0)).2
    (fun _ => ctx.disjoint) run
  refine ⟨xfer_core b nd (h := s.cpiHandler) pre hPriv hsrc hdst hne post, fun hn => ?_⟩
  have hKey (j : Fin 7) := (b.slot_hdr_info_of_unchanged (nd j) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd j))).1
  have go (j : Fin 7) (heq : accKey s (b.slotPtr j.val) = accKey s (b.slotPtr auth.val)) := Bool.eq_false_of_ne_true
    (mt (callerFlags b nd j hPriv).1.mp (((hKey j).symm.trans (heq.trans (hKey auth))) ▸ hn))
  exact hKey auth ▸ hCaller ▸ (priv.2.2 (by simpa using ⟨go src, go mint, go dst, go auth rfl⟩)).1
abbrev FrameGen (b : Slots c metas signers ix pid) (src dst : Fin 7) (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ SplTransferFootprintGen (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    t.mem x = s.mem x
private theorem mintMagic (a : ChainAcct) : a.splMint.w0.toUInt32 = byteArrayReadU32 a.data 0 := by
  change ((byteArrayReadU32 a.data 0).toUInt64 ||| ((byteArrayReadU32 a.data 4).toUInt64 <<< 32)).toUInt32 = _
  simp [← UInt32.toBitVec_inj, UInt64.toBitVec_toUInt32]
theorem tok_commit (b : Slots c metas signers ix pid) {i mint : Fin 7} (nd : b.nonDup i = true)
    {post t : SvmState} (hz : (b.acct i).data.size = 165) (hw : metaIsWritable metas (b.key i) = true)
    (length : t.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165)
    (owner : accOwner t (b.slotPtr i.val) = (b.acct i).owner) (mintT : splMint t (b.slotPtr i.val) = b.key mint)
    (mintPre : (b.acct i).splMint = b.key mint) (wallet : splOwner t (b.slotPtr i.val) = (b.acct i).splOwner)
    (state : splState t (b.slotPtr i.val) = 1) (header : AccMemUnchanged post t (b.slotPtr i.val) 253) :
    ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧ a'.owner = (b.acct i).owner ∧ a'.data.size = 165 ∧
      a'.splMint = b.key mint ∧ a'.splOwner = (b.acct i).splOwner ∧ a'.splState = 1 ∧
      byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct i).data 0 ∧
      a'.splDelegateOpt = t.readU32 (b.dataPtr i.val + 72) ∧ a'.splAmount = splBalance t (b.slotPtr i.val) ∧
      a'.splCloseAuthOpt = t.readU32 (b.dataPtr i.val + 129) := by
  have valid := FrameAuto.slot_spanValid (slotPrefix (b := b) (i := i) (w := 253)) nd
  have len := (header.readU64 (off := ABI.accDataLenOffset) valid (by decide)).trans length
  have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ ((header.readPubkey (off := ABI.accOwnerOffset) valid
    (by decide)).trans owner) ((congrArg UInt64.toNat len).trans hz.symm)
  have fit : VaultTokenFields.size.toNat ≤ (b.acct i).data.size := hz ▸ by decide
  have fields := (rd.readStruct (svm_codec VaultTokenFields) fit).trans (VaultTokenFields.read_eq_of_mem_agree
    (FrameAuto.slot_spanValid (FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)) nd)
    (header.subspan (off := ABI.accDataOffset) valid (by decide)).symm)
  have postMint := (congrArg VaultTokenFields.mint fields).trans mintT
  exact ⟨_, rd.lookup, rd.owner_eq, rd.data_size_eq.trans hz, postMint,
    (congrArg VaultTokenFields.wallet fields).trans wallet, (congrArg VaultTokenFields.state fields).trans state,
    (mintMagic _).symm.trans ((congrArg (·.w0.toUInt32) (postMint.trans mintPre.symm)).trans (mintMagic _)),
    congrArg (·.delegateOpt) fields, congrArg (·.amount) fields, congrArg (·.closeOpt) fields⟩
theorem eff_frame_slots {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) :
    ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x :=
  TxCommitFrame.transfer_slotFrame (nd src) (nd dst) eff.spl.frame
theorem frameGen_to_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} {s t : SvmState} (frame : FrameGen b src dst s t) : FrameSlots b src dst s t := by
  intro x hlo hx
  simpa using TxCommitFrame.transfer_slotFrame (nd src) (nd dst) (sAfter := t)
    (sMid := {s with mem := fun y => if y = x then s.mem y else t.mem y})
    (fun y hy hn => by simpa using fun (e : y = x) => frame y hy (not_or.mpr ⟨e ▸ mt .inl hx, hn⟩)) x hlo (mt .inr hx)
theorem finalizeGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint auth : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post s t : SvmState}
    (htok : b.key 6 = splTokenProgId)
    (eff : TokenEffectGen b src dst mint auth amount s t) (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frame : FrameGen b src dst b.sPre post)
    (sameSrc : ∀ x, inSpanNat (b.slotPtr src.val) 253 x → post.mem x = t.mem x)
    (sameDst : ∀ x, inSpanNat (b.slotPtr dst.val) 253 x → post.mem x = t.mem x)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au hCpi post := by
  have hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)) := hd ▸ preserve
  have dp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := Dex.readBytes_eq_read_pre b (nd 0) d.fits
  have frSlots := frameGen_to_slots b nd frame
  have rb (i : Fin 7) (hi : i.val ∈ [0, 1]) := core_readback_slots b nd frSlots (i := i)
    (fun h => hsrcN (h ▸ hi)) (fun h => hdstN (h ▸ hi))
  have rbD := rb 0 (by decide) d.writable
  have rbA := rb 1 (by decide) a.writable
  have hdr := rbD.readStruct (svm_codec Dex) d.fits
  obtain ⟨s', hsc, hso, hssz, hsm, hsw, hss, hsmg, hsd, hsa, hsx⟩ := tok_commit b (nd src) eff.srcSize eff.srcWritable
    eff.spl.srcLen (eff.spl.srcOwner.trans eff.srcOwner.symm) (eff.spl.srcMint.trans eff.mintKey) eff.srcMintPre
    (eff.spl.srcOwnerKept.trans (congrArg VaultTokenFields.wallet eff.srcRead)) eff.spl.srcState sameSrc
  obtain ⟨d2, hdc2, hdo2, hdsz2, hdm, hdw, hds, hdmg, hdd, hda, hx⟩ := tok_commit b (nd dst) eff.dstSize eff.dstWritable
    eff.spl.dstLen (eff.spl.dstOwner.trans eff.dstOwner.symm) (eff.spl.dstMint.trans eff.mintKey) eff.dstMintPre
    (eff.spl.dstOwnerKept.trans (congrArg VaultTokenFields.wallet eff.dstRead)) eff.spl.dstState sameDst
  obtain ⟨_, funded, noOverflow, debit, credit⟩ := eff.spl.effect.2.resolve_left (eff.distinct ∘ And.left)
  rw [show splBalance s (b.slotPtr src.val) = _ from congrArg VaultTokenFields.amount eff.srcRead] at funded debit
  rw [show splBalance s (b.slotPtr dst.val) = _ from congrArg VaultTokenFields.amount eff.dstRead] at noOverflow credit
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have kept i hi := closeAuth_kept b (i := i) (nd src) (nd dst) (fun e => eff.distinct (e ▸ rfl)) hi eff.spl.frame
  have stRead := (rbA.readStruct codec a.fits).trans (ha.trans (congrArg au (a.readPre codec (nd 1)).symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) := (congrArg Conserves hdr).mpr (hc (dp ▸ hOld))
  refine ⟨?_, fun _ => ⟨hd, ha, hc, ⟨_, rbD.lookup, dexRead⟩, fun h => ⟨_, rbD.lookup, conRead h⟩,
    ⟨_, rbA.lookup, stRead⟩, ⟨s', hsc, funded, hsa.trans debit⟩, ⟨d2, hdc2, noOverflow, hda.trans credit⟩,
    fun k a h0 h1 hs ht => (other_slots b frSlots h0 h1 hs ht).1 a⟩⟩
  refine ⟨Or.inl htok, frSlots, ⟨_, rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨_, rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨_, rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    fun _ => ⟨frame, eff.srcSize, eff.dstSize, eff.srcOwner, eff.dstOwner, eff.srcMintPre, eff.dstMintPre,
      ⟨s', hsc, hso, hssz, hsm, hsw, hss, fun h0 => hsd.trans
        (eff.spl.srcNoDelegate ((congrArg VaultTokenFields.delegateOpt eff.srcRead).trans h0)),
        funded, hsa.trans debit, hsmg, hsx.trans ((kept _ (.inl rfl)).trans (congrArg (·.closeOpt) eff.srcRead))⟩,
      ⟨d2, hdc2, hdo2, hdsz2, hdm, hdw, hds,
        hdd.trans (eff.spl.dstDelegate.trans (congrArg VaultTokenFields.delegateOpt eff.dstRead)),
        noOverflow, hda.trans credit, hdmg, hx.trans ((kept _ (.inr rfl)).trans (congrArg (·.closeOpt) eff.dstRead))⟩⟩,
    fun h22 => absurd (htok.symm.trans h22) (by decide), fun h22 => absurd (htok.symm.trans h22) (by decide),
    fun k old h0 h1 hs hd hk => ⟨old, (other_slots b frSlots h0 h1 hs hd).1 old hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other_slots b frSlots h0 h1 hs ht).2⟩
theorem deposit_frame (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {t post : SvmState} {amount : UInt64} (eff : TokenEffectGen b 3 5 4 2 amount b.sPre t)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameGen b 3 5 b.sPre post ∧
      (∀ x, inSpanNat (b.slotPtr 3) 253 x → post.mem x = t.mem x) ∧
      (∀ x, inSpanNat (b.slotPtr 5) 253 x → post.mem x = t.mem x) := by
  have writes := SlotFrameAuto.writes_mono sub tail
  have clean (i : Fin 7) hc := (AgaveAuto.cleanSlot_unchanged writes (slotPrefix (i := i) (w := 253)) (nd i) hc).symm
  exact ⟨fun x hx h => (writes x fun h' => h (.inl (h'.resolve_left (Nat.not_lt.mpr (Nat.le_trans (by decide) hx)))))
    |>.trans (eff.spl.frame x hx (not_or.mp h).2), clean 3 (by decide), clean 5 (by decide)⟩
theorem withdraw_frame (b : Slots c metas signers ix pid) {src dst mint auth : Fin 7} {s post : SvmState}
    {amount : UInt64} (eff : TokenEffectGen b src dst mint auth amount s post)
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameGen b src dst b.sPre post := fun x hx h =>
  (eff.spl.frame x hx (not_or.mp h).2).trans (SlotFrameAuto.writes_mono sub pre x fun h' =>
    h (.inl (h'.resolve_left (Nat.not_lt.mpr (Nat.le_trans (by decide) hx)))))
theorem xfer_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {s t : SvmState} {amount : UInt64}
    (eff : TokenEffectGen b src dst mint auth amount s t) (d : StateSlot b i codec.size)
    (hs : i ≠ src) (ht : i ≠ dst) : codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  xfer_slots_keeps_state codec nd (eff_frame_slots nd eff) d hs ht
theorem checkedAmount (b : Slots c metas signers ix pid) (len : 9 ≤ UInt64.ofNat ix.size)
    {tail : UInt64 → SolanaM Unit} {t : SvmState}
    (run : (do
      let amount ← loadU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) 1
      SolanaM.require (amount > 0) PErr.invalidParams
      tail amount) (b.sPreCpi hCpi) = .ok () t) :
    0 < byteArrayReadU64 ix 1 ∧ tail (byteArrayReadU64 ix 1) (b.sPreCpi hCpi) = .ok () t := by
  svm_peel_body run
  exact amount_read b len ▸ ⟨hreq, run⟩
theorem pre_gen {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {sz : UInt64} {magic : UInt32} (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hDex : (b.acct 0).data.size = Dex.size.toNat ∧ (b.acct 0).owner = pid ∧
      byteArrayReadU32 (b.acct 0).data 0 = MAGIC_DEX)
    (hState : (b.acct 1).data.size = sz.toNat ∧ (b.acct 1).owner = pid ∧
      byteArrayReadU32 (b.acct 1).data 0 = magic) : PreGen codec b sz magic :=
  ⟨hDex.2.1, hDex.1, hDex.2.2, Dex.readBytes_eq_read_pre b (nd 0) d.fits,
    hState.2.1, hState.1, hState.2.2, a.readPre codec (nd 1), d.present, a.present⟩
abbrev MarketDepositFacts (b : Slots c metas signers ix pid) (post : UInt64 → Prop) : Prop :=
  let amount := byteArrayReadU64 ix 1
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b vaultSlots ∧ 0 < amount ∧ m.dex = b.key 0 ∧
    (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧ post amount
abbrev MarketDepositGeneral (b : Slots c metas signers ix pid) (post : Prop) : Prop :=
  (b.key 6 = splTokenProgId → (b.acct 3).splOwner = b.key 2 ∨ (b.acct 3).splDelegateOpt = 1) ∧
    PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
private abbrev MarketDebitFacts (b : Slots c metas signers ix pid) (slots : TransferSlots)
    (auth : Market → Pubkey) (bucket amount : Market → UInt64) (post : UInt64 → Prop) : Prop :=
  let m := Market.read b.sPre (b.dataPtr 1)
  Authorization b slots ∧ m.dex = b.key 0 ∧ auth m ≠ Pubkey.zero ∧ auth m = b.key 2 ∧
    0 < amount m ∧ amount m ≤ bucket m ∧ post (amount m)
private abbrev MarketDebitGeneral (b : Slots c metas signers ix pid) (vault : Fin 7)
    (amount : UInt64) (post : Prop) : Prop := (b.key vault ∉ signers → ∃ bump : UInt8,
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key vault)) ∧
  amount.toNat ≤ (Dex.readBytes (b.acct 0).data).vaultBalance.toNat ∧
  PreGen (svm_codec Market) b Market.size MAGIC_MARKET ∧ post
structure MarketTransferSpecs (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop where
  creditInsurance : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount})
          (fun m => {m with insurance := m.insurance + amount}) hCpi post ∧
          (Market.readBytes (b.acct 1).data).insurance.toNat + amount.toNat < 2 ^ 64)
  creditBuffer : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDepositFacts b fun amount =>
        MarketDepositGeneral b (PostGen (svm_codec Market) b 3 5 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount})
          (fun m => {m with buffer := m.buffer + amount}) hCpi post ∧
          (Market.readBytes (b.acct 1).data).buffer.toNat + amount.toNat < 2 ^ 64)
  insurance : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDebitFacts b vaultSlots Market.insuranceAuth Market.insurance
          (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount})
          (fun m => {m with insurance := m.insurance - amount}) hCpi post)
  buffer : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid,
        MarketDebitFacts b vaultSlots Market.bufferAuth Market.buffer (fun _ => byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 5 amount (PostGen (svm_codec Market) b 5 3 4 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount})
          (fun m => {m with buffer := m.buffer - amount}) hCpi post)
  reward : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post →
      ∃ b : Slots c metas signers ix pid, MarketDebitFacts b rewardSlots Market.rewardRecipient Market.rewardAccrued
          (fun m => if byteArrayReadU64 ix 1 == 0 then m.rewardAccrued else byteArrayReadU64 ix 1) fun amount =>
        MarketDebitGeneral b 4 amount (VaultResult (svm_codec Market) b 4 5 3 amount
          (fun d => {d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount})
          (fun m => {m with rewardAccrued := m.rewardAccrued - amount}) hCpi post)
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
