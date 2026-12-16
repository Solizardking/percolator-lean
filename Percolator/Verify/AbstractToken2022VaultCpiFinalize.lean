import Percolator.Verify.AbstractToken2022VaultCpiExtFrame
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Guard
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
private theorem sub344 {a s : UInt64} {n : Nat} (h : a.toNat + n = s.toNat) (ha : 344 ≤ a.toNat) (k : UInt64)
    (hk : k.toNat = 344 + n) : a - 344 = s - k := by
  apply UInt64.toNat_inj.mp
  have : (344 : UInt64).toNat = 344 := rfl
  rw [u64_sub_toNat_noWrap (by omega), u64_sub_toNat_noWrap (by omega)]
  omega
private theorem dirty01_frame {b : Slots c metas signers ix pid} {s t : SvmState} {dirty : List (Fin 7)}
    (fr : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) {x : Ptr}
    (hx : ACC_MEM_LO.toNat ≤ x.toNat) (h : ¬ b.inDirtyDataSlots [0, 1] x) : t.mem x = s.mem x :=
  fr x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat) hx),
    fun ⟨i, hi, hn, hp⟩ => h ⟨i, List.map_subset (f := Fin.val) sub hi, hn, hp⟩⟩)
theorem tokenTransferChecked_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {s0 t : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (_hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () t) :
    t.stackSp = s0.stackSp - 376 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) ≠ pid) := by
  obtain ⟨a, sA, hASpEq, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hExec⟩ :=
    unsigned_prep_sA b hSpLo hSpHi run
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, _⟩ := mirrorExecTransferChecked_ext_frame b nd hne hmSrc hmDst haD
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  exact ⟨hSp.trans (sub344 hASpEq hALo 376 rfl), hH, hC, hFr, hKeep, hGuard⟩
theorem tokenTransferCheckedSigned_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hne : src ≠ dst) (hmSrc : mint ≠ src) (hmDst : mint ≠ dst)
    (haD : auth = src ∨ (auth ≠ src ∧ auth ≠ dst))
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hPriv : s0.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hSeedLo : ACC_MEM_LO.toNat ≤ keySeedPtr.toNat) (hSeedNW : keySeedPtr.toNat + 32 < 2 ^ 64)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () t) :
    t.stackSp = s0.stackSp - 448 ∧ t.cpiHandler = s0.cpiHandler ∧ t.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        t.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner t (b.slotPtr j.val) ≠ pid) ∧
    (b.key auth ∉ signers →
      pdaDerive (pda3SeedsBytes tagU32 (readPubkey s0 keySeedPtr) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key auth)) := by
  obtain ⟨a, sA, hASpEq, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hPdaBuf, hExec⟩ :=
    signed_prep_sA b hSpLo hSpHi run
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, hSignedPda⟩ := mirrorExecTransferChecked_ext_frame b nd hne hmSrc hmDst haD
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  refine ⟨hSp.trans (sub344 hASpEq hALo 448 rfl), hH, hC, hFr, hKeep, hGuard, fun hNotMem => ?_⟩
  obtain ⟨_, sPrep, hPrepAbv, hPrepA, hSeeds⟩ := hSignedPda
    ((Bool.not_eq_true _).mp (mt (callerFlags b nd auth hPriv).1.mp hNotMem))
  have hBufPrep : Pda3BufAt sPrep (a + 32) tagU32 keySeedPtr bump :=
    pda3Buf_transfer (by omega) (fun x hx => hPrepA x (by
        unfold inSpanNat at hx
        omega)) hPdaBuf
  have hAuthInfo := b.slot_info (nd auth)
  have hKeyPtr := keyPtr_toNat_of_lt (a := b.slotPtr auth.val) (by omega)
  have hDerive := (pda3_derive_from_buf (s := sPrep) (s0 := s0) (by omega) (by omega) hSeedLo hSeedNW
    (by omega) (by omega) hPrepAbv hBufPrep (hCaller ▸ hSeeds)).1
  rwa [show readPubkey s0 (AccountView.keyPtr (b.slotPtr auth.val)) = b.key auth from
    (b.slot_hdr_info_of_unchanged (nd auth) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd auth))).1] at hDerive
private theorem tok22Keep_of_mem {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {i : Fin 7} {post : SvmState}
    (hAg : ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x) :
    (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
      a'.owner = Pubkey.zero ∧ a'.data.size = 0) := by
  have hInfo := b.slot_info (nd i)
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hdp := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  change (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 at hdp
  have hDlen : post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = UInt64.ofNat (b.acct i).data.size :=
    (readU64_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inr (by
      unfold inSpan at hx
      unfold inSpanNat
      have : (8 : UInt64).toNat = 8 := rfl
      exact ⟨hx.1, by omega⟩))).trans hInfo.2.2.2.2.2.2.1
  have hOwn : accOwner post (b.slotPtr i.val) = (b.acct i).owner :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx => hAg x (Or.inl hx)).trans hInfo.2.2.2.2.1
  have hLenNat : (post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = (b.acct i).data.size :=
    (congrArg UInt64.toNat hDlen).trans (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  rcases hw : metaIsWritable metas (b.key i) with _ | _
  · have hro := commitTx_readOnly_eq c metas signers post hw
    exact ⟨fun a ha => ⟨a, hro.trans ha, rfl, rfl⟩,
      fun hNone a' ha' => nomatch hNone.symm.trans (hro.symm.trans ha')⟩
  have rd := TxCommitFrame.readback_of_fields ⟨nd i, hw⟩ hOwn hLenNat
  refine ⟨fun a ha => ?_, fun hNone a' ha' => ?_⟩
  · have hEqA : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
    refine ⟨_, rd.lookup, rd.owner_eq.trans (congrArg ChainAcct.owner hEqA), ?_⟩
    rw [← hEqA, rd.data_eq]
    refine byteArray_ext_of_read_eq (readByteArray_size _ _ _) fun j hj => ?_
    have hj' : j < (b.acct i).data.size := Nat.lt_of_lt_of_eq hj (readByteArray_size _ _ _)
    have hNW := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := j) (by omega)
    rw [byteArrayRead_readByteArray post _ _ j hj']
    exact (hAg _ (Or.inr ⟨by omega, by omega⟩)).trans
      ((ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data j hj')
  · have hSz0 : (b.acct i).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    have hOwn0 : (b.acct i).owner = Pubkey.zero := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    cases ha'.symm.trans rd.lookup
    exact ⟨rd.owner_eq.trans hOwn0, rd.data_size_eq.trans hSz0⟩
theorem finalizeTok22 {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {post : SvmState}
    (htok22 : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
    (frSlots : FrameSlots b src dst b.sPre post)
    (hKeep : ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      ∀ x : Ptr,
        (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
          inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
        post.mem x = b.sPre.mem x)
    (hGuard : Token2022RuntimeGuard pid hCpi →
      ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId → accOwner post (b.slotPtr i.val) ≠ pid)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au hCpi post := by
  have hc : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (Dex.read post (b.dataPtr 0)) := hd ▸ preserve
  have dp : Dex.readBytes (b.acct 0).data = Dex.read b.sPre (b.dataPtr 0) := Dex.readBytes_eq_read_pre b (nd 0) d.fits
  have different {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have rbD := core_readback_slots b nd frSlots (different (i := 0) (by decide) hsrcN)
    (different (i := 0) (by decide) hdstN) d.writable
  have rbA := core_readback_slots b nd frSlots (different (i := 1) (by decide) hsrcN)
    (different (i := 1) (by decide) hdstN) a.writable
  let d' := (commitTx c metas signers post).acctOrEmpty (b.key 0)
  let a' := (commitTx c metas signers post).acctOrEmpty (b.key 1)
  have hdr : Dex.readBytes d'.data = Dex.read post (b.dataPtr 0) := rbD.readStruct (svm_codec Dex) d.fits
  have dexRead := hdr.trans (hd.trans (congrArg du dp.symm))
  have stRead := (rbA.readStruct codec a.fits).trans (ha.trans (congrArg au (a.readPre codec (nd 1)).symm))
  have conRead (hOld : Conserves (Dex.readBytes (b.acct 0).data)) : Conserves (Dex.readBytes d'.data) :=
    hdr ▸ hc (dp ▸ hOld)
  refine ⟨⟨Or.inr htok22, frSlots, ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, dexRead⟩,
    fun h => ⟨d', rbD.lookup, rbD.owner_eq, rbD.data_size_eq, conRead h⟩,
    ⟨a', rbA.lookup, rbA.owner_eq, rbA.data_size_eq, stRead⟩,
    fun hSpl => absurd (hSpl.symm.trans htok22) (by decide),
    fun _ i hi hNot22 => tok22Keep_of_mem nd (hKeep i hi hNot22), ?_,
    fun k old h0 h1 hs hd hk => ⟨old, (other_slots b frSlots h0 h1 hs hd).1 old hk, rfl, rfl⟩,
    fun k h0 h1 hs ht => (other_slots b frSlots h0 h1 hs ht).2⟩,
    fun hSpl => absurd (hSpl.symm.trans htok22) (by decide)⟩
  intro _ hGuard' i hi hOwn22 a' ha'
  rcases hw : metaIsWritable metas (b.key i) with _ | _
  · rw [commitTx_readOnly_eq c metas signers post hw] at ha'
    exact fun eqPid => hNe22 (eqPid.symm.trans (AgaveAuto.acctOrEmpty_eq_of_lookup ha' ▸ hOwn22))
  · rw [Option.some.inj (ha'.symm.trans (commitTx_writable_at_slot c metas signers post hw
      (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i (nd i)))), readChainAcctFromSlot_owner]
    exact hGuard hGuard' i hi hOwn22
theorem dirty01_preserves_tokSlot (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s t : SvmState} {dirty : List (Fin 7)}
    (tail : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      t.mem x = s.mem x := by
  have hi := b.slot_info (nd i)
  have hclean : i ∉ dirty := fun h => hiN (List.mem_map_of_mem (sub i h))
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have h32v : (32 : UInt64).toNat = 32 := rfl
  have hsl : FrameAuto.slotSize b i = 88 + (b.acct i).data.size + 10240 := rfl
  have hsz : (UInt64.ofNat (8 + (b.acct i).data.size)).toNat = 8 + (b.acct i).data.size := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rintro x (hx | hx)
  · exact (AgaveAuto.cleanSlot_unchanged tail (w := 32) ⟨by omega, by omega⟩ (nd i) hclean x hx).symm
  · exact (AgaveAuto.cleanSlot_unchanged tail (w := UInt64.ofNat (8 + (b.acct i).data.size))
      ⟨by omega, by omega⟩ (nd i) hclean x ⟨hx.1, hsz.symm ▸ hx.2⟩).symm
theorem accOwner_eq_of_dirty01 (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1]) {s : SvmState} {dirty : List (Fin 7)}
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1]) :
    accOwner s (b.slotPtr i.val) = (b.acct i).owner := by
  have hiInfo := b.slot_info (nd i)
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
    dirty01_preserves_tokSlot b nd hiN pre sub x (Or.inl hx)).trans hiInfo.2.2.2.2.1
theorem deposit_slots_frame (b : Slots c metas signers ix pid)
    {t post : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → t.mem x = b.sPre.mem x)
    {dirty : List (Fin 7)} (tail : MemStackOr t post (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameSlots b 3 5 b.sPre post := by
  intro x hx h
  exact (dirty01_frame tail sub hx (not_or.mp h).1).trans (hFr x hx (not_or.mp h).2)
theorem withdraw_slots_frame (b : Slots c metas signers ix pid) {src dst : Fin 7} {s post : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → post.mem x = s.mem x)
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    (sub : ∀ n ∈ dirty, n ∈ [0, 1]) : FrameSlots b src dst b.sPre post := fun x hx h =>
  (hFr x hx (not_or.mp h).2).trans (dirty01_frame pre sub hx (not_or.mp h).1)
theorem xfer_slots_keeps_state {α : Type} (codec : TypedStructCodec α)
    {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {s t : SvmState}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (d : StateSlot b i codec.size) (hs : i ≠ src) (ht : i ≠ dst) :
    codec.read t (b.dataPtr i.val) = codec.read s (b.dataPtr i.val) :=
  codec.read_local d.span (clean_of_dirtySlots2 nd hFr
    (FrameAuto.slot_data_span (nd i) (Nat.le_trans d.fits (Nat.le_add_right _ _))) hs ht)
theorem pda_from_dex_key {b : Slots c metas signers ix pid} {s : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 0 = true) (frame : MemStackOr b.sPre s (TxCommitFrame.dirtyData b dirty))
    {src : Fin 7} {bump : UInt8}
    (hpda : b.key src ∉ signers → pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (accKey s (b.slotPtr 0)) bump)
        (pubkeyToBytes pid) = pubkeyToBytes (b.key src)) : b.key src ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) = pubkeyToBytes (b.key src) :=
  fun hn => ⟨bump, (b.slot_hdr_info_of_unchanged nd (b.hdr_unchanged_of_inDirtyDataSlots frame nd)).1 ▸ hpda hn⟩
abbrev legLayout := ArrayLayout.ofTypedStructArray portfolioLayout (by decide)
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
