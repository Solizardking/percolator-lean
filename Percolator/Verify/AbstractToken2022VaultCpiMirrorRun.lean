import Percolator.Verify.AbstractToken2022VaultCpiResults
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Guard
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
/-- Committed caller readback of one Token-2022 token slot after the mirrored `transferChecked` CPI
    (`off = 104` is the source info, `off = 216` the destination), plus the callee frame outside the footprint. -/
private theorem token2022AccountReadback_of_mirrorPrep
    {dirty : List (Fin 7)} (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth i : Fin 7} {a signersPtr : Ptr} {amount : UInt64} {s0 sA post : SvmState}
    (p : MirrorTransferPrep b src dst mint auth a signersPtr amount hCpi s0 sA post)
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    {off : UInt64} (hi : i = src ∧ off = 104 ∨ i = dst ∧ off = 216)
    (sz : (b.acct i).data.size = 165) (ownerOf : (b.acct i).owner = splToken2022ProgId)
    (mintOf : (b.acct i).splMint = b.key mint) (writable : metaIsWritable metas (b.key i) = true)
    (hClean : ∀ x : Ptr, inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x) :
    Token2022AccountReadback b i mint p.sPrep.mem p.proposedMem
      (tcInfo sA (p.buf + off) (b.slotPtr i.val)) post ∧
    (i = dst → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
      a'.splDelegateOpt = (b.acct i).splDelegateOpt) ∧
    ∀ x, ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x →
      p.proposedMem x = p.sPrep.mem x := by
  have activeOf {off : UInt64} := p.activeOf nd pre (i := i) (off := off)
  obtain ⟨buf, sPrep, proposedMem, inv, _, _, _, _, _, hPrepAbv,
    _, _, _, _, _, _, _, hHandCall,
    _, _, _, hMemPost, _, _, _, hInvInfos, _, _, h22, hop, _⟩ := p
  have bounds := b.slot_info (nd i)
  have hdr := b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))
  obtain ⟨si, mi, di, ai, infos, checks, _, _, _, _, _, patchFrame, metadata, calleePrefix⟩ :=
    token2022_transferChecked_effect h22 hop (cpiPolicyAgaveToken2022_agree hp _ _ _ h22 hHandCall)
  rw [hInvInfos] at infos
  simp only [List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
  simp only [Token2022Cpi.transferChecks, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc] at checks
  obtain ⟨_, _, _, _, _, _, _, w0, w2, _, ownS, ownD, lenS, lenD, stS, stD, _, _, separated, -⟩ := checks
  change (b.dataPtr src.val).toNat + 165 ≤ (b.dataPtr dst.val).toNat ∨
    (b.dataPtr dst.val).toNat + 165 ≤ (b.dataPtr src.val).toNat at separated
  have ⟨member, wr, own, len, st⟩ : tcInfo sA (buf + off) (b.slotPtr i.val) ∈ inv.infos ∧
      cpiMetaAllowsWrite sPrep.mem inv (tcInfo sA (buf + off) (b.slotPtr i.val)) = true ∧
      memEq32 sPrep.mem (AccountView.ownerPtr (b.slotPtr i.val)) inv.progKeyPtr = true ∧
      (tcInfo sA (buf + off) (b.slotPtr i.val)).dataLen = 165 ∧ sPrep.mem (b.dataPtr i.val + 108) = 1 := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by simp only [hInvInfos, List.mem_cons, true_or],
        cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w0, ownS, lenS, stS⟩
    · exact ⟨by simp only [hInvInfos, List.mem_cons, true_or, or_true],
        cpiMetaAllowsWrite_of_calleeWritable _ _ _ _ w2, ownD, lenD, stD⟩
  obtain ⟨o', active⟩ := activeOf member wr
  have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have dp0 (i : Fin 7) : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := by
    have hi := b.slot_info (nd i)
    exact dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have dpOff (i : Fin 7) (k : Nat) (hk : k ≤ 165) :
      (b.dataPtr i.val + UInt64.ofNat k).toNat = (b.slotPtr i.val).toNat + 88 + k := by
    have hi := b.slot_info (nd i)
    have hd := dp0 i
    rw [u64_add_ofNat_toNat_noWrap (by omega), hd]
  have dpC (i : Fin 7) (c : UInt64) (hc : c.toNat ≤ 165) :
      (b.dataPtr i.val + c).toNat = (b.slotPtr i.val).toNat + 88 + c.toNat := by
    simpa only [UInt64.ofNat_toNat] using dpOff i c.toNat hc
  have hd := dp0 i
  have hN : (8 : UInt64).toNat = 8 ∧ (36 : UInt64).toNat = 36 ∧ (64 : UInt64).toNat = 64 ∧
      (72 : UInt64).toNat = 72 ∧ (121 : UInt64).toNat = 121 := by decide
  have srcPtr := dp0 src
  have src64 := dpC src 64 (by decide)
  have src72 := dpC src 72 (by decide)
  have src121 := dpC src 121 (by decide)
  have dstPtr := dp0 dst
  have dst64 := dpC dst 64 (by decide)
  have preBytes (k : Nat) (hk : k < 165) :
      byteArrayRead (b.acct i).data k = sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) := by
    have kp := dpOff i k (by omega)
    have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
    have equal := (ConstructiveChainAuto.slotFacts b i.isLt (nd i)).data k (sz ▸ hk)
    change b.sPre.mem (b.dataPtr i.val + UInt64.ofNat k) = _ at equal
    exact equal.symm.trans ((hPrepAbv _ (by omega)).trans (hClean _ ⟨by omega, by omega⟩)).symm
  have propFrame (x : Ptr) (hx : ¬ Token2022TransferFootprint (b.slotPtr src.val) (b.slotPtr dst.val) x) :
      proposedMem x = sPrep.mem x :=
    patchFrame x fun _ member hIn => hx (transferPatches_in_footprint member hIn)
  have stableTail (k : Nat) (hk : k = 108 ∨ i = dst ∧ 72 ≤ k ∧ k < 76) :
      proposedMem (b.dataPtr i.val + UInt64.ofNat k) = sPrep.mem (b.dataPtr i.val + UInt64.ofNat k) := by
    refine propFrame _ ?_
    have kp := dpOff i k (by omega)
    change ¬ (inSpan (b.dataPtr src.val + 64) 8 _ ∨ inSpan (b.dataPtr dst.val + 64) 8 _ ∨
      inSpan (b.dataPtr src.val + 72) 36 _ ∨ inSpan (b.dataPtr src.val + 121) 8 _)
    unfold inSpan
    rcases hk with rfl | ⟨rfl, hk⟩
    · rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
      all_goals omega
    · omega
  have postData (x : Ptr) (hx : inSpanNat (b.dataPtr i.val) 165 x) : post.mem x = proposedMem x := by
    rw [hMemPost x, cpiAddrWritable_mono_mode _ _ _ _ _
      (cpiAddrWritable_of_owned_data sPrep.mem proposedMem inv _ x active wr own (len ▸ by decide)
        (len ▸ by decide) (by
          rw [len, UInt64.lt_iff_toNat_lt]
          change (x - b.dataPtr i.val).toNat < 165
          rw [u64_sub_toNat_noWrap hx.1]
          exact Nat.sub_lt_left_of_lt_add hx.1 hx.2))]
    rfl
  have metadataPost : accOwner post (b.slotPtr i.val) = (b.acct i).owner ∧
      post.readU64 (b.slotPtr i.val + ABI.accDataLenOffset) = 165 := by
    have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have h80 := ptr_add (b := b.slotPtr i.val) ABI.accDataLenOffset 80 (by omega)
    have md := metadata _ member
    have keep {x : Ptr} (low : ACC_MEM_LO.toNat ≤ x.toNat) (hm : proposedMem x = sPrep.mem x) :
        post.mem x = s0.mem x := by
      rw [hMemPost x, hm, ite_self]
      exact hPrepAbv x low
    have addr : b.slotPtr i.val + ABI.accLamportsOffset + 8 = b.slotPtr i.val + ABI.accDataLenOffset := by
      rw [u64_add_assoc]
      rfl
    refine ⟨(readPubkey_eq_of_memEqRange (by omega)
      fun x (hx : inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x) =>
        keep (Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)) (md.1 x hx)).trans hdr.2.1, ?_⟩
    rw [readU64_eq_of_memEqRange (by omega) fun x hx =>
      keep (Nat.le_trans bounds.1 (Nat.le_trans (by omega) hx.1)) (md.2.2 x (addr.symm ▸ hx)),
      hdr.2.2.1, sz]
    rfl
  have valid : SpanValid (b.dataPtr i.val) 165 :=
    ⟨Nat.le_trans (by decide) (Nat.le_trans bounds.1 (by omega)), by
      change (b.dataPtr i.val).toNat + 165 < 2 ^ 64
      omega⟩
  have rd := TxCommitFrame.readback_of_fields ⟨nd i, writable⟩ metadataPost.1
    ((congrArg UInt64.toNat metadataPost.2).trans sz.symm)
  let account := (commitTx c metas signers post).acctOrEmpty (b.key i)
  have bytes (k : Nat) (hk : k < 165) :
      byteArrayRead account.data k = proposedMem (b.dataPtr i.val + UInt64.ofNat k) := by
    have kp := dpOff i k (by omega)
    rw [rd.data_eq, byteArrayRead_readByteArray _ _ _ _ (by omega)]
    exact postData _ ⟨by omega, by omega⟩
  have same (k : Nat) (hk : k < 165)
      (keep : proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
        sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
      byteArrayRead account.data k = byteArrayRead (b.acct i).data k :=
    (bytes k hk).trans (keep.trans (preBytes k hk).symm)
  have fieldPrefix (k : Nat) (hk : k < 64) :
      byteArrayRead account.data k = byteArrayRead (b.acct i).data k := by
    refine same k (by omega) (calleePrefix _ ?_)
    have kp := dpOff i k (by omega)
    change inSpan (b.dataPtr src.val) 64 _ ∨ inSpan (b.dataPtr dst.val) 64 _
    rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  have stateEq : account.splState = 1 := by
    rw [ChainAcct.splState, bytes 108 (by decide), stableTail 108 (Or.inl rfl)]
    exact st
  have amountPre : memReadU64 sPrep.mem (b.dataPtr i.val + 64) = (b.acct i).splAmount :=
    (memReadU64_eq_readU64 sPrep _).trans
      (rb_u64_of_mem (s := sPrep) (sz := 165) (off := 64) preBytes valid (by decide)).symm
  have amountPost : account.splAmount = memReadU64 proposedMem (b.dataPtr i.val + 64) :=
    (rb_u64_of_mem (s := { mem := proposedMem }) (sz := 165) (off := 64) bytes valid (by decide)).trans
      (memReadU64_eq_readU64 { mem := proposedMem } _).symm
  have delegateEq (keep : ∀ k : Nat, 72 ≤ k → k < 76 →
      proposedMem (b.dataPtr i.val + UInt64.ofNat k) =
        sPrep.mem (b.dataPtr i.val + UInt64.ofNat k)) :
      account.splDelegateOpt = (b.acct i).splDelegateOpt :=
    byteArrayReadU32_eq_of_bytes fun k hk => same (72 + k) (by omega) (keep (72 + k) (by omega) (by omega))
  have destinationDelegate (eq : i = dst) : account.splDelegateOpt = (b.acct i).splDelegateOpt :=
    delegateEq fun k hlo hhi => stableTail k (Or.inr ⟨eq, hlo, hhi⟩)
  have delegateZero (zero : (b.acct i).splDelegateOpt = 0) : account.splDelegateOpt = 0 := by
    rcases hi with ⟨rfl, -⟩ | ⟨ht, -⟩
    · have preZero : memReadU32 sPrep.mem (b.dataPtr i.val + 72) = 0 :=
        (memReadU32_eq_readU32 sPrep _).trans
          ((rb_u32_of_mem (s := sPrep) (sz := 165) (off := 72) preBytes valid (by decide)).symm.trans zero)
      have notDelegated : Token2022Cpi.delegated sPrep.mem
          (tcInfo sA (buf + 104) (b.slotPtr i.val))
          (tcInfo sA (buf + 160) (b.slotPtr mint.val))
          (tcInfo sA (buf + 272) (b.slotPtr auth.val)) = false := by
        change (_ && memReadU32 sPrep.mem (b.dataPtr i.val + 72) == 1 && _) = false
        rw [preZero, show ((0 : UInt32) == 1) = false from rfl, Bool.and_false, Bool.false_and]
      refine (delegateEq fun k hlo hhi => patchFrame _ fun patch member => ?_).trans zero
      simp only [Token2022Cpi.transferPatches, Token2022Cpi.wordPatch, notDelegated, Bool.false_eq_true, ↓reduceIte,
        List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at member
      have kp := dpOff i k (by omega)
      rcases member with rfl | rfl
      · change ¬ ((b.dataPtr i.val + 64).toNat ≤ _ ∧ _ < (b.dataPtr i.val + 64).toNat + 8)
        omega
      · change ¬ ((b.dataPtr dst.val + 64).toNat ≤ _ ∧ _ < (b.dataPtr dst.val + 64).toNat + 8)
        omega
    · exact (destinationDelegate ht).trans zero
  exact ⟨⟨sz, ownerOf, mintOf, amountPre,
    ⟨account, rd.lookup, rd.owner_eq, rd.data_size_eq.trans sz,
      (byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)).trans mintOf,
      byteArrayReadPubkey_eq_of_bytes fun k hk => fieldPrefix (32 + k) (by omega),
      stateEq, delegateZero, amountPost,
      byteArrayReadU32_eq_of_bytes fun k hk => fieldPrefix (0 + k) (by omega)⟩⟩,
    fun eq a' found => Option.some.inj (found.symm.trans rd.lookup) ▸ destinationDelegate eq, propFrame⟩
noncomputable def token2022TransferRunDirty_of_mirror
    {dirty : List (Fin 7)}
    (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7}
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {a signersPtr : Ptr} {amount : UInt64} {dec : UInt8} {s0 sA post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hClean : ∀ i : Fin 7, i = src ∨ i = dst → ∀ x : Ptr,
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x)
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId)
    (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount dec signersPtr sA = .ok () post) :
    Token2022TransferRunDirty dirty b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  as_aux_lemma =>
    have p := mirrorExecTransferChecked_prep b nd hHand0 hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3
      ((b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd 6))).1.trans hTok) hExec
    have source := token2022AccountReadback_of_mirrorPrep hp b nd p pre (Or.inl ⟨rfl, rfl⟩)
      srcSize srcOwner srcMint srcWrite (hClean src (Or.inl rfl))
    have destination := token2022AccountReadback_of_mirrorPrep hp b nd p pre (Or.inr ⟨rfl, rfl⟩)
      dstSize dstOwner dstMint dstWrite (hClean dst (Or.inr rfl))
    refine ⟨⟨p.sPrep, post, p.buf, p.buf + 104, 4, signersPtr, if signersPtr == 0 then 0 else 1,
      p.inv, p.proposedMem, _, _, _, _, p.hPrepHand, p.hInvEq, p.hSys, p.hInvInfos, p.h22, p.hop, p.hamount,
      p.hHandCall, source.1, destination.1, destination.2.1 rfl, fun x hx hn => ?_⟩⟩
    rw [p.hMemPost x, source.2.2 x fun h => hn (Or.inr h), ite_self]
    exact (p.hPrepAbv x hx).trans (pre x (not_or.mpr
      ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx), fun h => hn (Or.inl h)⟩))
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
