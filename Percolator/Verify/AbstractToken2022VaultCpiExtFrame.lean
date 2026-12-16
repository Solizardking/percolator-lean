import Percolator.Verify.AbstractToken2022VaultCpiPrep
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Verify.TypedToken2022Guard
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
section
variable {b : Slots c metas signers ix pid} {src dst mint auth : Fin 7} {a signersPtr : Ptr} {amount : UInt64}
  {s0 sA sPost : SvmState} (p : MirrorTransferPrep b src dst mint auth a signersPtr amount hCpi s0 sA sPost)
  (nd : ∀ i, b.nonDup i = true) {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
include nd pre
/-- Key readback at the prepared CPI state. -/
private theorem MirrorTransferPrep.keyOf (i : Fin 7) :
    readPubkey p.sPrep (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := by
  have hi := b.slot_info (nd i)
  have hkp := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => p.hPrepAbv x (by
    unfold inSpan at hx
    omega)).trans (b.slot_hdr_info_of_unchanged (nd i) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd i))).1
/-- Slots whose key bytes agree at the prepared CPI state are the same slot. -/
private theorem MirrorTransferPrep.keyInj {i j : Fin 7} (h : memEq32 p.sPrep.mem (AccountView.keyPtr (b.slotPtr i.val))
    (AccountView.keyPtr (b.slotPtr j.val)) = true) : i = j :=
  Classical.byContradiction fun ne => b.key_ne ne (nd i) (nd j)
    ((p.keyOf nd pre i).symm.trans (((memEq32_iff_readPubkey p.sPrep _ _).mp h).trans (p.keyOf nd pre j)))
omit nd pre in
/-- Every staged account info is the `tcInfo` of some slot, stored inside the 344-byte CPI buffer. -/
private theorem MirrorTransferPrep.infoCases {w : CpiAccountInfo} (hw : w ∈ p.inv.infos) :
    ∃ (k : Fin 7) (o : UInt64), o.toNat + 56 ≤ 344 ∧ w = tcInfo sA (p.buf + o) (b.slotPtr k.val) := by
  rw [p.hInvInfos] at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨src, 104, by decide, rfl⟩
  · exact ⟨mint, 160, by decide, rfl⟩
  · exact ⟨dst, 216, by decide, rfl⟩
  · exact ⟨auth, 272, by decide, rfl⟩
/-- A meta-writable staged slot is CPI-active: the first staged info carrying its key is an info of the same
    slot, so duplicate infos of one account never hide it from the callee's write windows. -/
theorem MirrorTransferPrep.activeOf {i : Fin 7} {off : UInt64}
    (member : tcInfo sA (p.buf + off) (b.slotPtr i.val) ∈ p.inv.infos)
    (wr : cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA (p.buf + off) (b.slotPtr i.val)) = true) :
    ∃ o' : UInt64, tcInfo sA (p.buf + o') (b.slotPtr i.val) ∈ cpiActiveInfos p.sPrep.mem p.inv := by
  have hSome : (p.inv.infos.find? fun j =>
      memEq32 p.sPrep.mem j.keyPtr (AccountView.keyPtr (b.slotPtr i.val))).isSome = true :=
    List.find?_isSome.mpr ⟨_, member, memEq32_self _ _⟩
  obtain ⟨first, hF⟩ := Option.isSome_iff_exists.mp hSome
  have hk := List.find?_some hF
  replace hk : memEq32 p.sPrep.mem first.keyPtr (AccountView.keyPtr (b.slotPtr i.val)) = true := hk
  obtain ⟨k, o', -, rfl⟩ := p.infoCases (List.mem_of_find?_eq_some hF)
  obtain rfl : k = i := p.keyInj nd pre (i := k) (j := i) hk
  exact ⟨o', mem_cpiActiveInfos_of_writable_find? _ _ _ p.hPrivOk wr hF⟩
/-- Only the source and destination slots are meta-writable in the staged invocation. -/
private theorem MirrorTransferPrep.wrtSlot {k : Fin 7} {ip : Ptr}
    (hW : cpiMetaAllowsWrite p.sPrep.mem p.inv (tcInfo sA ip (b.slotPtr k.val)) = true) : k = src ∨ k = dst := by
  unfold cpiMetaAllowsWrite at hW
  rw [p.hMetas] at hW
  split at hW
  · cases hW
  · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.true_and, Bool.false_and, Bool.false_or,
      Bool.or_eq_true] at hW
    exact hW.imp (p.keyInj nd pre) (p.keyInj nd pre)
/-- CPI frame engine: an account byte survives the Token-2022 call when, for each of the two writable slots,
    it lies outside the slot or the slot is not callee-owned and the byte is outside its lamports word. -/
private theorem MirrorTransferPrep.keep (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId) {x : Ptr}
    (hx : ACC_MEM_LO.toNat ≤ x.toNat)
    (hN : ∀ k : Fin 7, k = src ∨ k = dst → ¬ inSlotFull (b.slotPtr k.val) (b.acct k).data.size x ∨
      (memEq32 p.sPrep.mem (AccountView.ownerPtr (b.slotPtr k.val)) p.inv.progKeyPtr = false ∧
        ¬ inSpan (b.slotPtr k.val + ABI.accLamportsOffset) 8 x)) : sPost.mem x = s0.mem x := by
  have hNotProg {q : Pubkey} (hneQ : splToken2022ProgId ≠ q) (hInvQ : readPubkey p.sPrep p.inv.progKeyPtr = q) :
      False := hneQ (p.hProgKey22.symm.trans hInvQ)
  obtain ⟨hFr, -, -⟩ := hPol.2 p.sPrep.mem p.proposedMem p.inv
    (fun h => hNotProg (by decide) ((isSplTokenV1Inv_iff_readPubkey p.sPrep p.inv).mp h))
    (fun h => hNotProg (by decide) ((isSystemProgInv_iff_readPubkey p.sPrep p.inv).mp h))
    (fun h => hNe22 (((isProgInv_iff_readPubkey pid p.sPrep p.inv).mp h).symm.trans p.hProgKey22)) p.hHandCall
  have hQ : ∀ w ∈ p.inv.infos, cpiMetaAllowsWrite p.sPrep.mem p.inv w = true →
      (memEq32 p.sPrep.mem w.ownerPtr p.inv.progKeyPtr = true →
        ¬ inSpanNat w.dataPtr (w.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x ∧
        ¬ inSpan (w.infoPtr + 16) 8 x ∧ ¬ inSpan (w.lamportsPtr + 8) 8 x ∧ ¬ inSpan w.ownerPtr 32 x) ∧
      ¬ inSpan w.lamportsPtr 8 x := fun w hw hW => by
    obtain ⟨k, o, ho, rfl⟩ := p.infoCases hw
    have hk := b.slot_info (nd k)
    have hBuf := p.hBufNW
    have hStackLt : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h16 : (16 : UInt64).toNat = 16 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
    have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
    have hPad : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
    have hMaxPad : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    have hdK := dataPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
    have hoK := ownerPtr_toNat_of_lt (a := b.slotPtr k.val) (by omega)
    have h72K := u64_add_toNat_noWrap (a := b.slotPtr k.val) (b := ABI.accLamportsOffset) (by omega)
    have h80K := u64_add_toNat_noWrap (a := b.slotPtr k.val + ABI.accLamportsOffset) (b := 8) (by omega)
    have h80 := u64_add_toNat_noWrap (a := b.slotPtr k.val) (b := ABI.accDataLenOffset) (by omega)
    have hbo := u64_add_toNat_noWrap (a := p.buf) (b := o) (by omega)
    have hbo16 := u64_add_toNat_noWrap (a := p.buf + o) (b := 16) (by omega)
    have hLen : (sA.readU64 (b.slotPtr k.val + ABI.accDataLenOffset)).toNat = (b.acct k).data.size := by
      rw [readU64_eq_of_memEqRange (by omega) fun y hy => hAbvA y (by
          unfold inSpan at hy
          omega),
        (b.slot_hdr_info_of_unchanged (nd k) (b.hdr_unchanged_of_inDirtyDataSlots pre (nd k))).2.2.1,
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rcases hN k (p.wrtSlot nd pre hW) with nf | ⟨hO, hL⟩
    · refine ⟨fun _ => ⟨fun h => nf ?_, fun h => ?_, fun h => nf ?_, fun h => nf ?_⟩, fun h => nf ?_⟩
      all_goals
        simp only [inSlotFull, inSpanNat, inSpan] at h ⊢
        omega
    · exact ⟨fun h => absurd (hO.symm.trans h) Bool.false_ne_true, hL⟩
  rw [p.hMemPost x, hFr x (fun w hw hW hO => ((hQ w hw hW).1 hO).1) (fun w hw hW => (hQ w hw hW).2)
      (fun w hw hW hO => ⟨((hQ w hw hW).1 hO).2.1, ((hQ w hw hW).1 hO).2.2.1⟩)
      (fun w hw hW hO _ => ((hQ w hw hW).1 hO).2.2.2), ite_self]
  exact p.hPrepAbv x hx
end
theorem mirrorExecTransferChecked_ext_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {a signersPtr : Ptr} {amount : UInt64} {decimals : UInt8} {s0 sA sPost : SvmState}
    {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand0 : s0.cpiHandler = hCpi) (hAH : sA.cpiHandler = s0.cpiHandler)
    (hAC : sA.callerProgramId = s0.callerProgramId) (hAPriv : sA.callerSlotPrivileges = s0.callerSlotPrivileges)
    (hASp : sA.stackSp = a) (hALo : 344 ≤ a.toNat) (hAHi : a.toNat ≤ STACK_MEM_HI.toNat)
    (hAbvA : ∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → sA.mem x = s0.mem x)
    (hA0 : sA.readU64 a = b.slotPtr src.val) (hA1 : sA.readU64 (a + 8) = b.slotPtr mint.val)
    (hA2 : sA.readU64 (a + 16) = b.slotPtr dst.val) (hA3 : sA.readU64 (a + 24) = b.slotPtr auth.val)
    (hTok22 : accKey s0 (b.slotPtr 6) = splToken2022ProgId)
    (hExec : mirrorExecTransferChecked (b.slotPtr 6) a amount decimals signersPtr sA = .ok () sPost) :
    sPost.stackSp = a - 344 ∧ sPost.cpiHandler = s0.cpiHandler ∧ sPost.callerProgramId = s0.callerProgramId ∧
    (∀ x : UInt64, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → sPost.mem x = s0.mem x) ∧
    (∀ j : Fin 7, accOwner s0 (b.slotPtr j.val) ≠ splToken2022ProgId →
      ∀ x : UInt64,
        (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
          inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) →
        sPost.mem x = s0.mem x) ∧
    (Token2022RuntimeGuard pid hCpi →
      ∀ j : Fin 7, j = src ∨ j = dst → accOwner s0 (b.slotPtr j.val) = splToken2022ProgId →
        accOwner sPost (b.slotPtr j.val) ≠ pid) ∧
    (sA.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens → accCallerSigner s0 (b.slotPtr auth.val) = false →
      signersPtr ≠ 0 ∧ ∃ sPrep : SvmState, (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x) ∧
        (∀ x, a.toNat ≤ x.toNat → sPrep.mem x = sA.mem x) ∧
        cpiSignedBySeeds sPrep.mem s0.callerProgramId
          (AccountView.keyPtr (b.slotPtr auth.val)) signersPtr 1 = true) := by
  have p := mirrorExecTransferChecked_prep b nd hHand0 hAH hAC hAPriv hASp hALo hAHi
    hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have infoOf (i : Fin 7) := b.slot_info (nd i)
  have hBuf := p.hBuf344
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72Off : ABI.accLamportsOffset.toNat = 72 := rfl
  have h80Off : ABI.accDataLenOffset.toNat = 80 := rfl
  have ownAt (j : Fin 7) := ownerPtr_toNat_of_lt (a := b.slotPtr j.val) (by
    have hj := infoOf j
    omega)
  have ownerOf (j : Fin 7) :
      readPubkey p.sPrep (AccountView.ownerPtr (b.slotPtr j.val)) = accOwner s0 (b.slotPtr j.val) := by
    have hj := infoOf j
    have hoJ := ownAt j
    exact readPubkey_eq_of_memEqRange (by omega) fun y hy => p.hPrepAbv y (by
      unfold inSpan at hy
      omega)
  refine ⟨p.hSpPost.trans (p.hPrepSp.trans p.hBufEq), p.hHandPost.trans (p.hPrepHand.trans hHand0.symm),
    p.hCallerPost.trans p.hPrepCaller,
    fun x hx hNot => p.keep nd pre hAbvA hPol hNe22 hx fun k hk => Or.inl fun hf =>
      hNot ⟨k, List.mem_cons.mpr (hk.imp (congrArg _) fun h => List.mem_singleton.mpr (congrArg _ h)), nd k, hf⟩,
    fun j hNot x hx => ?_, fun hGuard j hj hOwn22 eqPid => ?_, fun hLens hNotSig => ?_⟩
  · have hj := infoOf j
    have hoJ := ownAt j
    have h72J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accLamportsOffset) (by omega)
    have h80J := u64_add_toNat_noWrap (a := b.slotPtr j.val) (b := ABI.accDataLenOffset) (by omega)
    have hFullJ : inSlotFull (b.slotPtr j.val) (b.acct j).data.size x := by
      unfold inSlotFull inSpanNat
      rcases hx with hx | hx
      · unfold inSpan at hx
        omega
      · unfold inSpanNat at hx
        omega
    unfold inSlotFull inSpanNat at hFullJ
    refine p.keep nd pre hAbvA hPol hNe22 (by omega) fun k _ => ?_
    by_cases eqJK : j = k
    · subst eqJK
      refine Or.inr ⟨Bool.eq_false_iff.mpr fun hq => hNot ((ownerOf j).symm.trans
        (((memEq32_iff_readPubkey p.sPrep _ _).mp hq).trans p.hProgKey22)), fun hLam => ?_⟩
      unfold inSpan at hLam
      rcases hx with hx | hx
      · unfold inSpan at hx
        omega
      · unfold inSpanNat at hx
        omega
    · refine Or.inl fun hK => ?_
      unfold inSlotFull inSpanNat at hK
      rcases TxCommitFrame.slotDisjoint eqJK (nd j) (nd k) with hsep | hsep
      all_goals omega
  · have hjInfo := infoOf j
    have hoJ := ownAt j
    obtain ⟨ip, hMem⟩ : ∃ ip, tcInfo sA ip (b.slotPtr j.val) ∈ p.inv.infos := by
      rw [p.hInvInfos]
      rcases hj with rfl | rfl
      · exact ⟨_, .head _⟩
      · exact ⟨_, .tail _ (.tail _ (.head _))⟩
    have kept := ((hGuard _ _ _ p.h22 p.hHandCall).metadata _ hMem).1
    exact hNe22 (eqPid.symm.trans ((readPubkey_eq_of_memEqRange (by omega) fun y hy => by
      rw [p.hMemPost y, kept y hy, ite_self]
      exact p.hPrepAbv y (by
        unfold inSpan at hy
        omega)).trans hOwn22))
  · have cert := CpiCallerTransport.callerSlotCert_of_serialized (m := false) b (nd auth) rfl
    have hSlot : AgaveAuto.CallerSlotConsistent p.sPrep (b.slotPtr auth.val) false :=
      cert.of_mem_eq (p.hPrepLens.trans hLens) fun x hx =>
        have hLo := CpiCallerFrame.CallerHeaderByte.input_le cert.valid hx
        (p.hPrepAbv x hLo).trans (pre x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hLo),
          fun hd => CpiCallerTransport.not_callerHeaderByte_of_inDirtyDataSlots b hd hx⟩))
    obtain ⟨info0, hMeta0, hMem0, hKey0⟩ : ∃ info, CpiInvokeAuto.cpiMetaInfo p.sPrep.mem p.inv 3 = some info ∧
        info ∈ p.inv.infos ∧ memReadPubkey p.sPrep.mem info.keyPtr =
          memReadPubkey p.sPrep.mem (AccountView.keyPtr (b.slotPtr auth.val)) := by
      have hSome : (resolveKey (cpiInfoKey p.sPrep.mem) p.inv.infos
          (memReadPubkey p.sPrep.mem (AccountView.keyPtr (b.slotPtr auth.val)))).isSome = true :=
        List.find?_isSome.mpr ⟨tcInfo sA (p.buf + 272) (b.slotPtr auth.val), by
          rw [p.hInvInfos]
          exact .tail _ (.tail _ (.tail _ (.head _))), decide_eq_true rfl⟩
      obtain ⟨info, hI⟩ := Option.isSome_iff_exists.mp hSome
      have ⟨hMem, hK⟩ := cpi_find_some_mem_and_key _ _ _ _ hI
      refine ⟨info, ?_, hMem, hK⟩
      unfold CpiInvokeAuto.cpiMetaInfo resolveCpiInfo cpiInfoPool
      rw [p.hMetas]
      change resolveKey (cpiInfoKey p.sPrep.mem) (p.inv.infos ++ cpiExecSlotInfos p.inv)
        (memReadPubkey p.sPrep.mem (AccountView.keyPtr (b.slotPtr auth.val))) = some info
      unfold resolveKey at hI ⊢
      rw [List.find?_append, hI]
      rfl
    obtain ⟨k, o, -, rfl⟩ := p.infoCases hMem0
    obtain rfl : k = auth := p.keyInj nd pre ((memEq32_iff_memReadPubkey ..).mpr hKey0)
    obtain ⟨info, hRes, rights⟩ := CpiInvokeAuto.resolveMeta (i := 3) p.hPrivOk
      (show _ = some (expectedCpiMeta (b.slotPtr k.val) 0 1) from by
        rw [p.hMetas]
        rfl) (Or.inr ⟨_, hMeta0⟩) fun info' hInfo' => by
        obtain rfl := Option.some.inj (hMeta0.symm.trans hInfo')
        exact hSlot.to_match (u := p.sPrep) (fun _ _ => rfl) (p.hInvEq ▸ rfl) rfl rfl
    obtain rfl := Option.some.inj (hMeta0.symm.trans hRes)
    have hk := infoOf k
    have hF' : (cpiCallerPrivileges p.inv.callerSlotPrivileges p.sPrep.mem
        (tcInfo sA (p.buf + o) (b.slotPtr k.val))).1 = false := by
      rw [show p.inv.callerSlotPrivileges = p.sPrep.callerSlotPrivileges from p.hInvEq ▸ rfl, p.hPrepPriv]
      exact accCallerSigner_false_of_cpi rfl rfl hk.1 (by omega) p.hPrepAbv hNotSig
    have hSigned := (rights.signer rfl).resolve_left fun h => Bool.false_ne_true (hF'.symm.trans h)
    rw [show p.inv.callerProgramId = s0.callerProgramId from p.hInvEq ▸ p.hPrepCaller,
      show p.inv.seedsPtr = signersPtr from p.hInvEq ▸ rfl,
      show p.inv.seedsLen = if signersPtr == 0 then 0 else 1 from p.hInvEq ▸ rfl] at hSigned
    have hNz : signersPtr ≠ 0 := fun hz => by
      simp [hz, cpiSignedBySeeds] at hSigned
    rw [beq_false_of_ne hNz] at hSigned
    exact ⟨hNz, p.sPrep, p.hPrepAbv, fun x hx => p.hPrepOut x (fun hin => by
      unfold inSpanNat at hin
      omega), hSigned⟩
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
