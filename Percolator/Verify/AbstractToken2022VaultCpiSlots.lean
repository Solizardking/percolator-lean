import Percolator.Verify.AbstractToken2022VaultCpiTypes
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Verify.TypedToken2022Guard
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
/-- Post-state facts of a vault handler covering both SPL Token v1 and Token-2022 transfers. -/
structure PostGen {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop where
  tokProg : b.key 6 = splTokenProgId ∨ b.key 6 = splToken2022ProgId
  frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    post.mem x = b.sPre.mem x
  dexCommit : ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
    a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧
    Dex.readBytes a.data = dexUpdate (Dex.readBytes (b.acct 0).data)
  conservationCommit : Conserves (Dex.readBytes (b.acct 0).data) →
    ∃ a, (commitTx c metas signers post).accts (b.key 0) = some a ∧
      a.owner = (b.acct 0).owner ∧ a.data.size = (b.acct 0).data.size ∧ Conserves (Dex.readBytes a.data)
  stateCommit : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
    a.owner = (b.acct 1).owner ∧ a.data.size = (b.acct 1).data.size ∧
    codec.readBytes a.data = stateUpdate (codec.readBytes (b.acct 1).data)
  spl : b.key 6 = splTokenProgId → SplPostGen b src dst mint amount post
  tok22Keep : b.key 6 = splToken2022ProgId →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner ≠ splToken2022ProgId →
      (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
        a'.owner = a.owner ∧ a'.data = a.data) ∧
      (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
        a'.owner = Pubkey.zero ∧ a'.data.size = 0)
  tok22NoEsc : b.key 6 = splToken2022ProgId → Token2022RuntimeGuard pid hCpi →
    ∀ i : Fin 7, i = src ∨ i = dst → (b.acct i).owner = splToken2022ProgId →
      ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' → a'.owner ≠ pid
  others : ∀ k a, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = some a →
    ∃ a', (commitTx c metas signers post).accts k = some a' ∧ a'.owner = a.owner ∧ a'.data = a.data
  othersNone : ∀ k, k ≠ b.key 0 → k ≠ b.key 1 → k ≠ b.key src → k ≠ b.key dst → c.accts k = none →
    ∀ a', (commitTx c metas signers post).accts k = some a' → a'.owner = Pubkey.zero ∧ a'.data.size = 0
abbrev VaultResult {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64)
    (dexUpdate : Dex → Dex) (stateUpdate : α → α) (hCpi : VerifyCpiHandler) (post : SvmState) : Prop :=
  PostGen codec b src dst mint amount dexUpdate stateUpdate hCpi post ∧
    (b.key 6 = splTokenProgId → VaultPost codec b src dst amount dexUpdate stateUpdate post)
abbrev FrameSlots (b : Slots c metas signers ix pid) (src dst : Fin 7) (s t : SvmState) : Prop :=
  ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (b.inDirtyDataSlots [0, 1] x ∨ b.inDirtySlots [src.val, dst.val] x) →
    t.mem x = s.mem x
private theorem withinSlot_not_dirtySlots2 {b : Slots c metas signers ix pid} (nd : ∀ k, b.nonDup k = true)
    {src dst i : Fin 7} {p w : UInt64}
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (hd : i ≠ dst) {x : Ptr} (hx : inSpan p w x) :
    ¬ b.inDirtySlots [src.val, dst.val] x := by
  rintro ⟨j, hj, ndj, hf⟩
  have hne : i ≠ j := by
    rintro rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.val_inj] at hj
    exact hj.elim hs hd
  obtain ⟨w1, w2⟩ := within
  obtain ⟨x1, x2⟩ := hx
  unfold FrameAuto.slotSize at w2
  unfold inSlotFull inSpanNat at hf
  rcases TxCommitFrame.slotDisjoint hne (nd i) ndj with hsep | hsep
  all_goals omega
theorem clean_of_dirtySlots2 {b : Slots c metas signers ix pid} (nd : ∀ k, b.nonDup k = true)
    {s t : SvmState} {src dst i : Fin 7} {p w : UInt64}
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (within : FrameAuto.WithinSlot b i p w) (hs : i ≠ src) (hd : i ≠ dst) :
    AccMemUnchanged s t p w := fun x hx =>
  (hFr x (Nat.le_trans (b.slot_info (nd i)).1 (Nat.le_trans within.1 hx.1))
    (withinSlot_not_dirtySlots2 nd within hs hd hx)).symm
theorem core_readback_slots (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst i : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    (hSrc : i ≠ src) (hDst : i ≠ dst) (hw : metaIsWritable metas (b.key i) = true) :
    TxCommitFrame.SlotReadback b post i := by
  refine (TxCommitFrame.readback_of_header ⟨nd i, hw⟩ fun x hx => ?_).1
  refine (frame x (Nat.le_trans (b.slot_info (nd i)).1 hx.1) (not_or.mpr ⟨?_,
    withinSlot_not_dirtySlots2 nd (slotPrefix (b := b) (i := i) (w := 88) (by decide)) hSrc hDst hx⟩)).symm
  rintro ⟨j, _, hj, inside⟩
  have base : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (FrameAuto.header_end_lt hj)
  unfold inSpanNat at inside
  change (b.slotPtr i.val).toNat ≤ x.toNat ∧ x.toNat < (b.slotPtr i.val).toNat + 88 at hx
  by_cases eq : i = j
  · subst j
    omega
  · rcases TxCommitFrame.slotDisjoint eq (nd i) hj with hsep | hsep
    all_goals omega
theorem other_slots (b : Slots c metas signers ix pid)
    {src dst : Fin 7} {post : SvmState} (frame : FrameSlots b src dst b.sPre post)
    {k : Pubkey} (h0 : k ≠ b.key 0) (h1 : k ≠ b.key 1) (hs : k ≠ b.key src) (ht : k ≠ b.key dst) :
    (∀ a, c.accts k = some a → (commitTx c metas signers post).accts k = some a) ∧
    (c.accts k = none → ∀ a, (commitTx c metas signers post).accts k = some a →
      a.owner = Pubkey.zero ∧ a.data.size = 0) := by
  have frameSlots : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [0, 1, src.val, dst.val] x →
      post.mem x = b.sPre.mem x := fun x hlo hx => frame x hlo (fun hor => hx (hor.elim
    (fun h => let ⟨i, hi, hn, hm⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
      ⟨i, List.mem_append_left [src.val, dst.val] hi, hn, hm⟩)
    (fun ⟨i, hi, hn, hm⟩ => ⟨i, List.mem_append_right [0, 1] hi, hn, hm⟩)))
  let D : Pubkey → Prop := fun p => p = b.key 0 ∨ p = b.key 1 ∨ p = b.key src ∨ p = b.key dst
  have memDirty (j : Nat) (hj : j < metas.length) (hm : j ∈ [0, 1, src.val, dst.val]) :
      D (metas[j]'hj).key := by
    have keyOf {i : Fin 7} (eq : j = i.val) : (metas[j]'hj).key = b.key i := by
      cases eq
      rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    exact hm.imp keyOf (Or.imp keyOf (Or.imp keyOf keyOf))
  have notDirty : ¬ D k := by simp [D, h0, h1, hs, ht]
  have avoid := AgaveAuto.SlotsAvoid.of_dirtySlots (b := b) (dirty := D) (slots := [0, 1, src.val, dst.val])
    fun i hi => memDirty i.val (Nat.lt_of_lt_of_le i.isLt b.hLen) hi
  refine ⟨fun a ha => ?_, fun absent a ha => ?_⟩
  · apply Eq.trans _ ha
    exact commitTx_untouched_of_not_in_dirtySlots_full c metas signers ix pid post [0, 1, src.val, dst.val] b.hB
      (fun x hlo h => frameSlots x hlo fun ⟨i, hi, hn, hx⟩ =>
        h _ (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hn) hi hx)
      (fun j hj _ hk hm => notDirty (hk ▸ memDirty j hj hm)) (fun missing => by cases ha.symm.trans missing)
  · exact commitTx_preserves_universal_acct_pred
      (fun p a => c.accts p = none → ¬ D p → a.owner = Pubkey.zero ∧ a.data.size = 0)
      (fun _ _ _ h => h) (fun _ _ _ _ => ⟨rfl, rfl⟩)
      c metas signers ix pid defaultCpiHandler post _ b.hB (fun _ _ h e => nomatch h.symm.trans e)
      frameSlots (fun _ j hj hk nd _ ⟨x, hx, hw⟩ _ hc => (avoid j hj nd (hk ▸ hc) x (hk ▸ hx) hw).elim)
      k a ha absent notDirty
def VaultSigner (hCpi : VerifyCpiHandler) (pid : Pubkey)
    (priv : UInt64 → Option (Bool × Bool)) (lens : UInt64 → Option UInt64) (s : SvmState) : Prop :=
  CpiPolicyAgave pid hCpi ∧ s.cpiHandler = hCpi ∧ s.callerProgramId = pubkeyToBytes pid ∧
    s.callerSlotPrivileges = priv ∧ s.callerSlotOrigDataLens = lens ∧ StackRoom s 449
theorem VaultSigner.sub {lens : UInt64 → Option UInt64} {s t : SvmState} (signer : VaultSigner hCpi pid priv lens s)
    {ptr off amount err value : UInt64}
    (run : subU64At ptr off amount err s = .ok value t) : VaultSigner hCpi pid priv lens t := by
  obtain ⟨-, -, -, rfl⟩ := (subU64At_ok_iff ..).mp run
  exact signer
structure MirrorTransferPrep
    (b : Slots c metas signers ix pid) (src dst mint auth : Fin 7)
    (a signersPtr : Ptr) (amount : UInt64) (hCpi : VerifyCpiHandler)
    (s0 sA sPost : SvmState) where
  buf : Ptr
  sPrep : SvmState
  proposedMem : UInt64 → UInt8
  inv : CpiInvocation
  hInvEq : inv = decodeCpiInvocation sPrep.mem buf (buf + 104) 4 signersPtr
    (if signersPtr == 0 then 0 else 1)
    sPrep.callerProgramId sPrep.txDataAllocated sPrep.callerSlotPrivileges
    sPrep.slot sPrep.epochStartTimestamp sPrep.epoch sPrep.leaderScheduleEpoch
    sPrep.unixTimestamp sPrep.rent sPrep.callerSlotOrigDataLens
  hBufEq : buf = a - 344
  hBufNW : buf.toNat + 344 ≤ STACK_MEM_HI.toNat
  hBuf344 : buf.toNat + 344 = a.toNat
  hPrepOut : ∀ x, ¬ inSpanNat buf 344 x → sPrep.mem x = sA.mem x
  hPrepAbv : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → sPrep.mem x = s0.mem x
  hPrepSp : sPrep.stackSp = buf
  hPrepHand : sPrep.cpiHandler = hCpi
  hPrepCaller : sPrep.callerProgramId = s0.callerProgramId
  hPrepPriv : sPrep.callerSlotPrivileges = s0.callerSlotPrivileges
  hPrepLens : sPrep.callerSlotOrigDataLens = sA.callerSlotOrigDataLens
  hSys : sysInvokeSignedC buf (buf + 104) 4 signersPtr
    (if signersPtr == 0 then 0 else 1) sPrep = .ok 0 sPost
  hPrivOk : cpiPrivilegesValid sPrep.mem inv = true
  hHandCall : hCpi sPrep.mem inv = (0, proposedMem)
  hSpPost : sPost.stackSp = sPrep.stackSp
  hHandPost : sPost.cpiHandler = sPrep.cpiHandler
  hCallerPost : sPost.callerProgramId = sPrep.callerProgramId
  hMemPost : ∀ x, sPost.mem x =
    if cpiAddrWritable sPrep.mem proposedMem inv x (cpiModeOf sPrep inv) then proposedMem x else sPrep.mem x
  hInvProg : inv.progKeyPtr = AccountView.keyPtr (b.slotPtr 6)
  hInvMetasPtr : inv.metasPtr = buf + 40
  hInvMetasLen : inv.metasLen = 4
  hInvInfos : inv.infos = [tcInfo sA (buf + 104) (b.slotPtr src.val),
    tcInfo sA (buf + 160) (b.slotPtr mint.val), tcInfo sA (buf + 216) (b.slotPtr dst.val),
    tcInfo sA (buf + 272) (b.slotPtr auth.val)]
  hMetas : decodeCpiMetas sPrep.mem inv.metasPtr inv.metasLen.toNat =
    [{ pubkeyPtr := AccountView.keyPtr (b.slotPtr src.val), isWritable := true, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr mint.val), isWritable := false, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr dst.val), isWritable := true, isSigner := false },
     { pubkeyPtr := AccountView.keyPtr (b.slotPtr auth.val), isWritable := false, isSigner := true }]
  hProgKey22 : readPubkey sPrep inv.progKeyPtr = splToken2022ProgId
  h22 : isToken2022Inv sPrep.mem inv
  hop : sPrep.mem inv.dataPtr = 12
  hamount : memReadU64 sPrep.mem (inv.dataPtr + 1) = amount
theorem writeMetasList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView) (w0 sg0 w1 sg1 w2 sg2 w3 sg3 : UInt8)
    (k : SolanaM Unit) :
    (do
      CPI.writeMeta p a0 w0 sg0
      CPI.writeMeta (p + 16) a1 w1 sg1
      CPI.writeMeta (p + 32) a2 w2 sg2
      CPI.writeMeta (p + 48) a3 w3 sg3
      k) =
      (do
        writeMetasList p [(a0, w0, sg0), (a1, w1, sg1), (a2, w2, sg2), (a3, w3, sg3)]
        k) := by
  simp only [writeMetasList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]
theorem writeInfosList_bind4 (p : Ptr) (a0 a1 a2 a3 : AccountView) (k : SolanaM Unit) :
    (do
      CPI.writeAccountInfo p a0
      CPI.writeAccountInfo (p + 56) a1
      CPI.writeAccountInfo (p + 112) a2
      CPI.writeAccountInfo (p + 168) a3
      k) =
      (do
        writeInfosList p [a0, a1, a2, a3]
        k) := by
  simp only [writeInfosList, bind_assoc, pure_bind, u64_add_assoc, UInt64.reduceAdd]
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
