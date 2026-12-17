import Percolator.Verify.AbstractToken2022VaultCpiTypes
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps Percolator.Verify.TypedToken2022Guard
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
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open Percolator.Core.Kernels hiding getClockSlot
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
    {src dst mint auth : Fin 7} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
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
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, _⟩ := mirrorExecTransferChecked_ext_frame b nd
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  exact ⟨hSp.trans (sub344 hASpEq hALo 376 rfl), hH, hC, hFr, hKeep, hGuard⟩
theorem tokenTransferCheckedSigned_tok22_frame
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 t : SvmState} {dirty : List (Fin 7)} (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hHand : s0.cpiHandler = hCpi) (hCaller : s0.callerProgramId = pubkeyToBytes pid)
    (hPriv : s0.callerSlotPrivileges = b.sPre.callerSlotPrivileges)
    (hLens : s0.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens)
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
  obtain ⟨a, sA, hASpEq, hALo, hAHi, hAH, hAC, hAPriv, hALens, hASp, hAbvA, hA0, hA1, hA2, hA3, hPdaBuf, hExec⟩ :=
    signed_prep_sA b hSpLo hSpHi run
  obtain ⟨hSp, hH, hC, hFr, hKeep, hGuard, hSignedPda⟩ := mirrorExecTransferChecked_ext_frame b nd
    hPol hNe22 pre hHand hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hTok22 hExec
  have hStackLt64 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have ha32 := ptr_add (b := a) 32 32 (by omega)
  refine ⟨hSp.trans (sub344 hASpEq hALo 448 rfl), hH, hC, hFr, hKeep, hGuard, fun hNotMem => ?_⟩
  obtain ⟨_, sPrep, hPrepAbv, hPrepA, hSeeds⟩ := hSignedPda (hALens.trans hLens)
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
/-- A slot whose owner field, length field and data bytes all agree with the serialized pre-state commits to an
    account with the old owner and the old data (lamports are not constrained). -/
theorem keep_of_mem {n : Nat} {b : TxSlotBundle c metas signers ix pid n} {i : Fin n} (nd : b.nonDup i = true)
    {post : SvmState}
    (hAg : ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) → post.mem x = b.sPre.mem x) :
    (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
      a'.owner = Pubkey.zero ∧ a'.data.size = 0) := by
  have hInfo := b.slot_info nd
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
  have rd := TxCommitFrame.readback_of_fields ⟨nd, hw⟩ hOwn hLenNat
  refine ⟨fun a ha => ?_, fun hNone a' ha' => ?_⟩
  · have hEqA : b.acct i = a := AgaveAuto.acctOrEmpty_eq_of_lookup ha
    refine ⟨_, rd.lookup, rd.owner_eq.trans (congrArg ChainAcct.owner hEqA), ?_⟩
    rw [← hEqA, rd.data_eq]
    refine byteArray_ext_of_read_eq (readByteArray_size _ _ _) fun j hj => ?_
    have hj' : j < (b.acct i).data.size := Nat.lt_of_lt_of_eq hj (readByteArray_size _ _ _)
    have hNW := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := j) (by omega)
    rw [byteArrayRead_readByteArray post _ _ j hj']
    exact (hAg _ (Or.inr ⟨by omega, by omega⟩)).trans
      ((ConstructiveChainAuto.slotFacts b i.isLt nd).data j hj')
  · have hSz0 : (b.acct i).data.size = 0 := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    have hOwn0 : (b.acct i).owner = Pubkey.zero := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hNone]
    cases ha'.symm.trans rd.lookup
    exact ⟨rd.owner_eq.trans hOwn0, rd.data_size_eq.trans hSz0⟩
private theorem tok22Keep_of_mem {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {i : Fin 7} {post : SvmState}
    (hAg : ∀ x : Ptr,
      (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
        inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) →
      post.mem x = b.sPre.mem x) :
    (∀ a, c.accts (b.key i) = some a → ∃ a', (commitTx c metas signers post).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data) ∧
    (c.accts (b.key i) = none → ∀ a', (commitTx c metas signers post).accts (b.key i) = some a' →
      a'.owner = Pubkey.zero ∧ a'.data.size = 0) := keep_of_mem (nd i) hAg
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
theorem legLens : StructArrayLens legLayout Leg.read :=
  StructArrayLens.ofStruct legLayout Leg.size (by decide) (by decide) Leg.read_congr
abbrev SameLegs (b : Slots c metas signers ix pid) (s t : SvmState) := ∀ j, j < legLayout.cap →
  Leg.read t (legLayout.elemPtr (b.dataPtr 1) j) = Leg.read s (legLayout.elemPtr (b.dataPtr 1) j)
theorem legs_of_clean {b : Slots c metas signers ix pid} {s t : SvmState} {dirty : List (Fin 7)}
    (nd : b.nonDup 1 = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (frame : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (clean : 1 ∉ dirty := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) nd (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  exact fun j hj => legLens.readElem_eq_of_accMemUnchanged (FrameAuto.slot_spanValid span nd) hj
    (fun x hx => AgaveAuto.cleanSlot_unchanged frame span nd clean x
      (legLayout.elemSpan_sub_totalSpan (FrameAuto.slot_spanValid span nd) hj hx))
theorem legs_of_slots_transfer {b : Slots c metas signers ix pid} {s t : SvmState} {src dst : Fin 7}
    (nd : ∀ i, b.nonDup i = true) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hFr : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [src.val, dst.val] x → t.mem x = s.mem x)
    (hs : (1 : Fin 7) ≠ src := by decide) (hd : (1 : Fin 7) ≠ dst := by decide) : SameLegs b s t := by
  have span := FrameAuto.slot_data_span (w := legLayout.totalSizeU64) (nd 1) (by
    rw [legLayout.totalSizeU64_toNat]
    omega)
  have valid := FrameAuto.slot_spanValid span (nd 1)
  exact fun j hj => legLens.readElem_eq_of_accMemUnchanged valid hj fun x hx =>
    clean_of_dirtySlots2 nd hFr span hs hd x (legLayout.elemSpan_sub_totalSpan valid hj hx)
theorem commit_legs {b : Slots c metas signers ix pid} {post : SvmState}
    (rd : TxCommitFrame.SlotReadback b post 1) (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (same : SameLegs b b.sPre post) : ∃ a, (commitTx c metas signers post).accts (b.key 1) = some a ∧
      ∀ j : Nat, j < 8 → portfolioLayout.readSlotBytes a.data j = portfolioLayout.readSlotBytes (b.acct 1).data j := by
  refine ⟨_, rd.lookup, fun j hj => ?_⟩
  have pre := StructArrayLens.readElem_serializeTx_codec (L := legLayout) (svm_codec Leg) b
    rd.writable.1 fit (by decide) hj
  exact ((rd.readArray portfolioLayout fit).2 j hj).trans ((same j hj).trans pre)
private theorem tok22_finalize {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α} {s t post : SvmState}
    {d1 d2 : List (Fin 7)} (hTok22 : b.key 6 = splToken2022ProgId) (hNe22 : pid ≠ splToken2022ProgId)
    (hsN : src.val ∉ [0, 1]) (hdN : dst.val ∉ [0, 1])
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b d1)) (sub1 : ∀ n ∈ d1, n ∈ [0, 1])
    (hKeep : ∀ j : Fin 7, accOwner s (b.slotPtr j.val) ≠ splToken2022ProgId → ∀ x : UInt64,
      (inSpan (AccountView.ownerPtr (b.slotPtr j.val)) 32 x ∨
        inSpanNat (b.slotPtr j.val + ABI.accDataLenOffset) (8 + (b.acct j).data.size) x) → t.mem x = s.mem x)
    (hGuard : Token2022RuntimeGuard pid hCpi → ∀ j : Fin 7, j = src ∨ j = dst →
      accOwner s (b.slotPtr j.val) = splToken2022ProgId → accOwner t (b.slotPtr j.val) ≠ pid)
    (tail : MemStackOr t post (TxCommitFrame.dirtyData b d2)) (sub2 : ∀ n ∈ d2, n ∈ [0, 1])
    (frSlots : FrameSlots b src dst b.sPre post)
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (preserve : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    VaultResult codec b src dst mint amount du au hCpi post := by
  have not01 (i : Fin 7) (hi : i = src ∨ i = dst) : i.val ∉ [0, 1] := hi.elim (· ▸ hsN) (· ▸ hdN)
  refine finalizeTok22 codec b nd d a hTok22 hNe22 hsN hdN frSlots (fun i hi hNot22 x hx =>
    (dirty01_preserves_tokSlot b nd (not01 i hi) tail sub2 x hx).trans
      ((hKeep i (by rwa [accOwner_eq_of_dirty01 b nd (not01 i hi) pre sub1]) x hx).trans
        (dirty01_preserves_tokSlot b nd (not01 i hi) pre sub1 x hx)))
    (fun hG i hi hOwn22 => ?_) hd ha preserve
  have hInfo := b.slot_info (nd i)
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  rw [show accOwner post (b.slotPtr i.val) = accOwner t (b.slotPtr i.val) from
    readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      dirty01_preserves_tokSlot b nd (not01 i hi) tail sub2 x (Or.inl hx)]
  exact hGuard hG i hi (by rwa [accOwner_eq_of_dirty01 b nd (not01 i hi) pre sub1])
private theorem signedWithdraw_tok22_core {α : Type} (codec : TypedStructCodec α) {sl : TransferSlots}
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens s2)
    (fw : MemStackOr b.sPre s2 (TxCommitFrame.dirtyData b [1, 0]))
    (hd : Dex.read s2 (b.dataPtr 0) = du (Dex.read b.sPre (b.dataPtr 0)))
    (ha : codec.read s2 (b.dataPtr 1) = au (codec.read b.sPre (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault.val)
      (b.slotPtr sl.mint.val) (b.slotPtr sl.counterparty.val) (b.slotPtr sl.vault.val)
      amount (Dex.read s2 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s2 (b.dataPtr 0)).vaultBump s2 = .ok () post) :
    (b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult codec b sl.vault sl.counterparty sl.mint amount du au hCpi post ∧
    FrameSlots b sl.vault sl.counterparty b.sPre post ∧
    (∀ x : Ptr, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [sl.vault.val, sl.counterparty.val] x →
      post.mem x = s2.mem x) := by
  obtain ⟨_, hCpiS, hCalS, hPrivS, hLensS, hSpLo, hSpHi⟩ := signer
  have hInfo0 := b.slot_info (nd 0)
  have h0v : (0 : Fin 7).val = 0 := rfl
  rw [h0v] at hInfo0
  have hKey0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hTokS : accKey _ (b.slotPtr 6) = splToken2022ProgId :=
    (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 6))).1.trans hTok22
  obtain ⟨_, _, _, hFr, hKeep, hGuard, hpda⟩ := tokenTransferCheckedSigned_tok22_frame b nd (src := sl.vault)
    (dst := sl.counterparty) (mint := sl.mint) (auth := sl.vault) hPol hNe22 fw
    hCpiS hCalS hPrivS hLensS hSpLo hSpHi (by omega) (by omega) hTokS hXfer
  have ne {i j : Fin 7} (hi : i.val ∈ [0, 1]) (hj : j.val ∉ [0, 1]) : i ≠ j := fun h => hj (h ▸ hi)
  have postD := xfer_slots_keeps_state (svm_codec Dex) nd hFr d (ne (by decide) hvN) (ne (by decide) hcN)
  have postA := xfer_slots_keeps_state codec nd hFr a (ne (by decide) hvN) (ne (by decide) hcN)
  have frSlots := withdraw_slots_frame b hFr fw (by decide)
  exact ⟨pda_from_dex_key (nd 0) fw hpda,
    tok22_finalize codec b nd d a hTok22 hNe22 hvN hcN fw (by decide) hKeep hGuard (d2 := []) (fun _ _ => rfl)
      (by simp) frSlots (postD.trans hd) (postA.trans ha) hCon,
    frSlots, hFr⟩
theorem marketWithdraw_tok22_res {sl : TransferSlots}
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 Market.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s1 s2 post : SvmState} {amount : UInt64} {du : Dex → Dex} {mu : Market → Market}
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens s2)
    (fw : MemStackOr b.sPre s2 (TxCommitFrame.dirtyData b [1, 0]))
    (midD : Dex.read s1 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (midM : Market.read s2 (b.dataPtr 1) = Market.read s1 (b.dataPtr 1))
    (hd2 : Dex.read s2 (b.dataPtr 0) = du (Dex.read s1 (b.dataPtr 0)))
    (hm1 : Market.read s1 (b.dataPtr 1) = mu (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr sl.vault.val)
      (b.slotPtr sl.mint.val) (b.slotPtr sl.counterparty.val) (b.slotPtr sl.vault.val)
      amount (Dex.read s2 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s2 (b.dataPtr 0)).vaultBump s2 = .ok () post) :
    (b.key sl.vault ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key sl.vault)) ∧
    VaultResult (svm_codec Market) b sl.vault sl.counterparty sl.mint amount du mu hCpi post := by
  obtain ⟨hpda, res, _, _⟩ := signedWithdraw_tok22_core (svm_codec Market) b nd d a hTok22 hPol hNe22
    hvN hcN signer fw (hd2.trans (congrArg du midD))
    (midM.trans (hm1.trans (congrArg mu (readCpi Market.read b (b.dataPtr 1))))) hCon hXfer
  exact ⟨hpda, res⟩
theorem deposit_tok22_common {α : Type} (codec : TypedStructCodec α)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 codec.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {t post : SvmState} {amount : UInt64} {du : Dex → Dex} {au : α → α} {dirty : List (Fin 7)}
    (hXfer : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)).decimals
      (b.sPreCpi hCpi) = .ok () t)
    (fwrites : MemStackOr t post (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1])
    (hd : Dex.read post (b.dataPtr 0) = du (Dex.read t (b.dataPtr 0)))
    (ha : codec.read post (b.dataPtr 1) = au (codec.read t (b.dataPtr 1)))
    (hCon : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) →
      Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0)))) :
    FrameSlots b 3 5 b.sPre post ∧
    (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → ¬ b.inDirtySlots [3, 5] x → t.mem x = (b.sPreCpi hCpi).mem x) ∧
    Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) ∧
    codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) ∧
    VaultResult codec b 3 5 4 amount du au hCpi post := by
  have hPreCpi : MemStackOr b.sPre (b.sPreCpi hCpi) (TxCommitFrame.dirtyData b []) :=
    fun x _ => congrFun (b.sPreCpi_mem hCpi) x
  have hSp : (b.sPreCpi hCpi).stackSp = STACK_MEM_HI := (serializeTx_resets_runtime c metas signers ix pid).1
  obtain ⟨_, _, _, hFr, hKeep, hGuard⟩ := tokenTransferChecked_tok22_frame b nd (src := 3) (dst := 5)
    (mint := 4) (auth := 2) hPol hNe22
    hPreCpi rfl (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
    (hSp ▸ by decide) (Nat.le_of_eq (congrArg UInt64.toNat hSp)) ((keyAt b 6 (nd 6)).trans hTok22) hXfer
  have frSlots := deposit_slots_frame b (fun x hx hn => (hFr x hx hn).trans (congrFun (b.sPreCpi_mem hCpi) x))
    fwrites sub
  have preD : Dex.read t (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0) :=
    (xfer_slots_keeps_state (svm_codec Dex) nd hFr d (by decide) (by decide)).trans (readCpi Dex.read b _)
  have preA : codec.read t (b.dataPtr 1) = codec.read b.sPre (b.dataPtr 1) :=
    (xfer_slots_keeps_state codec nd hFr a (by decide) (by decide)).trans
      (codec.read_local a.span fun x _ => congrFun (b.sPreCpi_mem hCpi) x)
  exact ⟨frSlots, hFr, preD, preA, tok22_finalize codec b nd d a hTok22 hNe22 (by decide) (by decide) hPreCpi
    (by simp) hKeep hGuard fwrites sub frSlots (hd.trans (congrArg du preD)) (ha.trans (congrArg au preA))
    (hCon preD)⟩
theorem withdrawCollateral_tok22_res
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    (d : StateSlot b 0 Dex.size) (a : StateSlot b 1 PortfolioHeader.size)
    (hTok22 : b.key 6 = splToken2022ProgId) (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
    {s3 s4 post : SvmState} {amount : UInt64} {du : Dex → Dex} {pu : PortfolioHeader → PortfolioHeader}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges b.sPre.callerSlotOrigDataLens s4)
    (fw : MemStackOr b.sPre s4 (TxCommitFrame.dirtyData b [1, 0]))
    (preD : Dex.read s3 (b.dataPtr 0) = Dex.read b.sPre (b.dataPtr 0))
    (preP : PortfolioHeader.read s3 (b.dataPtr 1) = PortfolioHeader.read b.sPre (b.dataPtr 1))
    (midP : PortfolioHeader.read s4 (b.dataPtr 1) = pu (PortfolioHeader.read s3 (b.dataPtr 1)))
    (hd4 : Dex.read s4 (b.dataPtr 0) = du (Dex.read s3 (b.dataPtr 0)))
    (hCon : Conserves (Dex.read b.sPre (b.dataPtr 0)) → Conserves (du (Dex.read b.sPre (b.dataPtr 0))))
    (fit : legLayout.totalSize ≤ (b.acct 1).data.size)
    (hLegsPre : SameLegs b b.sPre s4)
    (hXfer : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4)
      (b.slotPtr 3) (b.slotPtr 5) amount (Dex.read s4 (b.dataPtr 0)).decimals TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) (Dex.read s4 (b.dataPtr 0)).vaultBump s4 = .ok () post) :
    (b.key 5 ∉ signers → ∃ bump : UInt8,
      pdaDerive (pda3SeedsBytes TAG_DEX_VAULT (b.key 0) bump) (pubkeyToBytes pid) =
        pubkeyToBytes (b.key 5)) ∧
    VaultResult (svm_codec PortfolioHeader) b 5 3 4 amount du pu hCpi post ∧
    (∃ a', (commitTx c metas signers post).accts (b.key 1) = some a' ∧
      ∀ j : Nat, j < 8 →
        portfolioLayout.readSlotBytes a'.data j = portfolioLayout.readSlotBytes (b.acct 1).data j) := by
  obtain ⟨hpda, res, frSlots, hFr⟩ := signedWithdraw_tok22_core (svm_codec PortfolioHeader)
    (sl := vaultSlots) b nd d a hTok22 hPol hNe22 (by decide) (by decide)
    signer fw (hd4.trans (congrArg du preD)) (midP.trans (congrArg pu preP)) hCon hXfer
  exact ⟨hpda, res, commit_legs (core_readback_slots b nd frSlots (by decide) (by decide) a.writable) fit
    fun j hj => (legs_of_slots_transfer nd fit hFr (by decide) (by decide) j hj).trans (hLegsPre j hj)⟩
/-- Parametric Token-2022 transfer run witness parameterized by the pre-transfer `dirty` slot set. -/
structure Token2022TransferRunDirty (dirty : List (Fin 7))
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7)
    (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) where
  before : SvmState
  after : SvmState
  ixPtr : UInt64
  infosPtr : UInt64
  infosLen : UInt64
  seedsPtr : UInt64
  seedsLen : UInt64
  inv : CpiInvocation
  propMem : UInt64 → UInt8
  srcInfo : CpiAccountInfo
  mintInfo : CpiAccountInfo
  dstInfo : CpiAccountInfo
  authInfo : CpiAccountInfo
  handler : before.cpiHandler = h
  decode : inv = decodeCpiInvocation before.mem ixPtr infosPtr infosLen seedsPtr seedsLen
    before.callerProgramId before.txDataAllocated before.callerSlotPrivileges
    before.slot before.epochStartTimestamp before.epoch before.leaderScheduleEpoch
    before.unixTimestamp before.rent before.callerSlotOrigDataLens
  syscall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen before = .ok 0 after
  infos : inv.infos = [srcInfo, mintInfo, dstInfo, authInfo]
  token2022 : isToken2022Inv before.mem inv
  opcode : before.mem inv.dataPtr = 12
  amountEncoded : memReadU64 before.mem (inv.dataPtr + 1) = amount
  call : h before.mem inv = (0, propMem)
  source : Token2022AccountReadback b src mint before.mem propMem srcInfo post
  destination : Token2022AccountReadback b dst mint before.mem propMem dstInfo post
  destinationDelegate : ∀ a', (commitTx c metas signers post).accts (b.key dst) = some a' →
    a'.splDelegateOpt = (b.acct dst).splDelegateOpt
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (TxCommitFrame.dirtyData b dirty x ∨
      CollateralTransferFootprint splToken2022ProgId (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
theorem transferPatches_in_footprint {mem : UInt64 → UInt8} {inv : CpiInvocation}
    {src mint dst auth : CpiAccountInfo} {p : Token2022Cpi.Patch}
    (hp : p ∈ Token2022Cpi.transferPatches mem inv src mint dst auth) {x : Ptr}
    (hIn : inSpanNat p.base p.size x) :
    inSpan (src.dataPtr + 64) 8 x ∨ inSpan (dst.dataPtr + 64) 8 x ∨
    inSpan (src.dataPtr + 72) 36 x ∨ inSpan (src.dataPtr + 121) 8 x := by
  unfold Token2022Cpi.transferPatches at hp
  dsimp only at hp
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl) | hEx
  · exact Or.inl hIn
  · exact Or.inr (Or.inl hIn)
  · split at hEx
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hEx
      rcases hEx with rfl | hZ
      · exact Or.inr (Or.inr (Or.inr hIn))
      · split at hZ
        · obtain rfl := List.mem_singleton.mp hZ
          exact Or.inr (Or.inr (Or.inl hIn))
        · simp at hZ
    · simp at hEx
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
/-- Recover a parametric PDA-signed Token-2022 invocation for any `dirty` slot set. -/
noncomputable def token2022TransferRunDirty_of_signed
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
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b dirty))
    (hClean : ∀ i : Fin 7, i = src ∨ i = dst → ∀ x : Ptr,
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x)
    (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    Token2022TransferRunDirty dirty b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  obtain ⟨a, sA, _, hALo, hAHi, hAH, hAC, hAPriv, _, hASp, hAbvA, hA0, hA1, hA2, hA3, _, hExec⟩ :=
    signed_prep_sA b hSpLo hSpHi run
  exact ⟨token2022TransferRunDirty_of_mirror hp b nd hTok srcSize dstSize srcOwner dstOwner
    srcMint dstMint srcWrite dstWrite pre hClean hHand0 hAH hAC hAPriv hASp hALo hAHi
    hAbvA hA0 hA1 hA2 hA3 hExec⟩
private theorem dirty01_clean_src_dst {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1]) {s0 : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1])) :
    ∀ i : Fin 7, i = src ∨ i = dst → ∀ x : Ptr,
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x →
      s0.mem x = b.sPre.mem x := fun i hi x hx =>
  dirty01_preserves_tokSlot b nd (hi.elim (fun h => h ▸ hsrcN) (fun h => h ▸ hdstN)) pre (by decide) x (Or.inr hx)
private noncomputable def Token2022TransferRunDirty.toRun {b : Slots c metas signers ix pid}
    {src dst mint : Fin 7} {amount : UInt64} {hCpi : VerifyCpiHandler} {post : SvmState}
    (r : Token2022TransferRunDirty [0, 1] b src dst mint amount hCpi post) :
    Token2022TransferRun b src dst mint amount hCpi post :=
  ⟨r.before, r.after, r.ixPtr, r.infosPtr, r.infosLen, r.seedsPtr, r.seedsLen,
    r.inv, r.propMem, r.srcInfo, r.mintInfo, r.dstInfo, r.authInfo, r.handler, r.decode,
    r.syscall, r.infos, r.token2022, r.opcode, r.amountEncoded, r.call, r.source, r.destination,
    r.destinationDelegate, r.frame⟩
section
variable (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1]) (hdstN : dst.val ∉ [0, 1])
include hp nd hsrcN hdstN
/-- Recover the actual unsigned Token-2022 invocation and committed caller readbacks. -/
noncomputable def token2022TransferRun_of_unsigned
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    Token2022TransferRun b src dst mint amount hCpi post := by
  classical
  apply Classical.choice
  obtain ⟨_, _, _, hALo, hAHi, hAH, hAC, hAPriv, hASp, hAbvA, hA0, hA1, hA2, hA3, hExec⟩ :=
    unsigned_prep_sA b hSpLo hSpHi run
  exact ⟨(token2022TransferRunDirty_of_mirror hp b nd hTok srcSize dstSize srcOwner dstOwner
    srcMint dstMint srcWrite dstWrite pre (dirty01_clean_src_dst nd hsrcN hdstN pre)
    hHand0 hAH hAC hAPriv hASp hALo hAHi hAbvA hA0 hA1 hA2 hA3 hExec).toRun⟩
/-- Recover the actual PDA-signed Token-2022 invocation and committed caller readbacks. -/
noncomputable def token2022TransferRun_of_signed
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    Token2022TransferRun b src dst mint amount hCpi post :=
  (token2022TransferRunDirty_of_signed hp b nd hTok srcSize dstSize srcOwner dstOwner
    srcMint dstMint srcWrite dstWrite pre (dirty01_clean_src_dst nd hsrcN hdstN pre)
    hHand0 hSpLo hSpHi run).toRun
/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferChecked_token2022_commit
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 376 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_unsigned hp b nd hsrcN hdstN hTok srcSize dstSize
      srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hSpLo hSpHi run)
/-- Compose the actual helper execution with exact Token-2022 committed accounting. -/
theorem tokenTransferCheckedSigned_token2022_commit
    (hTok : b.key 6 = splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId)
    (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true)
    (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8}
    {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1]))
    (hHand0 : s0.cpiHandler = hCpi)
    (hSpLo : 449 ≤ s0.stackSp.toNat) (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  exact transferChecked_token2022_commit hp b src dst mint amount post
    (token2022TransferRun_of_signed hp b nd hsrcN hdstN hTok srcSize dstSize
      srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre hHand0 hSpLo hSpHi run)
end
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
