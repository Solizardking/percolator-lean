import Percolator.Verify.AbstractToken2022VaultCpiFinalize
namespace Percolator.Verify.AbstractToken2022VaultCpi
open LeanSVM.Math (mulDiv64Ceil)
open LeanSVM.Verify.MathAuto (checkedAdd64_lift)
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.TypedToken2022Guard
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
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
    (hs1 : sl.vault ≠ sl.counterparty) (hs2 : sl.mint ≠ sl.vault) (hs3 : sl.mint ≠ sl.counterparty)
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s2)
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
  obtain ⟨_, hCpiS, hCalS, hPrivS, hSpLo, hSpHi⟩ := signer
  have hInfo0 := b.slot_info (nd 0)
  have h0v : (0 : Fin 7).val = 0 := rfl
  rw [h0v] at hInfo0
  have hKey0 := keyPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hTokS : accKey _ (b.slotPtr 6) = splToken2022ProgId :=
    (b.slot_hdr_info_of_unchanged (nd 6) (b.hdr_unchanged_of_inDirtyDataSlots fw (nd 6))).1.trans hTok22
  obtain ⟨_, _, _, hFr, hKeep, hGuard, hpda⟩ := tokenTransferCheckedSigned_tok22_frame b nd (src := sl.vault)
    (dst := sl.counterparty) (mint := sl.mint) (auth := sl.vault) hs1 hs2 hs3 (Or.inl rfl) hPol hNe22 fw
    hCpiS hCalS hPrivS hSpLo hSpHi (by omega) (by omega) hTokS hXfer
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
    (hs1 : sl.vault ≠ sl.counterparty) (hs2 : sl.mint ≠ sl.vault) (hs3 : sl.mint ≠ sl.counterparty)
    (hvN : sl.vault.val ∉ [0, 1]) (hcN : sl.counterparty.val ∉ [0, 1])
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s2)
    (fwCpi : MemStackOr (b.sPreCpi hCpi) s2 (TxCommitFrame.dirtyData b [1, 0]))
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
  have _ := fwCpi
  obtain ⟨hpda, res, _, _⟩ := signedWithdraw_tok22_core (svm_codec Market) b nd d a hTok22 hPol hNe22
    hs1 hs2 hs3 hvN hcN signer fw (hd2.trans (congrArg du midD))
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
    (mint := 4) (auth := 2) (by decide) (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) hPol hNe22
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
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s4)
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
    (sl := vaultSlots) b nd d a hTok22 hPol hNe22 (by decide) (by decide) (by decide) (by decide) (by decide)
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
end Percolator.Verify.AbstractToken2022VaultCpi
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultCpi."
