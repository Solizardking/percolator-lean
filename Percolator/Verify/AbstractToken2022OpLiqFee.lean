/-
  Percolator.Verify.AbstractToken2022OpLiqFee — Exact Token-2022 committed liquidation fee accounting
  for compiled `handleLiquidate` (Op 12) in both mode 0 and mode 1.
-/
import Percolator.Verify.AbstractToken2022VaultBase
import Percolator.Verify.AbstractTradeWire2
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractToken2022OpLiqFee
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.AgaveAuto TypedArrayAuto WireAuto.CpiBufAuto
open Percolator.Core.TradeAndLiqOps Percolator.Core.Kernels.Specs
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractToken2022VaultBase
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqPhases
open Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire2
open Percolator.Verify.TypedLiqId Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqEnv4

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
/-- Liquidation permits the victim portfolio in addition to the dex and market state. -/
structure LiquidationTransferPost (dirty : List Nat) (tokenProg : Pubkey) (b : Slots c metas signers ix pid)
    (src dst mint : Fin 7) (amount : UInt64) (post : SvmState) : Prop where
  frame : ∀ x, ACC_MEM_LO.toNat ≤ x.toNat →
    ¬ (DirtyData b dirty x ∨ CollateralTransferFootprint tokenProg (b.slotPtr src.val) (b.slotPtr dst.val) x) →
    post.mem x = b.sPre.mem x
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = tokenProg
  dstOwner : (b.acct dst).owner = tokenProg
  srcMintPre : (b.acct src).splMint = b.key mint
  dstMintPre : (b.acct dst).splMint = b.key mint
  srcCommit : ∃ a', (commitTx c metas signers post).accts (b.key src) = some a' ∧
    a'.owner = (b.acct src).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct src).splOwner ∧ a'.splState = 1 ∧ ((b.acct src).splDelegateOpt = 0 → a'.splDelegateOpt = 0) ∧
    amount.toNat ≤ (b.acct src).splAmount.toNat ∧ a'.splAmount = (b.acct src).splAmount - amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct src).data 0
  dstCommit : ∃ a', (commitTx c metas signers post).accts (b.key dst) = some a' ∧
    a'.owner = (b.acct dst).owner ∧ a'.data.size = 165 ∧ a'.splMint = b.key mint ∧
    a'.splOwner = (b.acct dst).splOwner ∧ a'.splState = 1 ∧ a'.splDelegateOpt = (b.acct dst).splDelegateOpt ∧
    (b.acct dst).splAmount.toNat + amount.toNat < 2 ^ 64 ∧ a'.splAmount = (b.acct dst).splAmount + amount ∧
    byteArrayReadU32 a'.data 0 = byteArrayReadU32 (b.acct dst).data 0

/-- Alias of `Token2022TransferRunDirty [0, 1, 2]` for liquidation fee transfers. -/
abbrev LiquidationTransferRun (b : Slots c metas signers ix pid) (src dst mint : Fin 7)
    (amount : UInt64) (h : VerifyCpiHandler) (post : SvmState) :=
  AbstractToken2022VaultCpi.Token2022TransferRunDirty [0, 1, 2] b src dst mint amount h post
/-- Exact committed accounting follows from the Token-2022 policy and callee semantics. -/
theorem liquidationTransfer_commit
    {hCpi : VerifyCpiHandler} (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (src dst mint : Fin 7) (amount : UInt64) (post : SvmState)
    (run : LiquidationTransferRun b src dst mint amount hCpi post) :
    LiquidationTransferPost [0, 1, 2] splToken2022ProgId b src dst mint amount post := by
  have canonical := cpiPolicyAgaveToken2022_agree hp _ _ _ run.token2022 run.call
  obtain ⟨source, mintInfo, dest, auth, infos, _, _, funded, room, debit, credit, _⟩ :=
    token2022_transferChecked_effect run.token2022 run.opcode canonical
  rw [run.infos] at infos
  simp only [List.cons.injEq, and_true] at infos
  obtain ⟨rfl, rfl, rfl, rfl⟩ := infos
  rw [run.amountEncoded, run.source.amountPre] at funded debit
  rw [run.amountEncoded, run.destination.amountPre] at room credit
  obtain ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, balanceA, magicA⟩ := run.source.committed
  obtain ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, _, balanceD, magicD⟩ := run.destination.committed
  exact ⟨(fun x hx hn => run.frame x hx fun h => hn (h.imp_left fun ⟨j, hj, ndj, hdj⟩ =>
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt b.hLen, by simpa using hj, b.hNonDup j ndj, hdj⟩)),
    run.source.size, run.destination.size, run.source.owner, run.destination.owner,
    run.source.mintPre, run.destination.mintPre,
    ⟨a, foundA, ownerA, sizeA, mintA, walletA, stateA, delegateA, funded,
      UInt64.toNat_inj.mp (by rw [balanceA, debit, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr funded)]),
      magicA⟩,
    ⟨d, foundD, ownerD, sizeD, mintD, walletD, stateD, run.destinationDelegate d foundD, room,
      UInt64.toNat_inj.mp (by rw [balanceD, credit, u64_add_toNat_noWrap room]), magicD⟩⟩

theorem liquidation_preserves_token (b : Slots c metas signers ix pid) (nd : ∀ k, b.nonDup k = true)
    {i : Fin 7} (hiN : i.val ∉ [0, 1, 2]) {s t : SvmState} {dirty : List (Fin 7)}
    (tail : MemStackOr s t (TxCommitFrame.dirtyData b dirty)) (sub : ∀ n ∈ dirty, n ∈ [0, 1, 2]) :
    ∀ x : Ptr, (inSpan (AccountView.ownerPtr (b.slotPtr i.val)) 32 x ∨
      inSpanNat (b.slotPtr i.val + ABI.accDataLenOffset) (8 + (b.acct i).data.size) x) → t.mem x = s.mem x := by
  intro x hx
  have hiInfo := b.slot_info (nd i)
  have ⟨hoOff, h32, h80Off, hPad, hMaxPad⟩ : ABI.accOwnerOffset.toNat = 40 ∧ (32 : UInt64).toNat = 32 ∧
      ABI.accDataLenOffset.toNat = 80 ∧ ABI.maxPermittedDataIncrease.toNat = 10240 ∧
      MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ho := ownerPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h80 := u64_add_toNat_noWrap (a := b.slotPtr i.val) (b := ABI.accDataLenOffset) (by omega)
  have hInI : inSlotFull (b.slotPtr i.val) (b.acct i).data.size x := by
    unfold inSlotFull inSpanNat
    rcases hx with hx | hx
    · unfold inSpan at hx
      omega
    · unfold inSpanNat at hx
      omega
  refine tail x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) (Nat.le_trans hiInfo.1 hInI.1)), ?_⟩)
  rintro ⟨j, hj, ndj, hd⟩
  obtain ⟨j', hj', hEq⟩ := List.mem_map.mp hj
  have hj01 := (Fin.ext hEq.symm) ▸ sub j' hj'
  have hne : j ≠ i := fun eq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj01
    rcases hj01 with rfl | rfl | rfl
    all_goals exact hiN (by simp [← eq])
  have hInfoJ := (b.slot_info ndj).2.1
  have hdBase : (b.dataPtr j.val).toNat = (b.slotPtr j.val).toNat + 88 :=
    dataPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  rcases TxCommitFrame.slotDisjoint hne ndj (nd i) with hsep | hsep
  all_goals
    unfold inSpanNat at hd
    unfold inSlotFull inSpanNat at hInI
    omega
noncomputable def liquidationTransferRun_of_signed (hp : CpiPolicyAgaveToken2022 pid hCpi)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {src dst mint auth : Fin 7} (hsrcN : src.val ∉ [0, 1, 2]) (hdstN : dst.val ∉ [0, 1, 2])
    (hTok : b.key 6 = splToken2022ProgId) (_hNe22 : pid ≠ splToken2022ProgId)
    (srcSize : (b.acct src).data.size = 165) (dstSize : (b.acct dst).data.size = 165)
    (srcOwner : (b.acct src).owner = splToken2022ProgId) (dstOwner : (b.acct dst).owner = splToken2022ProgId)
    (srcMint : (b.acct src).splMint = b.key mint) (dstMint : (b.acct dst).splMint = b.key mint)
    (srcWrite : metaIsWritable metas (b.key src) = true) (dstWrite : metaIsWritable metas (b.key dst) = true)
    {amount : UInt64} {dec : UInt8} {tagU32 : UInt32} {keySeedPtr : Ptr} {bump : UInt8} {s0 post : SvmState}
    (pre : MemStackOr b.sPre s0 (TxCommitFrame.dirtyData b [0, 1, 2])) (hHand0 : s0.cpiHandler = hCpi)
    (_hCaller : s0.callerProgramId = pubkeyToBytes pid) (hSpLo : 449 ≤ s0.stackSp.toNat)
    (hSpHi : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr auth.val) amount dec tagU32 keySeedPtr bump s0 = .ok () post) :
    LiquidationTransferRun b src dst mint amount hCpi post :=
  AbstractToken2022VaultCpi.token2022TransferRunDirty_of_signed (dirty := [0, 1, 2])
    hp b nd hTok srcSize dstSize srcOwner dstOwner srcMint dstMint srcWrite dstWrite pre
    (fun _ hi x hx => liquidation_preserves_token b nd
      (hi.elim (fun h => h ▸ hsrcN) (fun h => h ▸ hdstN)) pre (fun _ h => h) x (Or.inr hx))
    hHand0 hSpLo hSpHi run
private theorem liquidation_exact_tail {b : Slots c metas signers ix pid}
    (nd : ∀ i, b.nonDup i = true) {amount : UInt64} {s post : SvmState} {dirty : List Nat}
    (inputs : TokenInputs b 5 3 4) (accounting : LiquidationTransferPost [0, 1, 2] splToken2022ProgId b 5 3 4 amount s)
    (tail : MemStackOr s post (DirtyData b dirty)) (sub : ∀ i ∈ [0, 1, 2], i ∈ dirty)
    (clean3 : 3 ∉ dirty) (clean5 : 5 ∉ dirty) :
    LiquidationTransferPost dirty splToken2022ProgId b 5 3 4 amount post := by
  have clean (i : Fin 7) (hi : i.val ∉ dirty) (size : (b.acct i).data.size = 165) :
      AccMemUnchanged post s (b.slotPtr i.val) 253 := fun x hx =>
    mem_clean (b := b) (ds1 := []) (tail.weaken fun _ h => Or.inl (Or.inl h))
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i (nd i)) (by simp) (Or.inl hi)
      (by change 253 ≤ 88 + (b.acct i).data.size
          omega) hx
  obtain ⟨a, ha, oa, za, restA⟩ := accounting.srcCommit
  obtain ⟨d, hd, od, zd, restD⟩ := accounting.dstCommit
  refine ⟨fun x hx outside => (tail x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide) hx),
      fun h => outside (Or.inl h)⟩)).trans (accounting.frame x hx fun h => h.elim
        (fun ⟨j, hj, mem, ndj, hit⟩ => outside (Or.inl ⟨j, hj, sub j mem, ndj, hit⟩)) (outside ∘ Or.inr)),
    accounting.srcSize, accounting.dstSize, accounting.srcOwner, accounting.dstOwner,
    accounting.srcMintPre, accounting.dstMintPre,
    ⟨a, committed_tail b (nd 5) inputs.srcWrite ha za (clean 5 clean5 inputs.srcSize), oa, za, restA⟩,
    ⟨d, committed_tail b (nd 3) inputs.dstWrite hd zd (clean 3 clean3 inputs.dstSize), od, zd, restD⟩⟩
private theorem liquidation_fee_above6 {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true) {s : SvmState}
    (frame : MemStackOr b.sPre s (fun x => (b.inDirtyDataSlots [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨
        x.toNat < ACC_MEM_LO.toNat)) :
    ∀ x : Ptr, (b.slotPtr 6).toNat ≤ x.toNat → s.mem x = (b.sPreCpi hCpi).mem x := by
  intro x hx
  have above := Nat.le_trans (b.slot_info (nd 6)).1 hx
  refine frame x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide) above),
    not_or.mpr ⟨fun hit => ?_, Nat.not_lt_of_ge above⟩⟩)
  obtain ⟨j, hj, nj, start, stop⟩ : b.inDirtySlots [0, 1, 2, 5, 3] x := hit.elim
    (fun h => let ⟨j, hj, nj, hjx⟩ := b.inDirtyDataSlots_sub_inDirtySlots h
      ⟨j, List.mem_append_left [5, 3] hj, nj, hjx⟩)
    (fun ⟨j, hj, nj, hjx⟩ => ⟨j, List.mem_append_right [0, 1, 2] hj, nj, hjx⟩)
  have earlier : j.val < 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    omega
  have mono := slotPtr_mono b (Nat.le_of_lt earlier) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
  have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt earlier) nj (nd 6)
  change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
  omega
private theorem liquidation_finish {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (P : DMPCtx c metas signers ix pid) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    {idx n shortfall rawClose cur mid fresh fee : UInt64} {mode side : UInt8} {feeOut post : SvmState}
    (hi : idx.toNat < 8) (num : Input.numAccounts ACC_MEM_LO (b.sPreCpi hCpi) = .ok n (b.sPreCpi hCpi))
    (inputs : TokenInputs b 5 3 4)
    (accounting : LiquidationTransferPost [0, 1, 2] splToken2022ProgId b 5 3 4 fee feeOut)
    (feeFrame : MemStackOr b.sPre feeOut
      (fun x => (b.inDirtyDataSlots [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat))
    (roomOut : StackRoom feeOut 456)
    (tail : liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall mode side
      rawClose cur mid fresh idx feeOut = .ok () post) :
    LiquidationTransferPost (if mode = 1 then [0, 1, 2, 7] else [0, 1, 2]) splToken2022ProgId b 5 3 4 fee post := by
  by_cases mode1 : mode = 1
  · subst mode
    simp only [ite_true]
    obtain ⟨nine, _, _, cursor, _, guards, _, rest⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ tail
    have hdr : AccMemUnchanged feeOut b.sPre (b.slotPtr 0) 88 := fun x hx =>
      mem_clean (b := b) (ds0 := [0, 1, 2]) (ds1 := [5, 3])
        (feeFrame.weaken fun _ h => h.imp_left (Or.imp_left dirty_lift))
        (Nat.lt_of_lt_of_le (by decide : 0 < 7) b.hLen) (b.hNonDup 0 (nd 0)) (by decide) (Or.inr rfl)
        (Nat.le_add_right _ _) hx
    have key0 : readPubkey feeOut (AccountView.keyPtr (b.slotPtr 0)) = b.key 0 :=
      (hdr.readPubkey (off := 8) (FrameAuto.slot_spanValid (slotPrefix (b := b) (i := 0) (w := 88)) (nd 0))
        (by decide)).trans (b.lift_read_keyPtr (i := 0) (nd 0))
    obtain ⟨b8, rfl, ts⟩ := takeover_accounts b.hB hCpi b nd (sF := feeOut)
      (liquidation_fee_above6 (hCpi := hCpi) nd feeFrame) key0 num nine pf
      (size_le P.hD P.szD) (size_le P.hM P.szM) (size_le P.hP P.szP) cursor guards
    have size7 : (c.acctOrEmpty (metas[7]'(by have := b8.hLen
                                              omega)).key).data.size = PflOff.size.toNat := by
      obtain ⟨a, ha, typed, _, _⟩ := ts.account
      change (b8.acct 7).data.size = PflOff.size.toNat
      have old : b8.acct 7 = a := acctOrEmpty_eq_of_lookup ha
      rw [old]
      exact portfolioLayout_totalSize ▸ typed.2.1
    have victim {x : Ptr} (h : PflFoot (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) x) : DirtyData b [0, 1, 2, 7] x :=
      let ⟨j, hj, mem, nj, hit⟩ := dirty_lift (pflFoot_inDirty b nd P h)
      ⟨j, hj, List.mem_append_left [7] mem, nj, hit⟩
    have tailFrame : MemStackOr feeOut post (DirtyData b [0, 1, 2, 7]) :=
      (mode1_rest pf hi ts.frame roomOut rest).1.2.2.2.weaken fun _ h => h.elim victim fun h =>
        h.elim (victim ∘ Or.inl) fun h => h.elim (victim ∘ Or.inr ∘ Or.inl) (span7_dirty b8 ts.canonical size7)
    exact liquidation_exact_tail nd inputs accounting tailFrame (by simp_all) (by decide) (by decide)
  · simp only [mode1, ↓reduceIte]
    rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ idx mode1] at tail
    have frame := (mode0_id_frame_gsum pf hi side _ cur (roomOut.mono (by omega)) tail).2.2.1
    exact liquidation_exact_tail nd inputs accounting
      (frame.weaken fun _ h => dirty_lift (pflFoot_inDirty b nd P h)) (fun _ h => h) (by decide) (by decide)
/-- The actual fee trace and exact Token-2022 accounting in both liquidation modes. -/
theorem handleLiquidate_token2022_fee_exact (hB : AgaveTxBounds c metas signers ix)
    (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId) {post : SvmState}
    (run : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ (b : Slots c metas signers ix pid), (∀ i, b.nonDup i = true) ∧
      ∃ (mode side : UInt8) (slice : LeanSVM.ByteSlice) (n reqQty rawB slotIdx curSlot mid shortfall freshCtx : UInt64)
        (sIn sSettle sFresh : SvmState) (fee : UInt64) (feeIn feeOut : SvmState),
      LiqPrefix ACC_MEM_LO (b.sPreCpi hCpi) post (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2)
        (b.slotPtr 3) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
        slice b.progIdPtr mode side n reqQty rawB slotIdx curSlot mid shortfall freshCtx sIn sSettle sFresh ∧
      StepOK sFresh feeIn 56 ∧ TypedLiqMeta.MPq (b.sPreCpi hCpi) feeIn ∧
      liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx)
        (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
        (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm fee
        (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3)
        (AccountView.keyPtr (b.slotPtr 0)) feeIn = .ok () feeOut ∧
      liqTail (b.slotPtr 0) (b.slotPtr 1) (b.slotPtr 2) (b.slotPtr 6) b.progIdPtr n shortfall mode side
        (liqRawClose shortfall (PortfolioHeader.read sSettle (b.dataPtr 2)).capital
          (Leg.read sSettle (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm reqQty rawB)
        curSlot mid freshCtx slotIdx feeOut = .ok () post ∧
      (fee = 0 ∨ (0 < fee.toNat ∧ (TokenInputs b 5 3 4 →
        LiquidationTransferPost (if mode = 1 then [0, 1, 2, 7] else [0, 1, 2])
          splToken2022ProgId b 5 3 4 fee post))) := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (k := 2048) (by omega)
  obtain ⟨_, _, _, _, _, _, _, slice, _, mode, side, n, reqQty, rawB, idx, cur, mid, shortfall, fresh,
    sIn, sSettle, sFresh, parsed⟩ := liq_prefix_state room0
      (fun _ _ _ _ _ _ _ _ _ hu hc hm hp => (liquidation_accounts hB hCpi hu hc hm hp).choose_spec.choose_spec.1) run
  have trace := parsed
  obtain ⟨unpack, num, checks, md, pd, _, _, _, hi, _, _, _, input, loc, settle, refresh, steps, _,
    fee, feeIn, feeOut, feeStep, metadata, bound, _, feeRun, tail⟩ := parsed
  obtain ⟨b, P, pf, nd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _⟩ := liquidation_accounts hB hCpi unpack checks md pd
  refine ⟨b, nd, mode, side, slice, n, reqQty, rawB, idx, cur, mid, shortfall, fresh, sIn, sSettle, sFresh,
    fee, feeIn, feeOut, trace, feeStep, metadata, feeRun, tail, ?_⟩
  by_cases zero : fee = 0
  · exact Or.inl zero
  refine Or.inr ⟨Nat.pos_of_ne_zero fun h => zero (UInt64.toNat_inj.mp h), fun inputs => ?_⟩
  have active := (findLegLoop_spec (h := loc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨cert2, _, _⟩ := o13_settle_cert pf hi (input.2.room_after (need := 56) (room0.mono (by omega))) active settle
  have mem : MemStackOr sSettle feeIn (fun _ => False) := MemStackOr.trans_same refresh.1 feeStep.2.1
  obtain ⟨header, legs⟩ := pfl_read_frame pf mem (fun _ _ bad => bad)
  have cert := ((o13_stack_cert pf input.1).trans cert2).trans (o13_stack_cert pf mem)
  have room : StackRoom feeIn 904 := (steps.trans feeStep.1).room_after (room0.mono (by omega))
  obtain ⟨_, sD, _, _, ctx, _, _, _, _, _, _, _, _, metaD, spD, transfer⟩ :=
    (liqFeeBlock_readback pf hi _ _ _ _ _ _ _ _ (congrArg PortfolioHeader.capital header)
      (congrArg Leg.lockedMm (legs idx hi)) bound feeRun).resolve_left (fun h => zero h.1)
  have dirtyPre : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b [0, 1, 2]) :=
    (cert.1.trans_same (ctx.w.weaken fun _ h => wall_pflFoot pf hi h)).weaken fun _ h => pflFoot_inDirty b nd P h
  have roomD : StackRoom sD 904 := room.of_sp_eq spD
  have accounting := liquidationTransfer_commit hp b 5 3 4 fee feeOut
    (liquidationTransferRun_of_signed hp b nd (src := 5) (dst := 3) (mint := 4) (auth := 5)
      (by decide) (by decide) inputs.program ne inputs.srcSize inputs.dstSize inputs.srcOwner inputs.dstOwner
      inputs.srcMint inputs.dstMint inputs.srcWrite inputs.dstWrite dirtyPre (metaD.cpi.trans metadata.cpi)
      (metaD.caller.trans metadata.caller) (Nat.le_trans (by decide) roomD.1) roomD.2 transfer)
  have hdr6 : AccMemUnchanged b.sPre sD (b.slotPtr 6) 88 := fun x hx =>
    (mem_clean (b := b) (ds0 := [0, 1, 2]) (ds1 := []) (dirtyPre.weaken fun _ h => Or.inl (Or.inl (dirty_lift h)))
      (Nat.lt_of_lt_of_le (by decide : 6 < 7) b.hLen) (b.hNonDup 6 (nd 6)) (by simp)
      (Or.inr rfl) (Nat.le_add_right _ _) hx).symm
  have keyLo : (b.slotPtr 0).toNat ≤ (b.slotPtr 0 + ABI.accKeyOffset).toNat := by
    have keyOff := u64_add_toNat_noWrap (a := b.slotPtr 0) (b := ABI.accKeyOffset)
      (by change (b.slotPtr 0).toNat + 8 < 2 ^ 64
          have info := (b.slot_info (nd 0)).2.1
          change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + ABI.maxPermittedDataIncrease.toNat < 2 ^ 64 at info
          omega)
    rw [keyOff]
    omega
  obtain ⟨stackFee, _, _, cpiFrame, _, _, _⟩ := tokenTransferCheckedSigned_tok22_frame b nd
    (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl) hp.toAgave ne
    dirtyPre (metaD.cpi.trans metadata.cpi) (metaD.caller.trans metadata.caller) (metaD.priv.trans metadata.priv)
    (Nat.le_trans (by decide) roomD.1) roomD.2 (Nat.le_trans (b.slot_info (nd 0)).1 keyLo)
    (b.keyPtr_spanValid (nd 0)).2 ((b.slot_hdr_info_of_unchanged (nd 6) hdr6).1.trans inputs.program) transfer
  have feeFrame : MemStackOr b.sPre feeOut
      (fun x => (b.inDirtyDataSlots [0, 1, 2] x ∨ b.inDirtySlots [5, 3] x) ∨ x.toNat < ACC_MEM_LO.toNat) :=
    fun x outside => (cpiFrame x (Nat.le_of_not_lt fun h => outside (Or.inr (Or.inr h)))
      fun h => outside (Or.inr (Or.inl (Or.inr h)))).trans (dirtyPre x fun h => outside (h.imp_right (Or.inl ∘ Or.inl)))
  have stackNat : feeOut.stackSp.toNat = sD.stackSp.toNat - 448 := by
    have := congrArg UInt64.toNat stackFee
    rwa [MathAuto.toNat_sub_eq (Nat.le_trans (by decide) roomD.1)] at this
  exact liquidation_finish nd P pf hi num inputs accounting feeFrame
    ⟨by have := roomD.1
        omega, Nat.le_trans (Nat.le_of_eq stackNat) (Nat.le_trans (Nat.sub_le _ _) roomD.2)⟩ tail

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022OpLiqFee."
end Percolator.Verify.AbstractToken2022OpLiqFee
