import Percolator.Verify.AbstractToken2022VaultCpi
namespace Percolator.Verify.AbstractVaultSpecs
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.SplTransferAuto
open TypedArrayAuto WireAuto.CpiBufAuto Percolator.Core.VaultOps
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractToken2022VaultCpi
export Percolator.Verify.AbstractToken2022VaultCpi (Conserves TransferSlots vaultSlots rewardSlots
  StandardTransfer Authorization VaultPost PreGen SplPostGen PostGen Token2022RuntimeGuard
  tokenTransferChecked_tok22_frame tokenTransferCheckedSigned_tok22_frame
  present_of_data_size_pos token_slot_present)
private abbrev Slots (c : Chain) (metas : List TxAccMeta) (signers : List Pubkey)
    (ix : ByteArray) (pid : Pubkey) := TxSlotBundle c metas signers ix pid 7
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}
theorem kernel_checkToken_iff (tok : AccountView) (s s' : SvmState) :
    checkTokenProg tok s = .ok () s' ↔
      (accKey s tok = splTokenProgId ∨ accKey s tok = splToken2022ProgId) ∧ s' = s := by
  simpa [checkTokenProg, and_comm] using
    LeanSVM.Verify.Token2022Specs.checkTokenOr2022ProgWithErr_ok_iff tok PErr.invalidTokenProg s s'
/-- `Kernels.getClockSlot` and `LeanSVM.getClockSlot` agree on every successful read.
    The error code differs, and that code is irrelevant once `sysGetClock` returns 0. -/
theorem kernel_getClock_iff (slot : UInt64) (s s' : SvmState) :
    Percolator.Core.Kernels.getClockSlot s = .ok slot s' ↔
      LeanSVM.getClockSlot s = .ok slot s' := by
  unfold Percolator.Core.Kernels.getClockSlot LeanSVM.getClockSlot LeanSVM.getClock loadU64
  simp only [bind_ok_iff, require_ok_iff, u64_add_0]
theorem peel_vault_prefix {α : Type}
    {f : AccountView × AccountView × AccountView × AccountView × AccountView × AccountView × AccountView ×
      LeanSVM.ByteSlice × Ptr → SolanaM α} {r : α} {t : SvmState}
    (hB : AgaveTxBounds c metas signers ix) {err : UInt64}
    (run : (Input.parseStrict7 ACC_MEM_LO err >>= f) (serializeTxWithCpi c metas signers ix pid hCpi) = .ok r t) :
    ∃ b : Slots c metas signers ix pid, (∀ i, b.nonDup i = true) ∧
      f (b.slotPtr 0, b.slotPtr 1, b.slotPtr 2, b.slotPtr 3, b.slotPtr 4, b.slotPtr 5, b.slotPtr 6,
        ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩, b.progIdPtr) (b.sPreCpi hCpi) = .ok r t := by
  have valid : ValidSerializedInput (serializeTxWithCpi c metas signers ix pid hCpi) ACC_MEM_LO
      (txAccSpecs c metas signers) (UInt64.ofNat ix.size) := hB.valid_input_withCpi pid hCpi
  svm_peel_prefix run with valid
  have count : 7 ≤ metas.length := by simpa only [txAccSpecs_length] using h_count
  have nd (i : Fin 7) :
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup =
        false := by
    apply nonDup_of_marker_on_validInput valid
    obtain ⟨(_ | _ | _ | _ | _ | _ | _ | j), hj⟩ := i
    all_goals first | assumption | omega
  exact ⟨mkStrictBundle hB count nd, fun _ => rfl, run⟩
theorem vaultFlags (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true)
    {α : Type} {rest : SolanaM α} {r : α} {s : SvmState}
    (run : (do
      AccountView.requireSigner (b.slotPtr 2)
      AccountView.requireWritable (b.slotPtr 0)
      AccountView.requireWritable (b.slotPtr 1)
      rest) (b.sPreCpi hCpi) = .ok r s) : b.key 2 ∈ signers ∧ metaIsWritable metas (b.key 0) = true ∧
      metaIsWritable metas (b.key 1) = true ∧ rest (b.sPreCpi hCpi) = .ok r s := by
  svm_peel_named run as [sig, dex, state]
  have facts (i : Fin 7) := ConstructiveChainAuto.slotFacts b i.isLt (nd i)
  exact ⟨(facts 2).signer.mp sig, (facts 0).writable.mp dex, (facts 1).writable.mp state, run⟩
theorem amount_read (b : Slots c metas signers ix pid) (h : 9 ≤ UInt64.ofNat ix.size) :
    (b.sPreCpi hCpi).readU64 (afterAccsPtr ACC_MEM_LO b.specs + 8 + 1) = byteArrayReadU64 ix 1 :=
  (b.sPreCpi_readU64 hCpi _).trans (readIxU64_pre b (off := 1) (err := Err.invalidInstructionData) (by decide)
    ((bind_ok_iff ..).mpr ⟨(), b.sPre, require_succeeds _ _ _ (decide_eq_true h), rfl⟩)).2.2
theorem portfolioHeaderSlot {b : Slots c metas signers ix pid}
    (slot : StateSlot b 1 portfolioLayout.totalSize) : StateSlot b 1 PortfolioHeader.size :=
  ⟨slot.present, Nat.le_trans (by decide) slot.fits, (portfolioLayout.frame_of_spanValid slot.span).hdr_spanValid,
    slot.writable⟩
theorem checkedStateSlot {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} {tail : Unit → SolanaM Unit}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true) (hsz : 4 ≤ sz.toNat)
    (run : (checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err >>= tail) (b.sPreCpi hCpi) = .ok () s) :
    StateSlot b i sz ∧ ((b.acct i).data.size = sz.toNat ∧ (b.acct i).owner = pid ∧
      byteArrayReadU32 (b.acct i).data 0 = magic) ∧ tail () (b.sPreCpi hCpi) = .ok () s := by
  obtain ⟨⟨owner, len, magic⟩, next⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok run
  obtain ⟨a, ha, ho, hs, hm, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd hsz (fun _ _ => rfl)
    (owner.trans ((b.sPreCpi_readPubkey hCpi _).trans b.lift_progId)) len magic
  obtain rfl := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
  exact ⟨⟨ha, Nat.le_of_eq hs.symm, hv, writable⟩, ⟨hs, ho, hm⟩, next⟩
theorem checkedTransfer {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    (sl : TransferSlots) (signer : b.key 2 ∈ signers) (distinct : sl.counterparty ≠ sl.vault)
    {left right err : Ptr} {tail : SolanaM Unit} {t : SvmState}
    (run : (do
      checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr sl.mint.val) (b.slotPtr sl.vault.val) (b.slotPtr 6)
      requireKeyNe left right err
      tail) (b.sPreCpi hCpi) = .ok () t) :
    Authorization b sl ∧ tail (b.sPreCpi hCpi) = .ok () t := by
  svm_symexec run using [checkDexVaultAndMint, checkTokenProg]
  have ht := ((kernel_checkToken_iff ..).mp hcheckTokenOr2022ProgWithErr).1
  have rd := readCpi (hCpi := hCpi) Dex.read b (b.dataPtr 0)
  have ownAt (i : Fin 7) (hnd : b.nonDup i = true) :
      readPubkey (b.sPreCpi hCpi) (AccountView.ownerPtr (b.slotPtr i.val)) = (b.acct i).owner :=
    (b.sPreCpi_readPubkey hCpi _).trans (ConstructiveChainAuto.slotFacts b i.isLt hnd).owner
  exact ⟨⟨signer, ht.imp (fun h => (keyAt b 6 (nd 6)).symm.trans h) (fun h => (keyAt b 6 (nd 6)).symm.trans h),
    (keyAt b sl.mint (nd sl.mint)).symm.trans (hkey.trans (congrArg Dex.quoteMint rd)),
    (keyAt b sl.vault (nd sl.vault)).symm.trans (hkey_1.trans (congrArg Dex.vaultPda rd)),
    (ownAt sl.mint (nd sl.mint)).symm.trans (hkey_2.trans (keyAt b 6 (nd 6))),
    (ownAt sl.vault (nd sl.vault)).symm.trans (hkey_3.trans (keyAt b 6 (nd 6))),
    b.key_ne distinct (nd sl.counterparty) (nd sl.vault)⟩, run⟩
theorem fieldStep {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (nd : b.nonDup i = true) (slot : StateSlot b i sz) {s post : SvmState}
    {act : SolanaM UInt64} {tail : UInt64 → SolanaM Unit} {read : SvmState → Prop}
    {word exactNat : UInt64 → Prop} {bound : Prop} (run : (act >>= tail) s = .ok () post)
    (spec : ∀ v t, act s = .ok v t → read t ∧ word v ∧ exactNat v ∧ bound ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) (fit : off.toNat + 8 ≤ sz.toNat := by decide) :
    ∃ v t, read t ∧ bound ∧ MemStackOr s t (TxCommitFrame.dirtyData b [i]) ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t ∧ act s = .ok v t ∧ tail v t = .ok () post := by
  obtain ⟨v, t, write, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨after, _, _, checked, raw⟩ := spec v t write
  exact ⟨v, t, after, checked, b.dirty_of_fieldWrite nd (by simp) slot.span slot.fits fit raw, raw, write, next⟩
theorem checkedAuthority {field signer : Ptr} {tail : SolanaM Unit} {s t : SvmState}
    (run : (do
      SolanaM.require (!(← pubkeyIsZero field)) PErr.unauthorized
      requireKeyEq signer field PErr.unauthorized
      tail) s = .ok () t) :
    readPubkey s field ≠ Pubkey.zero ∧ readPubkey s signer = readPubkey s field ∧ tail s = .ok () t := by
  obtain ⟨nonzero, next⟩ := SvmPeel.bind_require_ok (PeelFrameAuto.bind_pubkeyIsZero_ok run)
  exact ⟨of_decide_eq_false ((Bool.not_eq_true' _).mp nonzero), PeelFrameAuto.bind_requireKeyEq_ok next⟩
/-- A checked open leg agrees with the live market's funding index and oracle slot. -/
def LiveLeg (l : Leg) (m : Market) (slot : UInt64) : Prop := m.magic = MAGIC_MARKET ∧ l.bankruptMark = 0 ∧
  l.entryK = (if l.side == SIDE_LONG then m.kLong else m.kShort) ∧ (m.lastOracleSlot ≠ slot ∨ l.postOracle = 1)
/-- Programs built from pure reads, scratch-stack writes and arithmetic preserve runtime handler and privileges. -/
private def RtMeta (s t : SvmState) : Prop :=
  t.cpiHandler = s.cpiHandler ∧ t.callerProgramId = s.callerProgramId ∧
    t.callerSlotPrivileges = s.callerSlotPrivileges ∧ t.callerSlotOrigDataLens = s.callerSlotOrigDataLens
private theorem RtMeta.refl (s : SvmState) : RtMeta s s := ⟨rfl, rfl, rfl, rfl⟩
private theorem RtMeta.trans {s t u : SvmState} (h : RtMeta s t) (g : RtMeta t u) : RtMeta s u :=
  ⟨g.1.trans h.1, g.2.1.trans h.2.1, g.2.2.1.trans h.2.2.1, g.2.2.2.trans h.2.2.2⟩
private def RtPres {α : Type} (m : SolanaM α) : Prop :=
  ∀ s a s', m s = .ok a s' → RtMeta s s'
private theorem RtPres.of_pureM {α : Type} {m : SolanaM α} (hp : PureM m) : RtPres m :=
  fun s a s' h => hp s a s' h ▸ RtMeta.refl _
private theorem RtPres.bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : RtPres m) (hf : ∀ a, RtPres (f a)) : RtPres (m >>= f) := fun s b s' h =>
  have ⟨a, s1, h1, h2⟩ := (bind_ok_iff ..).mp h
  (hm s a s1 h1).trans (hf a s1 b s' h2)
private theorem RtPres.md (a b denom : UInt64) : RtPres (LeanSVM.Math.mulDiv64 a b denom) := fun s q s' h =>
  (mulDiv64_state_eq a b denom q s s' h).elim (· ▸ RtMeta.refl _) (· ▸ ⟨rfl, rfl, rfl, rfl⟩)
private theorem liveLegRt (f lp m pid cur : Ptr) : RtPres (verifyLegFreshAgainstMkt f lp m pid cur true) := by
  unfold verifyLegFreshAgainstMkt effQtyCeil computeMarginWithAdlFloor computeMarginReq LeanSVM.Math.mulDiv64Ceil
  simp only [Bool.or_true, ↓reduceIte]
  repeat' with_reducible first
    | exact RtPres.of_pureM SvmPeel.PureOp.pureM
    | apply RtPres.bind
    | exact RtPres.md _ _ _
    | intro _
    | split
private structure FreshFrame (n : Nat) (s t : SvmState) : Prop where
  stack : StackStep s t n
  rt : RtMeta s t
  above : ∀ x : Ptr, s.stackSp.toNat ≤ x.toNat → t.mem x = s.mem x
private theorem FreshFrame.refl (s : SvmState) (n : Nat) : FreshFrame n s s :=
  ⟨StackStep.refl s n, RtMeta.refl s, fun _ _ => rfl⟩
private theorem FreshFrame.trans {n m : Nat} {s t u : SvmState}
    (h : FreshFrame n s t) (g : FreshFrame m t u) : FreshFrame (n + m) s u :=
  ⟨h.stack.trans g.stack, h.rt.trans g.rt, fun x hx => (g.above x (Nat.le_trans h.stack.2 hx)).trans (h.above x hx)⟩
private theorem live_leg {f lp m pidPtr cur : Ptr} {s t : SvmState} (room : StackRoom s 40)
    (h : verifyLegFreshAgainstMkt f lp m pidPtr cur true s = .ok () t) :
    FreshFrame 40 s t ∧ accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur := by
  have guards := Percolator.Core.Kernels.Specs.verifyLegFreshAgainstMkt_spec f lp m pidPtr cur true s t h
  obtain ⟨bank, funding, oracle, _⟩ := guards.resolve_right fun bad => Bool.noConfusion bad.2.1
  have rt := liveLegRt f lp m pidPtr cur s () t h
  unfold verifyLegFreshAgainstMkt at h
  svm_symexec +split h using [effQtyCeil, Percolator.Core.Kernels.Specs.margin_frame]
  all_goals exact ⟨⟨hstack.mono (by decide), rt,
    fun x hx => hframe.mem x (not_or.mpr ⟨Nat.not_lt.mpr hx, id⟩)⟩, hkey, hreq, hreq_1, bank, funding, oracle⟩
/-- Evidence that the checked market was obtained by searching the serialized trailing accounts. -/
def TrailLeg (s : SvmState) (lp pidPtr start count cur : Ptr) : Prop :=
  ∃ m, m ≠ 0 ∧ findMktInTrailLoop start (lp + LegOff.market) count s = .ok m s ∧
    accKey s m = (Leg.read s lp).market ∧ s.mem m = ABI.nonDupMarker ∧
    accOwner s m = readPubkey s pidPtr ∧ s.readU64 (m + ABI.accDataLenOffset) = Market.size ∧
    LiveLeg (Leg.read s lp) (Market.read s (AccountView.dataPtr m)) cur
private theorem trail_leg {f lp ctx cur : Ptr} {s t : SvmState}
    (noArr : s.readU64 (ctx + 16) = 0) (room : StackRoom s 40)
    (h : verifyLegMktFresh f lp ctx cur true s = .ok () t) :
    FreshFrame 40 s t ∧ TrailLeg s lp (s.readU64 (ctx + 0)) (s.readU64 (ctx + 24)) (s.readU64 (ctx + 32)) cur := by
  unfold verifyLegMktFresh at h
  svm_symexec +split h using [FreshCtx.get_progId, FreshCtx.get_mktArr, FreshCtx.get_nArr,
    FreshCtx.get_trailStart, FreshCtx.get_trailCnt, AbstractTradeAndLiqSpecs.findMktInTrailLoop_readback, live_leg]
  subst hs₁
  exact ⟨hverifyLegFreshAgainstMkt_1, mFound, hreq, hfindMktInTrailLoop, (hfindMktInTrailLoop_1 hreq).1,
    (hfindMktInTrailLoop_1 hreq).2, hverifyLegFreshAgainstMkt_2, hverifyLegFreshAgainstMkt_3,
    hverifyLegFreshAgainstMkt_4⟩
private theorem leg_kept {f : Ptr} {j : UInt64} {s t : SvmState} {n : Nat}
    (hf : SpanValid f portfolioLayout.totalSize) (hj : j.toNat < MAX_LEGS.toNat)
    (sp : s.stackSp.toNat ≤ STACK_MEM_HI.toNat) (h : FreshFrame n s t) :
    Leg.read t (legPtrAt f j) = Leg.read s (legPtrAt f j) := by
  have valid : SpanValid (legPtrAt f j) Leg.size :=
    portfolioLayout.slot_spanValid (portfolioLayout.frame_of_spanValid hf) hj
  exact Leg.read_eq_of_mem_agree valid fun x hx => (h.above x (Nat.le_trans sp (Nat.le_trans valid.1 hx.1))).symm
/-- Every active, nonflat slot supplies its own same-slot refresh and live market witness. -/
def SiblingsFresh (s : SvmState) (f pidPtr start count cur first : Ptr) : Prop :=
  ∀ j : UInt64, first ≤ j → j < MAX_LEGS →
    let lp := legPtrAt f j
    let leg := Leg.read s lp
    leg.active ≠ 0 → leg.side ≠ SIDE_FLAT →
      leg.lastRefreshSlot = cur ∧ leg.bankruptMark = 0 ∧ leg.cachedMm ≤ leg.lockedMm ∧
      ∃ checked : SvmState, Leg.read checked lp = leg ∧ (∀ x, ACC_MEM_LO.toNat ≤ x.toNat → checked.mem x = s.mem x) ∧
        TrailLeg checked lp pidPtr start count cur
private theorem all_fresh {f ctx cur i : Ptr} {s s0 t : SvmState} {k : Nat} (pre : FreshFrame k s0 s)
    (hf : SpanValid f portfolioLayout.totalSize) (noArr : s.readU64 (ctx + 16) = 0)
    (hc0 : ctx ≠ 0) (hi : ctx.toNat + 40 < 2 ^ 64) (lo : (MAX_LEGS.toNat - i.toNat) * 40 ≤ s.stackSp.toNat)
    (top : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat) (ctxTop : s.stackSp.toNat ≤ ctx.toNat)
    (h : checkAllLegsFreshLoop f ctx cur i true s = .ok () t) :
    FreshFrame (k + (MAX_LEGS.toNat - i.toNat) * 40) s0 t ∧
      SiblingsFresh s0 f (s.readU64 (ctx + 0)) (s.readU64 (ctx + 24)) (s.readU64 (ctx + 32)) cur i := by
  by_cases stop : i ≥ MAX_LEGS
  · rw [checkAllLegsFreshLoop, dite_eq_left stop] at h
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp h
    exact ⟨pre.trans (.refl _ _), fun j hj hjl => (by svm_u64_arith : False).elim⟩
  have lt := UInt64.not_le.mp stop
  have top' := Nat.le_trans pre.stack.2 top
  have hin := UInt64.lt_iff_toNat_lt.mp lt
  have hn := LoopAuto.idx_succ_toNat lt
  rw [checkAllLegsFreshLoop, dite_eq_right stop] at h
  let l := Leg.read s (legPtrAt f i)
  obtain ⟨mid, frame, here, next⟩ : ∃ mid, FreshFrame 40 s mid ∧
      (l.active ≠ 0 → l.side ≠ SIDE_FLAT → l.lastRefreshSlot = cur ∧ l.bankruptMark = 0 ∧
        l.cachedMm ≤ l.lockedMm ∧
        TrailLeg s (legPtrAt f i) (s.readU64 (ctx + 0)) (s.readU64 (ctx + 24)) (s.readU64 (ctx + 32)) cur) ∧
      checkAllLegsFreshLoop f ctx cur (i + 1) true mid = .ok () t := by
    svm_symexec +split h using [trail_leg]
    all_goals first
      | exact ⟨s, .refl _ _, fun ha => absurd ha hc, h⟩
      | exact ⟨s, .refl _ _, fun _ hs => absurd hs hc_1, h⟩
      | exact ⟨_, hverifyLegMktFresh_1, fun _ _ => ⟨hreq, hreq_1.1, hreq_1.2, hverifyLegMktFresh_2⟩, h⟩
  have remaining := frame.stack.1
  have budget : k + 40 + (MAX_LEGS.toNat - (i + 1).toNat) * 40 = k + (MAX_LEGS.toNat - i.toNat) * 40 := by omega
  have rd (o : Ptr) (ho : o.toNat + 8 ≤ 40) : mid.readU64 (ctx + o) = s.readU64 (ctx + o) := by
    have ha := u64_add_toNat_noWrap (a := ctx) (b := o) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx =>
      frame.above x (Nat.le_trans ctxTop (Nat.le_trans (by omega) hx.1))
  obtain ⟨tailFrame, tail⟩ := all_fresh (pre.trans frame) hf ((rd 16 (by decide)).trans noArr) hc0 hi (by omega)
    top (Nat.le_trans frame.stack.2 ctxTop) next
  rw [rd 0 (by decide), rd 24 (by decide), rd 32 (by decide)] at tail
  refine ⟨budget ▸ tailFrame, fun j hji hj => ?_⟩
  by_cases eq : j = i
  · subst j
    dsimp only
    rw [← leg_kept hf hin top pre]
    intro ha hs
    obtain ⟨slot, bank, locked, trail⟩ := here ha hs
    exact ⟨slot, bank, locked, s, rfl, fun x hx => pre.above x (Nat.le_trans (Nat.le_trans top (by decide)) hx), trail⟩
  exact tail j (by svm_u64_arith) hj
termination_by MAX_LEGS.toNat - i.toNat
decreasing_by omega
private abbrev contextPtr : Ptr := STACK_MEM_HI - 80
private def contextState (s : SvmState) (pidPtr start count : Ptr) : SvmState :=
  ((((({ s with stackSp := contextPtr }).writeU64 (contextPtr + 0) pidPtr).writeU64
    (contextPtr + 8) 0).writeU64 (contextPtr + 16) 0).writeU64
      (contextPtr + 24) start).writeU64 (contextPtr + 32) count
theorem withdraw_fresh {b : Slots c metas signers ix pid} {tail : SolanaM Unit} {start count : Ptr}
    {post : SvmState} (hf : SpanValid (b.dataPtr 1) portfolioLayout.totalSize)
    (h : (do
      let curSlot ← Percolator.Core.Kernels.getClockSlot
      let freshCtx ← stackAlloc FreshCtx.size
      FreshCtx.set_progId freshCtx b.progIdPtr
      FreshCtx.set_mktArr freshCtx 0
      FreshCtx.set_nArr freshCtx 0
      FreshCtx.set_trailStart freshCtx start
      FreshCtx.set_trailCnt freshCtx count
      checkAllLegsFreshLoop (b.dataPtr 1) freshCtx curSlot 0 true
      tail) (b.sPreCpi hCpi) = .ok () post) : ∃ fresh, MemStackOr b.sPre fresh (TxCommitFrame.dirtyData b []) ∧
      (∀ j, j < MAX_LEGS → Leg.read fresh (legPtrAt (b.dataPtr 1) j) = Leg.read b.sPre (legPtrAt (b.dataPtr 1) j)) ∧
      449 ≤ fresh.stackSp.toNat ∧ fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      fresh.cpiHandler = hCpi ∧ fresh.callerProgramId = pubkeyToBytes pid ∧
      fresh.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧
      fresh.callerSlotOrigDataLens = b.sPre.callerSlotOrigDataLens ∧
      SiblingsFresh b.sPre (b.dataPtr 1) b.progIdPtr start count c.slot 0 ∧ tail fresh = .ok () post := by
  obtain ⟨cur, clk, hClk, run⟩ := (bind_ok_iff ..).mp h
  have hReset := serializeTx_resets_runtime c metas signers ix pid
  have hSp0 : (b.sPreCpi hCpi).stackSp = STACK_MEM_HI := hReset.1
  have top : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_of_eq (congrArg _ hSp0)
  obtain ⟨tClk, hGet, hClkFr, hClkSp, _⟩ := SlotFrameAuto.getClockSlot_succeeds (b.sPreCpi hCpi)
    ⟨hSp0 ▸ by decide, top⟩ (hSp0 ▸ by decide)
  cases ((kernel_getClock_iff ..).mp hClk).symm.trans hGet
  have hClkSp' : clk.stackSp = STACK_MEM_HI - 40 := UInt64.toNat_inj.mp (hClkSp.trans (congrArg (·.toNat - 40) hSp0))
  obtain ⟨fc, _, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  obtain rfl : fc = contextPtr := hfc.trans (congrArg (· - _) hClkSp')
  iterate 5 svm_peel run
  obtain ⟨_, fresh, hFresh, next⟩ := (bind_ok_iff ..).mp run
  have sf : FreshFrame 80 (b.sPreCpi hCpi) (contextState clk b.progIdPtr start count) := by
    refine ⟨⟨hSp0 ▸ (by decide : STACK_MEM_HI.toNat - 80 ≤ contextPtr.toNat),
      hSp0 ▸ (by decide : contextPtr.toNat ≤ STACK_MEM_HI.toNat)⟩,
      ⟨hClkFr.cpiEq, hClkFr.progEq, hClkFr.privEq,
        (show (contextState clk b.progIdPtr start count).callerSlotOrigDataLens = clk.callerSlotOrigDataLens from
          rfl).trans (let ⟨_, _, e⟩ := TypedToken2022Guard.getClockSlot_plain hGet
          e ▸ rfl)⟩, fun x hx => ?_⟩
    have kp (st : SvmState) (o v : Ptr) (ho : (contextPtr + o).toNat + 8 ≤ STACK_MEM_HI.toNat) :
        (st.writeU64 (contextPtr + o) v).mem x = st.mem x :=
      stackOnly_preserves_accMem (stackOnly_writeU64 v ho) (hSp0 ▸ hx)
    refine Eq.trans ?_ (hClkFr.memEq x (hSp0 ▸ hx) id)
    simp (disch := decide) only [contextState, kp]
  have ⟨ff, hfresh⟩ := all_fresh (i := 0) (ctx := contextPtr) sf hf (by
      simp (disch := first | decide | svm_disj) only [contextState, readU64_writeU64_same',
        readU64_writeU64_disjoint_span]) (by decide) (by decide)
    (show (MAX_LEGS.toNat - (0 : UInt64).toNat) * 40 ≤ contextPtr.toNat by decide)
    top (Nat.le_refl _) hFresh
  simp (disch := first | decide | svm_disj) only [contextState, readU64_writeU64_same',
    readU64_writeU64_disjoint_span] at hfresh
  exact ⟨fresh, fun x hx => ff.above x (Nat.le_of_not_gt fun hs => hx (Or.inl hs)),
    fun j hj => (leg_kept hf (UInt64.lt_iff_toNat_lt.mp hj) top ff).trans (readCpi Leg.read b _),
    Nat.le_trans (hSp0 ▸ by decide) ff.stack.1, ff.stack.2, ff.rt.1, ff.rt.2.1.trans hReset.2.2.2.2, ff.rt.2.2.1,
    ff.rt.2.2.2,
    (readCpi (fun s _ => SiblingsFresh s _ _ _ _ _ 0) b 0).mp hfresh, next⟩
end Percolator.Verify.AbstractVaultSpecs
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultSpecs."
