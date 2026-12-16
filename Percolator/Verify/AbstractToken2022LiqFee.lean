/-
  Percolator.Verify.AbstractToken2022LiqFee — Token-2022 liquidation fee stage (`FeeStage`,
  `fee_stage`, `FeeStage.agree6`) via `AbstractToken2022VaultOps.liquidationTransfer_commit`.
-/
import Percolator.Verify.AbstractToken2022Vault
import Percolator.Verify.AbstractTradeWire2
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractToken2022LiqFee

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire1 Percolator.Verify.AbstractTradeWire2
open Percolator.Verify.AbstractKernelInvPfl Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.TypedLiqId Percolator.Verify.TypedLiqEnv4
open Percolator.Verify.TypedLiqMeta (MPq)
open Percolator.Verify.TypedVaultWire (DirtyOK)
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractToken2022VaultBase
  Percolator.Verify.AbstractToken2022VaultOps Percolator.Verify.AbstractToken2022OpLiqFee
open Percolator.Verify.AbstractToken2022Scope Percolator.Verify.AbstractToken2022Vault

/-- A liquidation tail writing program records transports the complete committed token image. -/
private theorem token_commit_transport {c metas signers ix pid}
    (b : Slots c metas signers ix pid) {i : Fin 7} {s t : SvmState} {a : ChainAcct}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true)
    (found : (commitTx c metas signers s).accts (b.key i) = some a)
    (size : a.data.size = 165) (clean : AccMemUnchanged t s (b.slotPtr i.val) 253) :
    ∃ a', (commitTx c metas signers t).accts (b.key i) = some a' ∧
      a'.owner = a.owner ∧ a'.data = a.data := by
  have lookup (u : SvmState) := commitTx_writable_at_slot c metas signers u writable
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (show (metas[i.val]'_).key = b.key i from rfl) (b.hNonDup i nd)
  cases Option.some.inj ((lookup s).symm.trans found)
  have valid : SpanValid (b.slotPtr i.val) 253 :=
    slot_spanValid (slot_base_span (by simp [slotSize, ABI.maxPermittedDataIncrease])) nd
  have bound : (b.slotPtr i.val).toNat + 253 < 2 ^ 64 := valid.2
  rw [readChainAcctFromSlot_size] at size
  refine ⟨_, lookup t, clean.readPubkey valid (off := 40) (by decide), ?_⟩
  have len : (s.readU64 (b.slotPtr i.val + 80)).toNat = 165 := size
  change readByteArray t (b.dataPtr i.val) (t.readU64 (b.slotPtr i.val + 80)).toNat =
    readByteArray s (b.dataPtr i.val) (s.readU64 (b.slotPtr i.val + 80)).toNat
  rw [clean.readU64 valid (off := 80) (by decide), len]
  refine congrArg ByteArray.mk (congrArg Array.ofFn (funext fun j => clean _ ?_))
  have ptr : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (by omega)
  have off := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := j.val) (by omega)
  refine ⟨by omega, ?_⟩
  change _ < (b.slotPtr i.val).toNat + 253
  omega

section LiquidationFee
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}

private theorem data_clear {b : TxSlotBundle c metas signers ix progId 7} {i : Fin 7} {ds : List Nat}
    (nd : b.nonDup i = true) (clean : i.val ∉ ds) {sz : UInt64} (fit : sz.toNat ≤ (b.acct i).data.size)
    (x : Ptr) (hx : inSpan (b.dataPtr i.val) sz x) : ¬ (b.inDirtySlots ds x ∨ x.toNat < ACC_MEM_LO.toNat) :=
  have r := FrameAuto.slot_data_span nd (Nat.le_add_right_of_le fit)
  fun h => slot_avoid b (ds0 := []) (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i nd) clean
    ⟨Nat.le_trans r.1 hx.1, Nat.lt_of_lt_of_le hx.2 r.2⟩ (Or.inl nofun) (Or.imp_left Or.inr h)

theorem lt3 {j : Nat} (h : j ∈ [0, 1, 2]) : j < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  omega

theorem key_ne {w : TypedWorld} (hInv : Inv w c) {k : Pubkey} {a : ChainAcct} (e : c.accts k = some a)
    {N : Nat} (z : a.data.size = N) : (N ≠ 165 → k ≠ w.vaultKey) ∧ (N ≠ 136 → k ≠ w.dexKey) :=
  let h := key_ne_of_size (k := k) hInv
  ⟨fun hv => h.1 (TypedSimpleWire.acctOrEmpty_some_eq e ▸ z ▸ hv),
   fun hd => h.2 (TypedSimpleWire.acctOrEmpty_some_eq e ▸ z ▸ hd)⟩

theorem portfolio_dirty {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId n} {i : Fin n}
    {t : SvmState} {a : ChainAcct} (old : c.accts (b.key i) = some a) (typed : IsPflAcct w.progId a)
    (rd : TxCommitFrame.SlotReadback b t i) (link : (PortfolioHeader.read t (b.dataPtr i.val)).dex = (pflOf a).dex)
    (sum : (pflOf a).dex = w.dexKey → GSum t (b.dataPtr i.val)) :
    DirtyOK w c (commitTx c metas signers t) (b.key i) := by
  have eq : b.acct i = a := acctOrEmpty_eq_of_lookup old
  obtain ⟨hdr, legs⟩ := rd.readArray portfolioLayout (eq ▸ Nat.le_of_eq typed.2.1.symm)
  exact .of_lookups old rd.lookup
    (fun hm => absurd (hm.2.1.symm.trans ((rd.data_size_eq.trans (congrArg (·.data.size) eq)).trans typed.2.1))
      (by decide))
    (fun _ key => TypedCommitAndSplBridge.pflMmExact_of_svmActiveLegSum hdr legs
      (sum ((congrArg PortfolioHeader.dex hdr).trans link ▸ key)))
    (fun hm => absurd (hm.2.1.symm.trans typed.2.1) (by decide))
    (fun hr => absurd (typed.2.2.symm.trans hr.2.2) (by decide))

def TrackedPost (d m p : Ptr) (s t : SvmState) (fee : Nat) : Prop :=
  MktGlobalInv (Market.read t m) ∧ DexBucketsConserved (Dex.read t d) ∧ GSum t p ∧
    mktFrozenFields (Market.read t m) = mktFrozenFields (Market.read s m) ∧
    (Dex.read t d).quoteMint = (Dex.read s d).quoteMint ∧ (Dex.read t d).vaultPda = (Dex.read s d).vaultPda ∧
    (Dex.read t d).vaultBalance.toNat + fee = (Dex.read s d).vaultBalance.toNat

structure FeeStage (w : TypedWorld) (b : TxSlotBundle c metas signers ix w.progId 7)
    (hCpi : VerifyCpiHandler) (sFee : SvmState) (slotIdx : UInt64) (dsS : List Nat) (fee : Nat) : Prop where
  hdsS : ∀ j, j ∈ dsS → j = 3 ∨ j = 5
  dexNe : b.key 0 ≠ w.dexKey → ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.dexKey) ∨
    (∀ dA : ChainAcct, c.accts w.dexKey = some dA →
      ∃ d', (commitTx c metas signers sPost).accts w.dexKey = some d' ∧
        d'.owner = dA.owner ∧ d'.data = dA.data)
  splCommit : ∀ {sPost : SvmState} {ds : List Nat},
    MemStackOr sFee sPost (DirtyData b ds) → (∀ j ∈ ds, j < 3 ∨ j = 7) →
    (∀ j (hj : j < metas.length), j ∈ dsS → DirtyOK w c (commitTx c metas signers sPost) (metas[j]'hj).key) ∧
    (∀ vA : ChainAcct, c.accts w.vaultKey = some vA →
      ((∀ j (hj : j < metas.length), j ∈ dsS → (metas[j]'hj).key ≠ w.vaultKey) →
        ∃ a', (commitTx c metas signers sPost).accts w.vaultKey = some a' ∧
          a'.owner = vA.owner ∧ a'.data = vA.data) →
      vA.isCollateralTokenFor splToken2022ProgId → vA.splDelegateOpt = 0 →
      ∃ v', (commitTx c metas signers sPost).accts w.vaultKey = some v' ∧ v'.isCollateralTokenFor splToken2022ProgId ∧
        v'.splMint = vA.splMint ∧ v'.splOwner = vA.splOwner ∧ v'.splDelegateOpt = 0 ∧
        (if b.key 0 = w.dexKey then v'.splAmount.toNat + fee = vA.splAmount.toNat
         else vA.splAmount.toNat ≤ v'.splAmount.toNat))
  foot : MemStackOr (b.sPreCpi hCpi) sFee (fun x => (DirtyData b [0, 1, 2] x ∨ b.inDirtySlots dsS x) ∨
    x.toNat < ACC_MEM_LO.toNat)
  id : DMId (b.sPreCpi hCpi) sFee (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2)
  keeps : MktGlobalInv (Market.read (b.sPreCpi hCpi) (b.dataPtr 1)) →
    DexBucketsConserved (Dex.read (b.sPreCpi hCpi) (b.dataPtr 0)) → GSum (b.sPreCpi hCpi) (b.dataPtr 2) →
    TrackedPost (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2) (b.sPreCpi hCpi) sFee fee
  act : (Leg.read sFee (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0
  room : StackRoom sFee 456

theorem fee_stage {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFeeIn sFee : SvmState} {cap lock liqFee slotIdx : UInt64}
    (accounts : DMPCtx c metas signers ix w.progId) (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ i, b.nonDup i = true) (hInv : Inv w c) (hPol : CpiPolicyAgave w.progId hCpi)
    (policy22 : CpiPolicyAgaveToken2022 w.progId hCpi)
    (scope : Token2022TransferScope w .liquidate c metas signers ix)
    (_h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (_hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas signers)
    (_hScope : w.VaultSeedScope .liquidate metas) (hi : slotIdx.toNat < 8) (room : StackRoom sFeeIn (448 + 456))
    (cert : TxCert (b.sPreCpi hCpi) sFeeIn (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hAct : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).active ≠ 0)
    (capital : (PortfolioHeader.read sFeeIn (b.dataPtr 2)).capital = cap)
    (lockedMm : (Leg.read sFeeIn (legPtrAt (b.dataPtr 2) slotIdx)).lockedMm = lock)
    (hMP : MPq (b.sPreCpi hCpi) sFeeIn) (hLe : liqFee.toNat ≤ cap.toNat + lock.toNat)
    (hVM : checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr 4) (b.slotPtr 5) (b.slotPtr 6)
      (b.sPreCpi hCpi) = .ok () (b.sPreCpi hCpi))
    (hFeeBlk : liqFeeBlock (b.dataPtr 0) (b.dataPtr 2) (legPtrAt (b.dataPtr 2) slotIdx) cap lock liqFee
      (b.slotPtr 6) (b.slotPtr 5) (b.slotPtr 4) (b.slotPtr 3) (AccountView.keyPtr (b.slotPtr 0)) sFeeIn = .ok () sFee) :
    ∃ ds fee, FeeStage w b hCpi sFee slotIdx ds fee := by
  obtain ⟨hF, hI, hK, prefixSum⟩ := cert
  have prefixFrame : MemStackOr b.sPre sFeeIn (b.inDirtyDataSlots [0, 1, 2]) :=
    hF.weaken fun _ => pflFoot_inDirty b hnd accounts
  rcases liqFeeBlock_readback pf hi _ _ liqFee _ _ _ _ _ capital lockedMm hLe hFeeBlk with
    ⟨-, rfl⟩ | ⟨_, sD, H, L, ctxD, magic, dexKey, active, _, locked, leg, C, V, runtime, hspD, hCPI⟩
  · refine ⟨[], 0, nofun, fun _ {_ _} _ _ => Or.inl (fun _ _ h => nomatch h),
      fun _ _ => ⟨nofun, fun vA _ keepV init del => ?_⟩,
      prefixFrame.weaken (fun _ => Or.inl ∘ Or.inl ∘ dirty_lift), hI, fun mk dx gs =>
        ⟨(hK mk dx).1, (hK mk dx).2.2.2.2.2, prefixSum gs, (hK mk dx).2.1, (hK mk dx).2.2.1, (hK mk dx).2.2.2.1,
          congrArg UInt64.toNat (hK mk dx).2.2.2.2.1⟩, hAct, room.mono (by omega)⟩
    obtain ⟨v', hv', ow, da⟩ := keepV nofun
    obtain ⟨t, m, ow', dl, bl⟩ := token_eq_of_data_eq ow da
    refine ⟨v', hv', t.mpr init, m, ow', dl.trans del, ?_⟩
    split
    all_goals simp [bl]
  · have sum := gsum_of_delta pf hi ctxD rfl rfl hAct active fun _ => by
      have := congrArg UInt64.toNat lockedMm
      omega
    have frame := prefixFrame.trans_same ((ctxD.w.weaken fun _ h => wall_pflFoot pf hi h).weaken
      fun _ => pflFoot_inDirty b hnd accounts)
    obtain ⟨_, _, hVltOff⟩ := TypedVaultWire.checkDexVaultAndMint_tok_vault b hnd hVM
    have frameD : MemStackOr b.sPre sD (TxCommitFrame.dirtyData b ([0, 1, 2] : List (Fin 7))) := frame
    have seed := FrameAuto.slot_subspan (b := b) (i := 0) (off := ABI.accKeyOffset) (w := 32) (hnd 0)
      (Nat.le_trans (by decide) (Nat.le_add_left 10240 _))
    have hb := (room.of_sp_eq hspD).mono (by decide : 449 ≤ 448 + 456)
    have hCallerD := runtime.2.trans (hMP.2.trans (serializeTx_resets_runtime c metas signers ix w.progId).2.2.2.2)
    have clr {i : Fin 7} := data_clear (b := b) (i := i) (ds := [5, 3]) (hnd i)
    have inputs := scope.inputs b
    obtain ⟨hstk, _, _, hFr, _, _, _⟩ := tokenTransferCheckedSigned_tok22_frame
      b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5) (by decide) (by decide) (by decide) (Or.inl rfl)
      hPol w.hProgNe2022 frameD (runtime.1.trans hMP.1) hCallerD (runtime.3.trans hMP.3) hb.1 hb.2
      (Nat.le_trans (b.slot_info (hnd 0)).1 seed.1) (FrameAuto.slot_spanValid seed (hnd 0)).2
      ((b.slot_hdr_info_of_unchanged (hnd 6) (b.hdr_unchanged_of_inDirtyDataSlots frame (hnd 6))).1.trans
        inputs.program) hCPI
    have cpiMem : MemStackOr sD sFee (fun x => b.inDirtySlots [5, 3] x ∨ x.toNat < ACC_MEM_LO.toNat) :=
      fun x hx => hFr x (Nat.le_of_not_lt fun h => hx (.inr (.inr h))) fun h => hx (.inr (.inl h))
    have eD := Dex.read_eq_of_memStackOr pf.vd cpiMem (clr (i := 0) (by decide) (size_le accounts.hD accounts.szD))
    have eM := Market.read_eq_of_memStackOr pf.vm cpiMem (clr (i := 1) (by decide) (size_le accounts.hM accounts.szM))
    obtain ⟨eH, eL⟩ := pfl_read_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP))
    have bck {D : Dex} (hC : liqFee.toNat ≤ D.totalCapital.toNat) (hV : liqFee.toNat ≤ D.vaultBalance.toNat) :
        (feeDex D liqFee).vaultBalance.toNat + liqFee.toNat = D.vaultBalance.toNat ∧
          (DexBucketsConserved D → DexBucketsConserved (feeDex D liqFee)) := by
      simp only [feeDex, DexBucketsConserved]
      svm_u64_arith
    have accounting := liquidationTransfer_commit policy22 b 5 3 4 liqFee sFee
      (liquidationTransferRun_of_signed policy22 b hnd (src := 5) (dst := 3) (mint := 4) (auth := 5)
        (by decide) (by decide) inputs.program w.hProgNe2022 inputs.srcSize inputs.dstSize inputs.srcOwner
        inputs.dstOwner inputs.srcMint inputs.dstMint inputs.srcWrite inputs.dstWrite frameD
        (runtime.1.trans hMP.1) hCallerD hb.1 hb.2 hCPI)
    have hSpEq : sFee.stackSp.toNat = sD.stackSp.toNat - 448 :=
      (congrArg UInt64.toNat hstk).trans (MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hb.1))
    refine ⟨[5, 3], liqFee.toNat, fun j h => (by simpa using h : j = 5 ∨ j = 3).symm,
      fun nt => (nt (scope.tracked b)).elim, ?_,
      (frame.trans cpiMem).weaken fun _ h => h.elim (Or.inl ∘ Or.inl ∘ dirty_lift) (Or.imp_left Or.inr),
      hI.trans (DMId.trans ⟨ctxD.rd ▸ rfl, ctxD.rm ▸ rfl, ctxD.rm ▸ rfl, ctxD.rh ▸ magic, ctxD.rh ▸ dexKey⟩
        (dmid_of_reads eD eM eH)),
      fun market dex gs =>
        let keep := hK market dex
        let eDf := eD.trans ctxD.rd
        ⟨(eM.trans ctxD.rm) ▸ keep.1, eDf ▸ (bck C V).2 keep.2.2.2.2.2,
          gsum_frame pf cpiMem (clr (i := 2) (by decide) (size_le accounts.hP accounts.szP)) (sum (prefixSum gs)),
          (eM.trans ctxD.rm) ▸ keep.2.1, eDf ▸ keep.2.2.1, eDf ▸ keep.2.2.2.1,
          (congrArg (·.vaultBalance.toNat + liqFee.toNat) eDf).trans
            ((bck C V).1.trans (congrArg UInt64.toNat keep.2.2.2.2.1))⟩,
      by rwa [eL slotIdx hi, congrArg Leg.active ctxD.rl, active],
      StackStep.room_after (need := 456) (k := 448) ((room.of_sp_eq hspD).mono (by omega))
        ⟨Nat.le_of_eq hSpEq.symm, hSpEq ▸ Nat.sub_le _ _⟩⟩
    intro sPost ds tail ds37
    have clean {i : Fin 7} (hz : (b.acct i).data.size = 165) (no : i.val ∉ ds) :
        AccMemUnchanged sPost sFee (b.slotPtr i.val) 253 := fun _ hx =>
      mem_clean (ds1 := []) (tail.weaken fun _ => Or.inl ∘ Or.inl) (Nat.lt_of_lt_of_le i.isLt b.hLen)
        (b.hNonDup i (hnd i)) nofun (Or.inl no) (hz ▸ (by decide : 253 ≤ 88 + 165)) hx
    obtain ⟨source, srcFound, srcOwner, srcSize, srcMint, srcWallet, srcState, srcDelegate,
      funded, debit, srcMagic⟩ := accounting.srcCommit
    obtain ⟨dest, dstFound, dstOwner, dstSize, _, _, _, _, _, _, dstMagic⟩ := accounting.dstCommit
    obtain ⟨source', srcFound', srcOwner', srcData⟩ := token_commit_transport b (hnd 5)
      inputs.srcWrite srcFound srcSize (clean inputs.srcSize (fun h => (by omega : ¬ (5 < 3 ∨ 5 = 7)) (ds37 5 h)))
    obtain ⟨dest', dstFound', dstOwner', dstData⟩ := token_commit_transport b (hnd 3)
      inputs.dstWrite dstFound dstSize (clean inputs.dstSize (fun h => (by omega : ¬ (3 < 3 ∨ 3 = 7)) (ds37 3 h)))
    refine ⟨fun j hj mem => ?_, fun vA hvA _ init delegate => ?_⟩
    · rcases (by simpa using mem : j = 5 ∨ j = 3) with rfl | rfl
      · exact dirtyOK_token165 (token_slot_present inputs.srcSize) srcFound' inputs.srcSize
          ((congrArg ByteArray.size srcData).trans srcSize) (srcOwner'.trans srcOwner)
          ((congrArg (byteArrayReadU32 · 0) srcData).trans srcMagic)
      · exact dirtyOK_token165 (token_slot_present inputs.dstSize) dstFound' inputs.dstSize
          ((congrArg ByteArray.size dstData).trans dstSize) (dstOwner'.trans dstOwner)
          ((congrArg (byteArrayReadU32 · 0) dstData).trans dstMagic)
    · have same := scope.tracked b
      have k5 : b.key 5 = w.vaultKey := by
        obtain ⟨dA, _, hdA, _, hVk, -⟩ := id hInv
        obtain rfl : dA = accounts.oD := Option.some.inj (hdA.symm.trans (same ▸ accounts.hD))
        exact hVltOff.symm.trans ((congrArg Dex.vaultPda ((dmp_dex_mem (serializeTxWithCpi_mem c metas signers ix
          w.progId hCpi) (b.dataPtr 0)).trans accounts.rdD.symm)).trans hVk)
      have vEq : b.acct 5 = vA := (congrArg c.acctOrEmpty k5).trans (acctOrEmpty_eq_of_lookup hvA)
      obtain ⟨tokenKeep, mintKeep, walletKeep, delegateKeep, amountKeep⟩ := token_eq_of_data_eq srcOwner' srcData
      refine ⟨source', k5 ▸ srcFound', tokenKeep.mpr
        ((isCollateralTokenFor_2022_iff source).mpr ⟨srcOwner.trans inputs.srcOwner, srcSize, Or.inl srcState⟩),
        mintKeep.trans (srcMint.trans (inputs.srcMint.symm.trans (congrArg ChainAcct.splMint vEq))),
        walletKeep.trans (srcWallet.trans (congrArg ChainAcct.splOwner vEq)),
        delegateKeep.trans (srcDelegate ((congrArg ChainAcct.splDelegateOpt vEq).trans delegate)), ?_⟩
      simp only [same, ↓reduceIte]
      rw [amountKeep, debit, u64_sub_toNat_noWrap funded]
      exact (Nat.sub_add_cancel funded).trans (congrArg (fun a : ChainAcct => a.splAmount.toNat) vEq)

/-- The established fee frame agrees with serialization at and above the token-program slot. -/
theorem FeeStage.agree6 {w : TypedWorld} {b : TxSlotBundle c metas signers ix w.progId 7}
    {hCpi : VerifyCpiHandler} {sFee : SvmState} {slotIdx : UInt64} {dsS : List Nat} {fee : Nat}
    (FS : FeeStage w b hCpi sFee slotIdx dsS fee) (hnd : ∀ i, b.nonDup i = true)
    (x : Ptr) (hx : (b.slotPtr 6).toNat ≤ x.toNat) : sFee.mem x = (b.sPreCpi hCpi).mem x := by
  have above := Nat.le_trans (b.slot_info (hnd 6)).1 hx
  have below {ds' : List Nat} (earlier : ∀ j ∈ ds', j < 6) (hit : b.inDirtySlots ds' x) :
      x.toNat < (b.slotPtr 6).toNat := by
    obtain ⟨j, mem, ndj, _, stop⟩ := hit
    have mono := slotPtr_mono b (Nat.le_of_lt (earlier j mem)) (Nat.le_trans (by decide : 6 ≤ 7) b.hLen)
    have sep := TxCommitFrame.slotDisjoint (Fin.ne_of_lt (earlier j mem)) ndj (hnd 6)
    change _ ≤ (b.slotPtr 6).toNat ∨ (b.slotPtr 6).toNat + _ + _ + _ ≤ _ at sep
    omega
  exact FS.foot x (not_or.mpr ⟨Nat.not_lt_of_ge (Nat.le_trans (by decide : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat)
    above), not_or.mpr ⟨fun hit => Nat.not_lt_of_ge hx (hit.elim
      (fun ⟨j, _, mj, _, hit⟩ => below (fun _ hj => Nat.lt_trans (lt3 hj) (by decide))
        (b.inDirtyDataSlots_sub_inDirtySlots ⟨⟨j, Nat.lt_trans (lt3 mj) (by decide)⟩, mj, hnd _, hit⟩))
      (below fun j hj => (FS.hdsS j hj).elim (fun h => h ▸ by decide) (fun h => h ▸ by decide))),
      Nat.not_lt_of_ge above⟩⟩)

end LiquidationFee
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022LiqFee."
end Percolator.Verify.AbstractToken2022LiqFee
