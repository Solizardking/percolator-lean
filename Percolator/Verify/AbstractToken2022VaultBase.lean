/-
  Percolator.Verify.AbstractToken2022VaultBase — Shared Token-2022 input/commit helpers and
  vault-handler prefix/freshness peeling lemmas for `AbstractToken2022VaultOps` and
  `AbstractToken2022LiqFee`.
-/
import Percolator.Verify.AbstractToken2022VaultCpi
import Percolator.Verify.TypedVaultWire
import Percolator.Verify.AbstractLiqMode1Base
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractToken2022VaultBase
open LeanSVM LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs
open LeanSVM.Verify.SplTransferAuto LeanSVM.Verify.AgaveAuto TypedArrayAuto WireAuto.CpiBufAuto
open Percolator.Core.Kernels hiding getClockSlot
open Percolator.Verify.AbstractToken2022VaultCpi Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqMeta
open Percolator.Verify.AbstractVaultSpecs (kernel_checkToken_iff)

variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
  {ix : ByteArray} {pid : Pubkey} {hCpi : VerifyCpiHandler}

/-- Static token layout and access checks. No balance change is assumed. -/
structure TokenInputs (b : Slots c metas signers ix pid) (src dst mint : Fin 7) : Prop where
  program : b.key 6 = splToken2022ProgId
  srcSize : (b.acct src).data.size = 165
  dstSize : (b.acct dst).data.size = 165
  srcOwner : (b.acct src).owner = splToken2022ProgId
  dstOwner : (b.acct dst).owner = splToken2022ProgId
  srcMint : (b.acct src).splMint = b.key mint
  dstMint : (b.acct dst).splMint = b.key mint
  srcWrite : metaIsWritable metas (b.key src) = true
  dstWrite : metaIsWritable metas (b.key dst) = true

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
      ((txAccSpecs c metas signers)[i.val]'(txAccSpecs_length .. ▸ Nat.lt_of_lt_of_le i.isLt count)).isDup = false := by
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

theorem checkedStateSlot {b : Slots c metas signers ix pid} {i : Fin 7}
    {sz : UInt64} {magic : UInt32} {err : UInt64} {s : SvmState} {tail : Unit → SolanaM Unit}
    (nd : b.nonDup i = true) (writable : metaIsWritable metas (b.key i) = true) (hsz : 4 ≤ sz.toNat)
    (run : (checkOwnedMagic (b.slotPtr i.val) b.progIdPtr sz magic err >>= tail) (b.sPreCpi hCpi) = .ok () s) :
    StateSlot b i sz ∧ tail () (b.sPreCpi hCpi) = .ok () s := by
  obtain ⟨⟨owner, len, magic⟩, next⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok run
  obtain ⟨a, ha, _, hs, _, hv⟩ := b.unpack_owned_magic_slot_of_agree (s := b.sPreCpi hCpi) nd hsz (fun _ _ => rfl)
    (owner.trans ((b.sPreCpi_readPubkey hCpi _).trans b.lift_progId)) len magic
  obtain rfl := (AgaveAuto.acctOrEmpty_eq_of_lookup ha).symm
  exact ⟨⟨ha, Nat.le_of_eq hs.symm, hv, writable⟩, next⟩

theorem checkedTransfer {b : Slots c metas signers ix pid}
    (sl : TransferSlots) {left right err : Ptr} {tail : SolanaM Unit} {t : SvmState}
    (run : (do
      checkDexVaultAndMint (b.dataPtr 0) (b.slotPtr sl.mint.val) (b.slotPtr sl.vault.val) (b.slotPtr 6)
      requireKeyNe left right err
      tail) (b.sPreCpi hCpi) = .ok () t) : tail (b.sPreCpi hCpi) = .ok () t := by
  obtain ⟨⟨⟩, _, checked, next⟩ := (bind_ok_iff ..).mp run
  unfold checkDexVaultAndMint at checked
  iterate 3 svm_peel checked
  obtain ⟨⟨⟩, _, tok, tailK⟩ := (bind_ok_iff ..).mp checked
  obtain ⟨_, rfl⟩ := (kernel_checkToken_iff ..).mp tok
  obtain ⟨_, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨_, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨_, tailK⟩ := PeelFrameAuto.bind_requireKeyEq_ok tailK
  obtain ⟨_, rfl⟩ := (requireKeyEq_ok_iff ..).mp tailK
  exact (PeelFrameAuto.bind_requireKeyNe_ok next).2

theorem fieldStep {b : Slots c metas signers ix pid} {i : Fin 7} {sz off : UInt64}
    (nd : b.nonDup i = true) (slot : StateSlot b i sz) {s post : SvmState}
    {act : SolanaM UInt64} {tail : UInt64 → SolanaM Unit} {read : SvmState → Prop}
    {word exactNat : UInt64 → Prop} {bound : Prop} (run : (act >>= tail) s = .ok () post)
    (spec : ∀ v t, act s = .ok v t → read t ∧ word v ∧ exactNat v ∧ bound ∧
      StructMemWrites (b.dataPtr i.val) [⟨off, 8⟩] s t) (fit : off.toNat + 8 ≤ sz.toNat := by decide) :
    ∃ v t, MemStackOr s t (TxCommitFrame.dirtyData b [i]) ∧ act s = .ok v t ∧ tail v t = .ok () post := by
  obtain ⟨v, t, write, next⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, _, _, _, raw⟩ := spec v t write
  exact ⟨v, t, b.dirty_of_fieldWrite nd (by simp) slot.span slot.fits fit raw, write, next⟩

theorem checkedAuthority {field signer : Ptr} {tail : SolanaM Unit} {s t : SvmState}
    (run : (do
      SolanaM.require (!(← pubkeyIsZero field)) PErr.unauthorized
      requireKeyEq signer field PErr.unauthorized
      tail) s = .ok () t) : tail s = .ok () t :=
  (PeelFrameAuto.bind_requireKeyEq_ok (SvmPeel.bind_require_ok (PeelFrameAuto.bind_pubkeyIsZero_ok run)).2).2

theorem checkedAmount (b : Slots c metas signers ix pid) (len : 9 ≤ UInt64.ofNat ix.size)
    {tail : UInt64 → SolanaM Unit} {t : SvmState}
    (run : (do
      let amount ← loadU64 (afterAccsPtr ACC_MEM_LO b.specs + 8) 1
      SolanaM.require (amount > 0) PErr.invalidParams
      tail amount) (b.sPreCpi hCpi) = .ok () t) : tail (byteArrayReadU64 ix 1) (b.sPreCpi hCpi) = .ok () t := by
  svm_peel_body run
  rw [amount_read b len] at run
  exact run

theorem withdraw_fresh (b : Slots c metas signers ix pid) {tail : SolanaM Unit} {start count : Ptr} {post : SvmState}
    (h : (do
      let curSlot ← Percolator.Core.Kernels.getClockSlot
      let freshCtx ← stackAlloc FreshCtx.size
      FreshCtx.set_progId freshCtx b.progIdPtr
      FreshCtx.set_mktArr freshCtx 0
      FreshCtx.set_nArr freshCtx 0
      FreshCtx.set_trailStart freshCtx start
      FreshCtx.set_trailCnt freshCtx count
      checkAllLegsFreshLoop (b.dataPtr 1) freshCtx curSlot 0 true
      tail) (b.sPreCpi hCpi) = .ok () post) :
    ∃ fresh, MemStackOr b.sPre fresh (TxCommitFrame.dirtyData b []) ∧
      449 ≤ fresh.stackSp.toNat ∧ fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      fresh.cpiHandler = hCpi ∧ fresh.callerProgramId = pubkeyToBytes pid ∧
      fresh.callerSlotPrivileges = b.sPre.callerSlotPrivileges ∧ tail fresh = .ok () post := by
  have room0 := TypedCommitAndSplBridge.serializeTxWithCpi_stackRoom c metas signers ix pid hCpi (k := 2048) (by omega)
  obtain ⟨cur, clk, hClk, run⟩ := (bind_ok_iff ..).mp h
  obtain ⟨hmClk, hsClk, _⟩ := getClockSlot_stk (room0.mono (by decide)) hClk
  have mpClk := MPq.of_pres mp_clock pp_clock hClk
  have hClkRm : StackRoom clk 2008 := hsClk.room_after (room0.mono (by omega))
  obtain ⟨fc, sA, hAlloc, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨hfc, rfl⟩ := (stackAlloc_ok_iff ..).mp hAlloc
  iterate 5 svm_peel run
  obtain ⟨_, fresh, hFresh, next⟩ := (bind_ok_iff ..).mp run
  have hfcN : fc.toNat = clk.stackSp.toNat - 40 := by
    rw [hfc, MathAuto.toNat_sub_eq (Nat.le_trans (by decide) hClkRm.1)]
    rfl
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hmWr {st : SvmState} (o v : Ptr) (ho : o.toNat + 8 ≤ 40) :
      MemStackOr st (st.writeU64 (fc + o) v) (fun _ => False) := by
    have hSub : (fc + o).toNat + 8 ≤ STACK_MEM_HI.toNat := by
      have hAdd := u64_add_toNat_noWrap (a := fc) (b := o) (by have := hClkRm.2
                                                               omega)
      have := hClkRm.1
      have := hClkRm.2
      omega
    exact fun x hx => stackOnly_preserves_accMem (stackOnly_writeU64 v hSub) (Nat.le_of_not_lt fun h => hx (Or.inl h))
  have hmCtx : MemStackOr clk _ (fun _ => False) :=
    ((((hmWr (st := { clk with stackSp := fc }) FreshCtx.progIdOff b.progIdPtr (by decide)).trans_same
      (hmWr FreshCtx.mktArrOff 0 (by decide))).trans_same (hmWr FreshCtx.nArrOff 0 (by decide))).trans_same
      (hmWr FreshCtx.trailStartOff start (by decide))).trans_same (hmWr FreshCtx.trailCntOff count (by decide))
  obtain ⟨hmFr, hsFr⟩ := checkAllLegsFreshLoop_stack _ _ _ 0 true
    ⟨by change 320 ≤ fc.toNat
        have := hClkRm.1
        omega,
     by change fc.toNat ≤ STACK_MEM_HI.toNat
        have := hClkRm.2
        omega⟩ hFresh
  have mpFr := MPq.of_pres (mp_cafl _ _ _ true _ 0 rfl) (pp_cafl _ _ _ true _ 0 rfl) hFresh
  have hAll : MemStackOr (b.sPreCpi hCpi) fresh (TxCommitFrame.dirtyData b []) :=
    (hmClk.trans_same (hmCtx.trans_same hmFr)).weaken (fun _ h => False.elim h)
  have hCaller0 : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have hSpLo : 449 ≤ fresh.stackSp.toNat := by
    have h1 := hsFr.1
    change fc.toNat - 320 ≤ fresh.stackSp.toNat at h1
    have := hClkRm.1
    omega
  have hSpHi : fresh.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    have h2 := hsFr.2
    change fresh.stackSp.toNat ≤ fc.toNat at h2
    have := hClkRm.2
    omega
  exact ⟨fresh, fun x hx => (hAll x hx).trans (congrFun (b.sPreCpi_mem hCpi) x), hSpLo, hSpHi,
    mpFr.cpi.trans mpClk.cpi, mpFr.caller.trans (mpClk.caller.trans hCaller0),
    mpFr.priv.trans mpClk.priv, next⟩

/-- Committed 165-byte token slot readback preserved across clean tail memory writes. -/
theorem committed_tail (b : Slots c metas signers ix pid) {i : Fin 7}
    (nd : b.nonDup i = true) (wr : metaIsWritable metas (b.key i) = true)
    {s t : SvmState} {a : ChainAcct}
    (old : (commitTx c metas signers s).accts (b.key i) = some a) (size : a.data.size = 165)
    (same : AccMemUnchanged t s (b.slotPtr i.val) 253) :
    (commitTx c metas signers t).accts (b.key i) = some a := by
  have hs := commitTx_writable_at_slot c metas signers s wr (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd)
  have ht := commitTx_writable_at_slot c metas signers t wr (Nat.lt_of_lt_of_le i.isLt b.hLen) rfl (b.hNonDup i nd)
  have eq := Option.some.inj (old.symm.trans hs)
  have len : (s.readU64 (b.slotPtr i.val + ABI.accDataLenOffset)).toNat = 165 :=
    (readChainAcctFromSlot_size ..).symm.trans (eq ▸ size)
  have valid := FrameAuto.slot_spanValid (slotPrefix (b := b) (i := i) (w := 253)) nd
  have bound : (b.slotPtr i.val).toNat + 253 < 2 ^ 64 := valid.2
  have data : readByteArray t (b.dataPtr i.val) 165 = readByteArray s (b.dataPtr i.val) 165 := by
    apply byteArray_ext_of_read_eq (by simp only [readByteArray_size])
    intro k hk
    rw [readByteArray_size] at hk
    rw [byteArrayRead_readByteArray t _ _ k hk, byteArrayRead_readByteArray s _ _ k hk]
    have dp : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 :=
      dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
    have ptr := u64_add_ofNat_toNat_noWrap (a := b.dataPtr i.val) (k := k) (by omega)
    exact same _ ⟨by omega, by change _ < _ + (253 : UInt64).toNat
                               change _ < _ + 253
                               omega⟩
  rw [ht, eq]
  congr 1
  change readChainAcctFromSlot t (b.key i) (b.slotPtr i.val) (b.acct i).executable =
    readChainAcctFromSlot s (b.key i) (b.slotPtr i.val) (b.acct i).executable
  simp only [readChainAcctFromSlot, AccountView.ownerPtr, same.readU64 (off := ABI.accDataLenOffset) valid (by decide),
    len, same.readPubkey (off := ABI.accOwnerOffset) valid (by decide),
    same.readU64 (off := ABI.accLamportsOffset) valid (by decide),
    show AccountView.dataPtr (b.slotPtr i.val) = b.dataPtr i.val from rfl, data]

theorem exact_tail {b : Slots c metas signers ix pid} (nd : ∀ i, b.nonDup i = true)
    {src dst mint : Fin 7} {amount : UInt64} {s post : SvmState} (inputs : TokenInputs b src dst mint)
    (exactS : CollateralPostGen splToken2022ProgId b src dst mint amount s)
    (tail : MemStackOr s post (TxCommitFrame.dirtyData b [0, 1]))
    (srcClean : src ∉ ([0, 1] : List (Fin 7))) (dstClean : dst ∉ ([0, 1] : List (Fin 7))) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post := by
  have clean (i : Fin 7) (hi : i ∉ ([0, 1] : List (Fin 7))) : AccMemUnchanged post s (b.slotPtr i.val) 253 :=
    fun x hx => (cleanSlot_unchanged tail (slotPrefix (w := 253)) (nd i) hi x hx).symm
  obtain ⟨a, ha, oa, za, restA⟩ := exactS.srcCommit
  obtain ⟨d, hd, od, zd, restD⟩ := exactS.dstCommit
  exact { exactS with
    frame := fun x hx outside => (tail x (not_or.mpr ⟨Nat.not_lt.mpr (Nat.le_trans (by decide) hx),
      fun h => outside (.inl h)⟩)).trans (exactS.frame x hx outside)
    srcCommit := ⟨a, committed_tail b (nd src) inputs.srcWrite ha za (clean src srcClean), oa, za, restA⟩
    dstCommit := ⟨d, committed_tail b (nd dst) inputs.dstWrite hd zd (clean dst dstClean), od, zd, restD⟩ }

theorem unsigned_exact (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) (inputs : TokenInputs b 3 5 4)
    {amount : UInt64} {dec : UInt8} {s : SvmState}
    (run : CPI.tokenTransferChecked (b.slotPtr 6) (b.slotPtr 3) (b.slotPtr 4)
      (b.slotPtr 5) (b.slotPtr 2) amount dec (b.sPreCpi hCpi) = .ok () s) :
    CollateralPostGen splToken2022ProgId b 3 5 4 amount s := by
  have pre : MemStackOr b.sPre (b.sPreCpi hCpi) (TxCommitFrame.dirtyData b [0, 1]) := fun _ _ => rfl
  have hand : (b.sPreCpi hCpi).cpiHandler = hCpi := rfl
  have caller : (b.sPreCpi hCpi).callerProgramId = pubkeyToBytes pid :=
    (serializeTx_resets_runtime c metas signers ix pid).2.2.2.2
  have lo : 376 ≤ (b.sPreCpi hCpi).stackSp.toNat := by
    change 376 ≤ STACK_MEM_HI.toNat
    decide
  have hi : (b.sPreCpi hCpi).stackSp.toNat ≤ STACK_MEM_HI.toNat := Nat.le_refl _
  exact tokenTransferChecked_token2022_commit hp b nd (src := 3) (dst := 5) (mint := 4) (auth := 2)
    (by decide) (by decide) inputs.program ne inputs.srcSize inputs.dstSize inputs.srcOwner inputs.dstOwner
    inputs.srcMint inputs.dstMint inputs.srcWrite inputs.dstWrite pre hand caller lo hi run

theorem signed_exact (hp : CpiPolicyAgaveToken2022 pid hCpi) (ne : pid ≠ splToken2022ProgId)
    (b : Slots c metas signers ix pid) (nd : ∀ i, b.nonDup i = true) {src dst mint : Fin 7}
    (inputs : TokenInputs b src dst mint) (srcN : src.val ∉ [0, 1]) (dstN : dst.val ∉ [0, 1])
    {s post : SvmState} {amount : UInt64} {dec bump : UInt8}
    (signer : VaultSigner hCpi pid b.sPre.callerSlotPrivileges s)
    (pre : MemStackOr b.sPre s (TxCommitFrame.dirtyData b [0, 1]))
    (run : CPI.tokenTransferCheckedSigned (b.slotPtr 6) (b.slotPtr src.val) (b.slotPtr mint.val)
      (b.slotPtr dst.val) (b.slotPtr src.val) amount dec TAG_DEX_VAULT
      (AccountView.keyPtr (b.slotPtr 0)) bump s = .ok () post) :
    CollateralPostGen splToken2022ProgId b src dst mint amount post :=
  tokenTransferCheckedSigned_token2022_commit hp b nd srcN dstN inputs.program ne inputs.srcSize inputs.dstSize
    inputs.srcOwner inputs.dstOwner inputs.srcMint inputs.dstMint inputs.srcWrite inputs.dstWrite pre
    signer.2.1 signer.2.2.1 signer.2.2.2.2.1 signer.2.2.2.2.2 run

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractToken2022VaultBase."
end Percolator.Verify.AbstractToken2022VaultBase
