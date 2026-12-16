import Percolator.Verify.AbstractCpiWitnessKit
import Percolator.Verify.AbstractAuthenticModuleDepositStage
import Percolator.Verify.AbstractAuthenticCoreReplayPrims
import LeanSVM.Verify.Hygiene
/-! # Parametric Linked-CPI Transaction (`AbstractLinkedCpiTx`, Issue #171)

One record, `LinkedCpiTx`, for a caller program that reaches a single linked `sysInvokeSignedC` and keeps the
syscall's memory to its end.  From it follow, once and for every caller, callee and fixture:

* `LinkedCpiTx.run`: the caller succeeds and its final memory is exactly `cpiPostMem`,
* `LinkedCpiTx.commit`: `commitTx` equals a closed target chain (`commitCheck`),
* `LinkedCpiTx.commit_frame`: `commitTx` non-interference on every key that is not a writable meta,
* `LinkedCpiTx.commit_readU64`: a post-memory word read back from the committed account.

The second half instantiates the caller side for `InsuranceModule` Op 1 (`handleDepositK`, PDA-free 7-account
Core `DepositInsurance` / `DepositBuffer` CPI): the prefix `depositPre` up to the syscall and
`deposit_linkedCpiTx`, which is all a concrete deposit witness has to supply besides its kernel checks. -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractLinkedCpiTx
open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.AgaveAuto AccountView
open Percolator Percolator.InsuranceModule Percolator.Verify.AbstractCpiWitnessKit
open Percolator.Verify.AbstractAuthenticModuleDepositStage Percolator.Verify.AbstractAuthenticCoreReplayPrims

/-- A caller run `prog s0` that reaches one linked CPI from `sPre` into `calleeProg` (finishing in `u`) and
    hands the syscall's memory through to its own end. -/
structure LinkedCpiTx (calleeId : Pubkey) (calleeProg : SvmProgram) (fallback : VerifyCpiHandler)
    (prog : SolanaM Unit) (s0 sPre u : SvmState) (ix infos n sds nsd : UInt64) (specs : List SerializedAccSpec)
    (dpairs : List (List BufPiece × Nat × SerializedAccSpec)) (ixData : ByteArray) : Prop where
  step : CpiStepBundle calleeId calleeProg fallback sPre u ix infos n sds nsd specs dpairs ixData
  tail : ∀ sCpi, sysInvokeSignedC ix infos n sds nsd sPre = .ok 0 sCpi → ∃ s2, prog s0 = .ok () s2 ∧ s2.mem = sCpi.mem

section
variable {calleeId : Pubkey} {calleeProg : SvmProgram} {fallback : VerifyCpiHandler} {prog : SolanaM Unit}
  {s0 sPre u : SvmState} {ix infos n sds nsd : UInt64} {specs : List SerializedAccSpec}
  {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ixData : ByteArray}

/-- **Exact run**: the caller succeeds and ends on the linked CPI's exact post-memory. -/
theorem LinkedCpiTx.run (x : LinkedCpiTx calleeId calleeProg fallback prog s0 sPre u ix infos n sds nsd specs dpairs
    ixData) : ∃ s2, prog s0 = .ok () s2 ∧ s2.mem = cpiPostMem sPre u (cpiInv sPre ix infos n sds nsd) specs := by
  obtain ⟨sCpi, hSys, hMem, -⟩ := x.step.invoke
  obtain ⟨s2, hRun, hEq⟩ := x.tail sCpi hSys
  exact ⟨s2, hRun, hEq.trans hMem⟩

/-- **Exact commit**: with a `commitCheck` on the post-memory, the committed chain is the closed `target`. -/
theorem LinkedCpiTx.commit (x : LinkedCpiTx calleeId calleeProg fallback prog s0 sPre u ix infos n sds nsd specs
    dpairs ixData) {c target : Chain} {metas : List TxAccMeta} {sg dirty : List Pubkey}
    (hChk : commitCheck c metas sg (cpiPostMem sPre u (cpiInv sPre ix infos n sds nsd) specs) target dirty = true)
    (hClean : ∀ k, metaIsWritable metas k = false → c.accts k = target.accts k)
    (hSl : c.slot = target.slot := by rfl)
    (hEst : c.epochStartTimestamp = target.epochStartTimestamp := by rfl) (hEp : c.epoch = target.epoch := by rfl)
    (hLse : c.leaderScheduleEpoch = target.leaderScheduleEpoch := by rfl)
    (hUt : c.unixTimestamp = target.unixTimestamp := by rfl) (hRent : c.rent = target.rent := by rfl) :
    ∃ s2, prog s0 = .ok () s2 ∧ commitTx c metas sg s2 = target :=
  linked_cpi_commit x.step x.tail hChk hClean hSl hEst hEp hLse hUt hRent

/-- **Commit non-interference**: whatever the linked callee did, an account that is not a writable meta of the
    outer transaction is committed unchanged. -/
theorem LinkedCpiTx.commit_frame (x : LinkedCpiTx calleeId calleeProg fallback prog s0 sPre u ix infos n sds nsd
    specs dpairs ixData) (c : Chain) (metas : List TxAccMeta) (sg : List Pubkey) :
    ∃ s2, prog s0 = .ok () s2 ∧ ∀ k, metaIsWritable metas k = false → (commitTx c metas sg s2).accts k = c.accts k := by
  obtain ⟨s2, hRun, -⟩ := x.run
  exact ⟨s2, hRun, fun k hk => commitTx_readOnly_eq c metas sg s2 hk⟩
end

/-- A word of a state whose memory is `mem`. -/
theorem readU64_of_mem {s : SvmState} {mem : Ptr → UInt8} (h : s.mem = mem) (p : Ptr) :
    s.readU64 p = memReadU64 mem p := by
  rw [← memReadU64_eq_readU64, h]

/-- **Commit readback**: the word at `off` of the non-duplicate writable slot `j`, read from the post-state,
    is the word at `off` of the account `commitTx` stores under that slot's key. -/
theorem commit_readU64 {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {specs : List SerializedAccSpec}
    (hSp : txAccSpecs c metas sg = specs) (post : SvmState) (j : Nat) (k : Pubkey) (len off : Nat) (val : UInt64)
    (hLen : post.readU64 (accPtr ACC_MEM_LO specs j + ABI.accDataLenOffset) = UInt64.ofNat len)
    (hVal : post.readU64 (dataPtr (accPtr ACC_MEM_LO specs j) + UInt64.ofNat off) = val)
    (hj : j < metas.length) (hw : metaIsWritable metas k = true) (hkj : (metas[j]'hj).key = k)
    (hLenN : (UInt64.ofNat len).toNat = len) (hOff : off + 8 ≤ len)
    (hNW : (dataPtr (accPtr ACC_MEM_LO specs j)).toNat + off + 8 ≤ 2 ^ 64)
    (hNd : (specs[j]'(hSp ▸ (txAccSpecs_length c metas sg).symm ▸ hj)).isDup = false) :
    ∃ acct, (commitTx c metas sg post).accts k = some acct ∧ byteArrayReadU64 acct.data off = val := by
  subst hSp
  refine ⟨_, commitTx_writable_at_slot c metas sg post hw hj hkj hNd, ?_⟩
  unfold readChainAcctFromSlot
  change byteArrayReadU64 (readByteArray post (dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j))
    (post.readU64 (accPtr ACC_MEM_LO (txAccSpecs c metas sg) j + ABI.accDataLenOffset)).toNat) off = val
  rw [hLen, hLenN, byteArrayReadU64_readByteArray post _ len off hOff hNW, hVal]

/-! ### `InsuranceModule` Op 1 as a linked-CPI caller -/

/-- `cpiDepositInsurance` up to its `sysInvokeSignedC`: the 560-byte scratch buffer and the infos pointer. -/
def depositCpiSetup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64)
    (op : UInt8 := IxOp.depositInsurance) : SolanaM (Ptr × Ptr) := do
  let dex ← loadU64 accs7Ptr 0
  let mkt ← loadU64 accs7Ptr 8
  let owner ← loadU64 accs7Ptr 16
  let srcTok ← loadU64 accs7Ptr 24
  let mint ← loadU64 accs7Ptr 32
  let vaultPda ← loadU64 accs7Ptr 40
  let tokProg ← loadU64 accs7Ptr 48
  let buf ← stackAlloc 560
  storeU8 (buf + 544) 0 op
  storeU64 (buf + 544) 1 amount
  writeMetasList (buf + 40) [(dex, 1, 0), (mkt, 1, 0), (owner, 0, 1), (srcTok, 1, 0),
    (mint, 0, 0), (vaultPda, 1, 0), (tokProg, 0, 0)]
  writeInfosList (buf + 152) [dex, mkt, owner, srcTok, mint, vaultPda, tokProg]
  CPI.writeInstruction buf (AccountView.keyPtr percProg) (buf + 40) 7 (buf + 544) 9
  pure (buf, buf + 152)

theorem cpiDepositInsurance_eq_setup (percProg : AccountView) (accs7Ptr : Ptr) (amount : UInt64) (op : UInt8) :
    cpiDepositInsurance percProg accs7Ptr amount op =
      (depositCpiSetup percProg accs7Ptr amount op >>= fun bi =>
        sysInvokeSignedC bi.1 bi.2 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc) := by
  simp only [cpiDepositInsurance, depositCpiSetup, writeMetasList, writeInfosList, u64_add_assoc,
    UInt64.reduceAdd, bind_assoc, pure_bind]

/-- `handleDepositK kind` up to the linked syscall: `(buf, infos, amount, minted, newTotal, nav)`. -/
def depositPre (kind : UInt8) : SolanaM (Ptr × Ptr × UInt64 × UInt64 × UInt64 × UInt64) := do
  let r ← depPreInit kind ACC_MEM_LO
  depInitReceipt r.1.receipt r.1.pool r.1.owner
  let accs7 ← depWrites r.1 r.2.2.1 r.2.2.2.1
  let (buf, infos) ← depositCpiSetup r.1.core accs7 r.2.1 (poolDepositOp kind)
  pure (buf, infos, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)

theorem handleDepositK_eq_pre (kind : UInt8) : handleDepositK kind ACC_MEM_LO = (depositPre kind >>= fun x =>
    sysInvokeSignedC x.1 x.2.1 7 0 0 >>= fun rc => SolanaM.require (rc == 0) rc >>= fun _ =>
      log64 EVT_INS_DEPOSIT x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) := by
  rw [handleDepositK_eq_stages]
  simp only [depositPre, cpiDepositInsurance_eq_setup, bind_assoc, pure_bind]

/-- Op byte `1` on a parsed input whose first account carries pool kind `kind` dispatches to
    `handleDepositK kind`. -/
theorem dispatch_eq_depositK {kind : UInt8} {s : SvmState} {n : UInt64} {acc0 : AccountView}
    {ix : LeanSVM.ByteSlice} {progId : Ptr}
    (hP : Input.parseIxOnly ACC_MEM_LO s = .ok (n, acc0, ix, progId) s)
    (hL1 : ix.len ≥ 1) (hOp1 : s.readU8 (ix.ptr + 0) = 1) (hGe1 : n ≥ 1)
    (hSz0 : s.readU64 (acc0 + ABI.accDataLenOffset) > InsPoolOff.poolKind)
    (hK0 : s.readU8 (dataPtr acc0 + InsPoolOff.poolKind) = kind) :
    InsuranceModule.dispatch ACC_MEM_LO s = handleDepositK kind ACC_MEM_LO s := by
  unfold InsuranceModule.dispatch handleDeposit peekPoolKind
  have hNe0 : ((1 : UInt8) == 0) = false := rfl
  have hEq1 : ((1 : UInt8) == 1) = true := rfl
  simp only [Bind.bind, SolanaM.bind, hP, SolanaM.require, decide_eq_true hL1, ↓reduceIte,
    SolanaM.pure, loadU8, rawLoadU8, hOp1, hNe0, hEq1, Bool.false_eq_true, AccountView.dataLen,
    rawLoadU64, decide_eq_true hGe1, decide_eq_true hSz0, Bool.and_self, hK0]

/-- `dispatch_eq_depositK` on a linked Core transaction, from `AgaveTxBounds` and three entry-state reads. -/
theorem linked_dispatch_eq_depositK {kind : UInt8} {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ixd : ByteArray} {hCpi : VerifyCpiHandler} {specs : List SerializedAccSpec}
    (bounds : AgaveTxBounds c metas sg ixd) (hSp : txAccSpecs c metas sg = specs)
    (hIx : UInt64.ofNat ixd.size ≥ 1) (hN : UInt64.ofNat specs.length ≥ 1)
    (hRd : (serializeLinkedCoreTx coreId c metas sg ixd modId hCpi).readU8
        (afterAccsPtr ACC_MEM_LO specs + 8 + 0) = 1 ∧
      (serializeLinkedCoreTx coreId c metas sg ixd modId hCpi).readU64
        (accPtr ACC_MEM_LO specs 0 + ABI.accDataLenOffset) > InsPoolOff.poolKind ∧
      (serializeLinkedCoreTx coreId c metas sg ixd modId hCpi).readU8
        (dataPtr (accPtr ACC_MEM_LO specs 0) + InsPoolOff.poolKind) = kind) :
    InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx coreId c metas sg ixd modId hCpi) =
      handleDepositK kind ACC_MEM_LO (serializeLinkedCoreTx coreId c metas sg ixd modId hCpi) := by
  subst hSp
  exact dispatch_eq_depositK (serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ixd modId hCpi
    bounds).parseIxOnly_valid hIx hRd.1 hN hRd.2.1 hRd.2.2

/-- **Op 1 is a `LinkedCpiTx`**: a deposit dispatch whose prefix reaches the syscall at `sPre`, plus the
    step bundle of its 7-account Core CPI. -/
theorem deposit_linkedCpiTx {calleeId : Pubkey} {calleeProg : SvmProgram} {fallback : VerifyCpiHandler}
    {kind : UInt8} {s0 sPre u : SvmState} {buf infos amount minted newTot nav : UInt64}
    {specs : List SerializedAccSpec} {dpairs : List (List BufPiece × Nat × SerializedAccSpec)} {ixData : ByteArray}
    (hOp : InsuranceModule.dispatch ACC_MEM_LO s0 = handleDepositK kind ACC_MEM_LO s0)
    (hPre : depositPre kind s0 = .ok (buf, infos, amount, minted, newTot, nav) sPre)
    (b : CpiStepBundle calleeId calleeProg fallback sPre u buf infos 7 0 0 specs dpairs ixData) :
    LinkedCpiTx calleeId calleeProg fallback (InsuranceModule.dispatch ACC_MEM_LO) s0 sPre u buf infos 7 0 0
      specs dpairs ixData where
  step := b
  tail := fun sCpi hSys => by
    rw [hOp, handleDepositK_eq_pre]
    simp only [Bind.bind, SolanaM.bind, hPre, hSys, SolanaM.require, beq_self_eq_true, ↓reduceIte,
      SolanaM.pure, log64, sysLog64]
    exact ⟨_, rfl, rfl⟩

end Percolator.Verify.AbstractLinkedCpiTx
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractLinkedCpiTx."
