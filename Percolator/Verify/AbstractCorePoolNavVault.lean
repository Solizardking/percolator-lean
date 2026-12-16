import Percolator.Verify.AbstractCorePoolNavLaws
namespace Percolator.Verify.AbstractCorePoolNav
open LeanSVM LeanSVM.Verify TypedChainComposition AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw
open AbstractBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf AbstractCoreLiveFields
open TypedModuleMathAndIns AbstractCoreInsBufLink AbstractVaultSpecs AbstractTradeWire1
/-- The compiled shortfall witness has strictly falling buffer NAV with 100 positive shares.
Both endpoint cash balances agree exactly with their market projections. -/
theorem compiled_shortfall_positive_share_buffer_nav_loss :
    ∃ (m1 m2 : ChainAcct) (b b' : BufferState),
      MktInsStepLaw Pubkey.zero [] m1 m2 ∧ MktBufStepLaw Pubkey.zero [] m1 m2 ∧
      BufferTrace b b' ∧ b.cash = (acctMktBuffer m1).toNat ∧
      b'.cash = (acctMktBuffer m2).toNat ∧
      b.totalShares = 100 ∧ b'.totalShares = 100 ∧
      b.cash = 400 ∧ b'.cash = 250 ∧
      b'.cash * b.totalShares < b.cash * b'.totalShares := by
  obtain ⟨m1, m2, ins, buf, before, after, -, -⟩ := AbstractCoreInsBufLink.compiled_core_settle_ins_buf_witness.2
  exact ⟨m1, m2, ⟨400, 100, 0, 0, 0⟩, ⟨250, 100, 0, 0, 150⟩, ins, buf, .step (.refl _) (.charge 150),
    before.symm, after.symm, rfl, rfl, rfl, rfl, by decide⟩
/-- Unconditional non-decreasing buffer NAV is incompatible with permitted shortfall charges. -/
theorem buffer_trace_nav_monotonicity_false :
    ¬ (∀ b b' : BufferState, 0 < b.totalShares → BufferTrace b b' →
      b.cash * b'.totalShares ≤ b'.cash * b.totalShares) := by
  intro monotone
  obtain ⟨-, -, b, b', -, -, trace, -, -, shares, -, -, -, loss⟩ :=
    compiled_shortfall_positive_share_buffer_nav_loss
  exact Nat.not_le_of_lt loss (monotone b b' (by omega) trace)
/-- Positive-share abstract fronting, repayment, then proportional insurance withdrawal. -/
theorem positive_share_front_repay_withdraw :
    InsPoolTrace 5000 (900, 100, 100, false) (900, 0, 90, false) ∧
      (900 + 100) * 90 ≤ (900 + 0) * 100 :=
  let trace := Star.snoc (Star.snoc
    (InsPoolTrace.single (.fronting 900 100 100 100 (by decide) (by decide)))
    (.repay 800 200 100 200 false (by decide)))
    (.withdraw 1000 0 100 10 100 false (by decide) (by decide))
  ⟨trace, (insPoolTrace_nav_nondecreasing (by decide) trace).2 rfl⟩
/-- Transfer selected-market laws, using the financial frame for every other tracked key. -/
theorem tracked_laws_of_selected
    {c c' : Chain} {pid key selected : Pubkey} {sg : List Pubkey}
    {m1 m2 a1 a2 : ChainAcct}
    (old : c.accts key = some m1) (new : c'.accts key = some m2)
    (oldSelected : c.accts selected = some a1) (newSelected : c'.accts selected = some a2)
    (ins : MktInsStepLaw pid sg a1 a2) (buf : MktBufStepLaw pid sg a1 a2)
    (frame : key ≠ selected → InsBufFieldsEq m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  by_cases same : key = selected
  · cases oldSelected.symm.trans (same ▸ old)
    cases newSelected.symm.trans (same ▸ new)
    exact ⟨ins, buf, resolvedFrontedZero_of_ins_law ins live1 live2 zero⟩
  · exact ins_buf_laws_of_fields_eq (frame same) zero
theorem tracked_key_ne_of_size
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {n : Nat} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {m : ChainAcct} {sz : Nat}
    (old : c.accts key = some m) (size : (b.acct i).data.size = sz)
    (live : isLiveMktAcct pid m) (different : MktOff.size.toNat ≠ sz) : key ≠ b.key i :=
  key_ne_of_size b old size live different
/-- A vault transfer preserves every live market other than its checked state slot. -/
theorem vault_other_market_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market} {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (result : PostGen (svm_codec Market) b src dst mint amount du mu hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (other : key ≠ b.key 1) : InsBufFieldsEq m1 m2 :=
  vault_transfer_other_fields result hNe22 old new live
    (tracked_key_ne_of_size b old pre.dexSize live (by decide)) other
private theorem vault_gen_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {b : TxSlotBundle c metas sg ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {mu : Market → Market} {hCpi : VerifyCpiHandler} {post : SvmState}
    {tracked1 tracked2 : ChainAcct}
    (op : LiveOp) (pre : PreGen (svm_codec Market) b Market.size MAGIC_MARKET)
    (result : PostGen (svm_codec Market) b src dst mint amount du mu hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some tracked1) (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1)
    (records : ∀ {m2 : ChainAcct},
      Market.readBytes m2.data = mu (Market.readBytes (b.acct 1).data) →
      CoreLiveOpRecord op sg (b.acct 1) m2 ∧ CoreBufLiveOpRecord op sg (b.acct 1) m2) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨_, hm2, -, -, read⟩ := result.stateCommit
  obtain ⟨ins, buf⟩ := records read
  exact tracked_laws_of_selected old new pre.stPresent hm2
    (mktInsStepLaw_of_any_core_liveOp op ins) (mktBufStepLaw_of_any_core_buf_liveOp op buf)
    (vault_other_market_fields pre result hNe22 old new live1) live1 live2 zero
/-- The compiled depositInsurance handler discharges both laws for any tracked live market. -/
theorem compiled_depositInsurance_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨b, -, -, -, -, -, pre, result, noWrap⟩ :=
    AbstractVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy hNe22 run
  exact vault_gen_tracked_laws .depositInsurance pre result hNe22 old new live1 live2 zero fun read =>
    ⟨⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read, Nat.le.intro
      ((congrArg (UInt64.toNat ∘ Market.insurance) read).trans (u64_add_toNat_noWrap noWrap)).symm⟩,
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.buffer) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, congrArg Market.maxFrontBps read⟩⟩
/-- The compiled withdrawBuffer handler discharges both laws for any tracked live market. -/
theorem compiled_withdrawBuffer_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨b, auth, -, nonzero, authority, positive, funded, -, -, pre, result⟩ :=
    AbstractVaultSpecs.handleWithdrawBuffer_gen bounds policy hNe22 run
  rw [← show Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) from pre.stRead]
    at nonzero authority funded
  exact vault_gen_tracked_laws .withdrawBuffer pre result hNe22 old new live1 live2 zero fun read =>
    ⟨⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩,
    ⟨nonzero, (show acctMktBufferAuth (b.acct 1) = b.key 2 from authority) ▸ auth.signer,
      congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insurance) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, (byteArrayReadU64 ix 1).toNat,
      UInt64.lt_iff_toNat_lt.mp positive, Nat.eq_add_of_sub_eq (UInt64.le_iff_toNat_le.mp funded)
        (((congrArg (UInt64.toNat ∘ Market.buffer) read).trans (UInt64.toNat_sub_of_le _ _ funded)).symm) ▸ rfl⟩⟩
/-- The compiled depositBuffer handler discharges both laws for any tracked live market. -/
theorem compiled_depositBuffer_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  obtain ⟨_, noWrap⟩ := depositBuffer_checked bounds policy hNe22 run
  obtain ⟨b, -, -, -, -, -, pre, result⟩ := handleDepositBuffer_gen bounds policy hNe22 run
  exact vault_gen_tracked_laws .depositBuffer pre result hNe22 old new live1 live2 zero fun read =>
    ⟨⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩,
      ⟨⟨(byteArrayReadU64 ix 1).toNat,
        (congrArg (UInt64.toNat ∘ Market.buffer) read).trans (u64_add_toNat_noWrap noWrap)⟩,
        congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insurance) read,
        congrArg (UInt64.toNat ∘ Market.insFronted) read⟩⟩
/-- Insurance withdrawals preserve buffer cash on every tracked live market. -/
theorem compiled_withdrawInsurance_tracked_laws
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (bounds : AgaveTxBounds c metas sg ix) (policy : CpiPolicyAgave pid hCpi)
    (hNe22 : pid ≠ splToken2022ProgId)
    (run : Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, result⟩ := handleWithdrawInsurance_gen bounds policy hNe22 run
  obtain ⟨_, lookup, -, -, read⟩ := result.stateCommit
  exact tracked_laws_of_selected old new pre.stPresent lookup
    ((core_withdrawInsurance_mktInsStepLaw bounds policy hNe22 run).1 _ _ _ pre.stPresent lookup)
    (mktBufStepLaw_of_withdrawInsuranceRecord (congrArg Market.status read)
      (congrArg (UInt64.toNat ∘ Market.buffer) read) (congrArg (UInt64.toNat ∘ Market.insFronted) read))
    (vault_other_market_fields pre result hNe22 old new live1) live1 live2 zero
theorem nonMkt_slot {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {pid : Pubkey} {n : Nat} {b : TxSlotBundle c metas sg ix pid n}
    {i : Fin n} {k : Nat} (hk : i.val = k) (hLt : k < n) {sz : Nat}
    (hSz : (b.acct ⟨k, hLt⟩).data.size = sz) (hNe : sz ≠ MktOff.size.toNat) :
    (b.acct i).data.size ≠ MktOff.size.toNat :=
  fun e => hNe (hSz.symm.trans ((congrArg (fun x => (b.acct x).data.size) (Fin.ext hk.symm)).trans e))
theorem other_market_fields_of_dirtyData_nonMkt
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {n : Nat} {b : TxSlotBundle c metas sg ix pid n} {ds : List Nat} {post : SvmState}
    {m1 m2 : ChainAcct}
    (frame : MemStackOr b.sPre post (b.inDirtyDataSlots ds))
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1)
    (avoid : ∀ i : Fin n, i.val ∈ ds → (b.acct i).data.size ≠ MktOff.size.toNat ∨ key ≠ b.key i) :
    InsBufFieldsEq m1 m2 := by
  have untouched := b.commitTx_untouched_of_memStackOr rfl
    (frame.weaken fun _ => b.inDirtyDataSlots_sub_inDirtySlots) (key := key) (fun i _ hit mem =>
      (avoid i mem).elim (fun neSz => key_ne_of_size b old rfl live neSz.symm hit.symm) (· hit.symm))
    (by simp [old])
  exact insBufFieldsEq_of_market_eq
    (congrArg (fun a : ChainAcct => Market.readBytes a.data) (Option.some.inj ((new ▸ untouched).trans old)))
/-- The three-slot frame excludes all other live markets, including extra transaction accounts. -/
theorem dmp_other_market_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    (u : DMPCtx c metas sg ix pid) {post : SvmState} {m1 m2 : ChainAcct}
    (frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]))
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (other : key ≠ u.b.key 1) : InsBufFieldsEq m1 m2 := by
  refine other_market_fields_of_dirtyData_nonMkt frame old new live fun i mem => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h | h | h
  · exact Or.inl (nonMkt_slot h (by decide) (dmp_acct_eq u.b u.hD ▸ u.szD) (by decide))
  · exact Or.inr fun eq => other (eq.trans (congrArg u.b.key (Fin.ext h)))
  · exact Or.inl (nonMkt_slot h (by decide) (dmp_acct_eq u.b u.hP ▸ u.szP) (by decide))
theorem dmp_laws_of_writes
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
    {post : SvmState} {key : Pubkey} {tracked1 tracked2 : ChainAcct}
    (u : DMPCtx c metas sg ix pid)
    (writes : MemStackOr u.b.sPre post (AbstractKernelInvPfl.PflFoot
      (u.b.dataPtr 0) (u.b.dataPtr 1) (u.b.dataPtr 2)))
    (old : c.accts key = some tracked1)
    (new : (commitTx c metas sg post).accts key = some tracked2)
    (live1 : isLiveMktAcct pid tracked1) (live2 : isLiveMktAcct pid tracked2)
    (zero : ResolvedFrontedZero tracked1)
    (laws : ∀ {m2 : ChainAcct}, Market.readBytes m2.data = Market.read post (u.b.dataPtr 1) →
      ResolvedFrontedZero u.oM →
      MktInsStepLaw pid sg u.oM m2 ∧ MktBufStepLaw pid sg u.oM m2) :
    MktInsStepLaw pid sg tracked1 tracked2 ∧ MktBufStepLaw pid sg tracked1 tracked2 ∧
      ResolvedFrontedZero tracked2 := by
  have frame : MemStackOr u.b.sPre post (u.b.inDirtyDataSlots [0, 1, 2]) :=
    writes.weaken fun _ hx => dmp_foot_dirty u hx
  obtain ⟨m2, hm2, -, -, -, read⟩ := Market.readBytes_commitTx u.b rfl frame
    (u.hnd 1) u.hM (u.szM ▸ Nat.le_refl _) u.wM
  by_cases same : key = u.b.key 1
  · cases u.hM.symm.trans (same ▸ old)
    cases hm2.symm.trans (same ▸ new)
    obtain ⟨ins, buf⟩ := laws read zero
    exact ⟨ins, buf, resolvedFrontedZero_of_ins_law ins live1 live2 zero⟩
  · exact ins_buf_laws_of_fields_eq (dmp_other_market_fields u frame old new live1 same) zero
theorem tracked_laws_of_settleEffect
    {c c' : Chain} {pid key selected : Pubkey} {sg : List Pubkey}
    {m1 m2 a1 a2 : ChainAcct} {M1 M2 : Market}
    (old : c.accts key = some m1) (new : c'.accts key = some m2)
    (oldSel : c.accts selected = some a1) (newSel : c'.accts selected = some a2)
    (rd1 : Market.readBytes a1.data = M1) (rd2 : Market.readBytes a2.data = M2)
    (effect : SettleEffect M1 M2) (frame : key ≠ selected → InsBufFieldsEq m1 m2)
    (live1 : isLiveMktAcct pid m1) (live2 : isLiveMktAcct pid m2)
    (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧ ResolvedFrontedZero m2 :=
  let ⟨ins, buf⟩ := effect_shapes effect rd1 rd2
  tracked_laws_of_selected old new oldSel newSel
    (mktInsStepLaw_of_insSettleShape ins) (mktBufStepLaw_of_settleChargeRecord ins buf)
    frame live1 live2 zero
end Percolator.Verify.AbstractCorePoolNav
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolNav."
