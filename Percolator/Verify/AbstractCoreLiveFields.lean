import Percolator.Verify.AbstractCoreLiveInsBuf

namespace Percolator.Verify.AbstractCoreLiveFields

open AbstractCoreLiveInsBuf LeanSVM LeanSVM.Verify
  AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw AbstractBufferNavAndBounty
open LeanSVM.Verify.FrameAuto LeanSVM.Verify.AgaveAuto AbstractVaultSpecs

variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} {key : Pubkey} {m1 m2 : ChainAcct}

theorem key_ne_of_size
    {n : Nat} (b : TxSlotBundle c metas sg ix pid n) {i : Fin n} {m : ChainAcct} {sz : Nat}
    (old : c.accts key = some m) (size : (b.acct i).data.size = sz)
    (live : isLiveMktAcct pid m) (different : MktOff.size.toNat ≠ sz) : key ≠ b.key i := by
  intro same
  have account : b.acct i = m := acctOrEmpty_eq_of_lookup (same ▸ old)
  exact different (live.2.1.symm.trans (account ▸ size))

/-- Token transfers preserve a live market outside their checked DEX and state slots. -/
theorem vault_transfer_other_fields
    {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid key : Pubkey}
    {α : Type} {codec : TypedStructCodec α} {b : TxSlotBundle c metas sg ix pid 7}
    {src dst mint : Fin 7} {amount : UInt64} {du : Dex → Dex} {au : α → α}
    {hCpi : VerifyCpiHandler} {post : SvmState} {m1 m2 : ChainAcct}
    (result : PostGen codec b src dst mint amount du au hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (dex : key ≠ b.key 0) (state : key ≠ b.key 1) :
    InsBufFieldsEq m1 m2 := by
  obtain ⟨a, lookup, -, data⟩ : ∃ a, (commitTx c metas sg post).accts key = some a ∧
      a.owner = m1.owner ∧ a.data = m1.data := by
    rcases result.tokProg with token | token
    · exact result.others key m1 dex state
        (key_ne_of_size b old (result.spl token).srcSize live (by decide))
        (key_ne_of_size b old (result.spl token).dstSize live (by decide)) old
    · have keep (i : Fin 7) (hi : i = src ∨ i = dst) (eqKey : key = b.key i) :=
        (result.tok22Keep token i hi (by
          have account : b.acct i = m1 := acctOrEmpty_eq_of_lookup (eqKey ▸ old)
          rw [account, live.1]
          exact hNe22)).1 m1 (eqKey ▸ old)
      by_cases source : key = b.key src
      · exact source ▸ keep src (Or.inl rfl) source
      by_cases dest : key = b.key dst
      · exact dest ▸ keep dst (Or.inr rfl) dest
      exact result.others key m1 dex state source dest old
  exact insBufFieldsEq_of_lookup_data new lookup data

/-- A collateral transfer rewrites only DEX, portfolio and SPL token accounts. -/
private theorem collateral_fields
    {b : TxSlotBundle c metas sg ix pid 7} {src dst mint : Fin 7} {amount : UInt64}
    {du : Dex → Dex} {pu : PortfolioHeader → PortfolioHeader}
    (pre : PreGen (svm_codec PortfolioHeader) b portfolioLayout.totalSize MAGIC_PORTFOLIO)
    (result : PostGen (svm_codec PortfolioHeader) b src dst mint amount du pu hCpi post)
    (hNe22 : pid ≠ splToken2022ProgId)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  exact vault_transfer_other_fields result hNe22 old new live
    (key_ne_of_size b old pre.dexSize live (by decide)) (key_ne_of_size b old pre.stSize live (by decide))

section Compiled
variable (bounds : AgaveTxBounds c metas sg ix)
include bounds

/-- Portfolio initialization cannot modify a present live market. -/
theorem compiled_initPortfolio_ins_buf_fields
    (run : Core.SimpleOps.handleInitPortfolio ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .initPortfolio) (by simp) run
  have effect := AbstractSimpleSpecs.initPortfolio_effect bounds defaultRun
  obtain ⟨b, -, -, untouched⟩ := effect.1
  obtain ⟨a, lookup, size, -, -⟩ := effect.2 b
  exact insBufFieldsEq_of_untouched_size committed old new live lookup size (by decide) untouched

/-- Matcher selection changes portfolio bytes and preserves a tracked live market. -/
theorem compiled_setPortfolioMatcher_ins_buf_fields
    (run : Core.SimpleOps.handleSetPortfolioMatcher ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .setPortfolioMatcher) (by simp) run
  have effect := AbstractSimpleSpecs.setPortfolioMatcher_effect bounds defaultRun
  obtain ⟨b, -, -, -, -, -, -, -, -, -, -, untouched⟩ := effect.1
  obtain ⟨a', lookup', -, size, -, -⟩ := effect.2 b
  exact insBufFieldsEq_of_untouched_size committed old new live lookup' size (by decide) untouched

/-- Creating a fresh market leaves every already-live market's financial fields unchanged. -/
theorem compiled_createMarket_ins_buf_fields
    (run : Core.SimpleOps.handleCreateMarket ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .createMarket) (by simp) run
  obtain ⟨b, d, m, hd, hm, dex, size, magic, -, -, frame, -⟩ :=
    AbstractSimpleSpecs.createMarket_effect bounds defaultRun
  have dNe := key_ne_of_size b.tx old (acctOrEmpty_eq_of_lookup hd ▸ dex.2.1) live (by decide)
  have mNe : key ≠ b.mktKey := fun same =>
    (by decide : MAGIC_MARKET ≠ 0) (live.2.2.symm.trans (Option.some.inj ((same ▸ old).symm.trans hm) ▸ magic))
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtySlots [0, 1]) := by
    apply frame.weaken
    intro x hx
    apply b.tx.inDirtyDataSlots_sub_inDirtySlots
    rcases hx with hx | hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) hd dex.2.1 hx
    · exact TypedSimpleWire.in_slot_dirty (b.allNonDup 1) (by simp) hm size hx
  have same := b.tx.commitTx_untouched_of_memStackOr rfl dirty (key := key) (fun i _ hit member => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with eq | eq
    · exact dNe (hit.symm.trans (congrArg b.tx.key (Fin.ext eq : i = 0)))
    · exact mNe (hit.symm.trans (congrArg b.tx.key (Fin.ext eq : i = 1)))) (by simp [old])
  exact insBufFieldsEq_of_lookup_data new ((congrArg (·.accts key) committed).symm.trans (same.trans old)) rfl

/-- Oracle updates frame insurance, fronting, buffer, status and the fronting cap. -/
theorem compiled_updateOracle_ins_buf_fields
    (run : Core.SimpleOps.handleUpdateOracle ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2) :
    InsBufFieldsEq m1 m2 := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .updateOracle) (by simp) run
  have effect := AbstractSimpleSpecs.oracle_effect bounds defaultRun
  obtain ⟨b, a, lookup, -⟩ := effect.1
  obtain ⟨-, size, -, writable, valid, writes⟩ := effect.2 b a lookup
  have dirty : MemStackOr b.tx.sPre t (b.tx.inDirtyDataSlots [0]) :=
    writes.weaken fun _ hx => TypedSimpleWire.in_slot_dirty (b.allNonDup 0) (by simp) lookup size hx
  by_cases tracked : key = b.mktKey
  · obtain ⟨a2, lookup2, -, -, -, read⟩ := Market.readBytes_commitTx b.tx rfl dirty
      (b.allNonDup 0) lookup (size ▸ Nat.le_refl _) writable
    subst tracked
    obtain rfl : a = m1 := Option.some.inj (lookup.symm.trans old)
    obtain rfl : a2 = m2 := Option.some.inj (lookup2.symm.trans ((congrArg (·.accts b.mktKey) committed).trans new))
    have account : b.tx.acct 0 = a := acctOrEmpty_eq_of_lookup lookup
    have readPre : Market.readBytes a.data = Market.read b.tx.sPre b.mktData :=
      account ▸ Market.readBytes_eq_read_pre b.tx (b.allNonDup 0) (account ▸ size ▸ Nat.le_refl _)
    have fields := (TypedSimpleWire.oracleRules b valid defaultRun).2.2.2.2.2.2.2.2.2.2
    change Market.readBytes a2.data = Market.read t b.mktData at read
    rw [← read, ← readPre] at fields
    exact ⟨congrArg Market.insurance fields, congrArg Market.insFronted fields, congrArg Market.buffer fields,
      congrArg Market.status fields, congrArg Market.maxFrontBps fields⟩
  · have same := b.tx.commitTx_untouched_of_memStackOr rfl
      (dirty.weaken fun _ => b.tx.inDirtyDataSlots_sub_inDirtySlots) (key := key) (fun i _ hit member =>
        tracked (hit.symm.trans (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp member))))) (by simp [old])
    exact insBufFieldsEq_of_lookup_data new ((congrArg (·.accts key) committed).symm.trans (same.trans old)) rfl

variable (policy : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
include policy hNe22

/-- Recover the checked buffer-add bound from the public transfer result. -/
theorem depositBuffer_checked
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas sg ix pid 7,
      (acctMktBuffer (b.acct 1)).toNat + (byteArrayReadU64 ix 1).toNat < 2 ^ 64 := by
  obtain ⟨b, -, -, -, -, -, -, -, bound⟩ := handleDepositBuffer_gen_noWrap bounds policy hNe22 run
  exact ⟨b, bound⟩

/-- Buffer deposits derive both financial records from the compiled checked addition. -/
theorem compiled_depositBuffer_ins_buf_laws
    (run : Core.VaultOps.handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .depositBuffer sg m1 m2 ∧ CoreBufLiveOpRecord .depositBuffer sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, -, -, -, -, -, pre, result, noWrap⟩ :=
    handleDepositBuffer_gen_noWrap bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  exact vault_laws_of_records .depositBuffer pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩
    ⟨⟨(byteArrayReadU64 ix 1).toNat,
        (congrArg (UInt64.toNat ∘ Market.buffer) read).trans (u64_add_toNat_noWrap noWrap)⟩,
      congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insurance) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

/-- Compiled collateral deposits leave every tracked live-market financial field unchanged. -/
theorem compiled_depositCollateral_ins_buf_fields
    (run : Core.VaultOps.handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, -, pre, result, -⟩ :=
    handleDepositCollateral_complete bounds policy hNe22 run
  exact collateral_fields pre result.1 hNe22 old new live

/-- Compiled collateral withdrawals leave every tracked live-market financial field unchanged. -/
theorem compiled_withdrawCollateral_ins_buf_fields
    (run : Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, -, -, pre, result, -⟩ :=
    handleWithdrawCollateral_complete bounds policy hNe22 run
  exact collateral_fields pre result.1 hNe22 old new live

/-- DEX initialization writes fresh DEX/vault bytes and preserves every present live market. -/
theorem compiled_initDex_ins_buf_fields
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation pid hCpi)
    (run : Core.SimpleOps.handleInitDex ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) : InsBufFieldsEq m1 m2 := by
  obtain ⟨b, -, -, -, d, s4, hd, size, -, -, -, vaultSize, -, writes, -, tail⟩ :=
    AbstractSimpleSpecs.initDex_effect bounds policy (Or.inr ⟨hNe22, h22⟩)
      TypedSimpleWire.initDex_unpack_default run
  have nd := b.allNonDup
  have dNe := key_ne_of_size b.tx old (acctOrEmpty_eq_of_lookup hd ▸ size) live (by decide)
  have vNe := key_ne_of_size b.tx old vaultSize live (by decide)
  let dirty : Pubkey → Prop := fun k => k = b.dexKey ∨ k = b.vaultPdaKey
  have avoidD : SlotsAvoid c metas sg dirty (inSpan b.dexData Dex.size) :=
    (SlotsAvoid.of_dirtyDataSlots (b := b.tx) (slots := [0])
      (fun i hi => Or.inl (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi))))).mono
      fun _ hx => TypedSimpleWire.in_slot_dirty (nd 0) (by simp) hd size hx
  have avoidV : SlotsAvoid c metas sg dirty (b.tx.inDirtySlots [3]) :=
    SlotsAvoid.of_dirtySlots (b := b.tx)
      fun i hi => Or.inr (congrArg b.tx.key (Fin.ext (List.mem_singleton.mp hi)))
  have inside : WithinSlot b.tx 3 (AccountView.ownerPtr (b.tx.slotPtr 3)) 213 :=
    slot_subspan (nd 3) (by simp [slotSize, ABI.accOwnerOffset, ABI.maxPermittedDataIncrease])
  have initialWrites : MemStackOr b.tx.sPre s4 (fun x =>
      inSpan (b.tx.slotPtr 1 + ABI.accLamportsOffset) 8 x ∨ b.tx.inDirtySlots [3] x) :=
    writes.weaken fun _ => Or.imp_right fun hit =>
      ⟨3, by decide, nd 3, TypedSimpleWire.slot_contains_span inside hit⟩
  have avoid := ((TypedSimpleWire.lamports_avoid b.tx (nd 1)).union avoidV).union avoidD
  obtain ⟨a, lookup, -, data, -⟩ := (accountFrame_of_avoid bounds rfl (initialWrites.trans_union tail) avoid).present
    key m1 (fun h => h.elim dNe vNe) old
  exact insBufFieldsEq_of_lookup_data new lookup data

end Compiled

end Percolator.Verify.AbstractCoreLiveFields
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveFields."
