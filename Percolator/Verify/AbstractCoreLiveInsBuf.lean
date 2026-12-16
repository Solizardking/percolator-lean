import Percolator.Verify.AbstractExactCoreSpecTradeOpenCore
import Percolator.Verify.AbstractExactCoreSpecTradeCloseCore
import Percolator.Verify.AbstractExactCoreSpecTradeHandoffCore
import Percolator.Verify.AbstractExactCoreSpecLiqClear
import Percolator.Verify.AbstractCoreInsBufLink

/-!
Compiled Core insurance and buffer discharge for all 21 LiveOps.

The nine frame operations, four direct vault transfers, refresh, wind-down,
dead-leg clearing, resolution and resolved claims derive their financial laws from
serialized compiled execution. Liquidation includes both victim and takeover
settlement and the ADL status flip. Trade and matcher trade compose the compiled
settlement effects through matching and fees, including every matcher market.

The unified 21-operation theorem derives both market step laws and preserves
resolved zero fronting without assuming either Core financial record. For operations
other than insurance withdrawal it also supplies combined insurance and buffer steps
under the account typing, execution and unsigned pool-authority conditions, with
exact endpoint buffer cash. This completes the compiled discharge for issue 107.
-/
namespace Percolator.Verify.AbstractCoreLiveInsBuf


open LeanSVM LeanSVM.Verify TypedChainComposition
  AbstractInsuranceSpecs TypedInsCoreLiveOpsLaw AbstractBufferNavAndBounty

/-- Resolved markets carry no outstanding insurance fronting. -/
def ResolvedFrontedZero (m : ChainAcct) : Prop :=
  acctMktStatus m = STATUS_RESOLVED → acctMktInsFronted m = 0

/-- The insurance law preserves the resolved-fronting invariant on live accounts. -/
theorem resolvedFrontedZero_of_ins_law {perc : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (law : MktInsStepLaw perc sg m1 m2)
    (live1 : isLiveMktAcct perc m1) (live2 : isLiveMktAcct perc m2)
    (zero : ResolvedFrontedZero m1) : ResolvedFrontedZero m2 := by
  intro resolved
  exact UInt64.toNat_inj.mp ((law live1 live2).2.1 resolved
    ((Classical.em _).symm.imp_right fun status => congrArg UInt64.toNat (zero status)))

/-- Field preservation transports the resolved-fronting invariant without account typing. -/
theorem resolvedFrontedZero_of_fields {m1 m2 : ChainAcct}
    (status : acctMktStatus m2 = acctMktStatus m1)
    (front : acctMktInsFronted m2 = acctMktInsFronted m1)
    (zero : ResolvedFrontedZero m1) : ResolvedFrontedZero m2 := by
  intro resolved
  exact front.trans (zero (status.symm.trans resolved))

/-- Settlement cannot introduce fronting into a resolved market. -/
theorem resolvedFrontedZero_of_settleShape {m1 m2 : ChainAcct}
    (shape : InsSettleShape m1 m2) (zero : ResolvedFrontedZero m1) : ResolvedFrontedZero m2 := by
  obtain ⟨R, A, -, net, status, -, noFront, -⟩ := shape
  intro resolved
  have before : acctMktStatus m1 = STATUS_RESOLVED := status.elim (·.symm.trans resolved)
    fun winddown => absurd (winddown.2.symm.trans resolved) (by decide)
  have front : (acctMktInsFronted m1).toNat = 0 := congrArg UInt64.toNat (zero before)
  have amount := noFront before
  exact UInt64.toNat_inj.mp (show (acctMktInsFronted m2).toNat = 0 by omega)

/-- The five tracked fields needed by frame-operation discharge. -/
def InsBufFieldsEq (m1 m2 : ChainAcct) : Prop :=
  acctMktInsurance m2 = acctMktInsurance m1 ∧
  acctMktInsFronted m2 = acctMktInsFronted m1 ∧
  acctMktBuffer m2 = acctMktBuffer m1 ∧
  acctMktStatus m2 = acctMktStatus m1 ∧
  acctMktMaxFrontBps m2 = acctMktMaxFrontBps m1

/-- Equal market reads preserve the five financial projections. -/
theorem insBufFieldsEq_of_market_eq {m1 m2 : ChainAcct}
    (same : Market.readBytes m2.data = Market.readBytes m1.data) : InsBufFieldsEq m1 m2 :=
  ⟨congrArg Market.insurance same, congrArg Market.insFronted same,
    congrArg Market.buffer same, congrArg Market.status same, congrArg Market.maxFrontBps same⟩

/-- A financial frame supplies the two laws and preserves resolved fronting. -/
theorem ins_buf_laws_of_fields_eq {perc : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (fields : InsBufFieldsEq m1 m2) (zero : ResolvedFrontedZero m1) :
    MktInsStepLaw perc sg m1 m2 ∧ MktBufStepLaw perc sg m1 m2 ∧ ResolvedFrontedZero m2 := by
  obtain ⟨cash, front, buffer, status, -⟩ := fields
  exact ⟨mktInsStepLaw_of_keepRecord status (congrArg UInt64.toNat front)
      (Nat.le_of_eq (congrArg UInt64.toNat cash.symm)),
    mktBufStepLaw_of_keepRecord status (congrArg UInt64.toNat buffer) (congrArg UInt64.toNat front),
    resolvedFrontedZero_of_fields status front zero⟩

/-- Preserving market bytes preserves both financial step laws. -/
theorem ins_buf_laws_of_data_eq {perc : Pubkey} {sg : List Pubkey} {m1 m2 : ChainAcct}
    (same : m2.data = m1.data) :
    MktInsStepLaw perc sg m1 m2 ∧ MktBufStepLaw perc sg m1 m2 :=
  ⟨mktInsStepLaw_of_keepRecord (congrArg (fun d => (Market.readBytes d).status) same)
      (congrArg (fun d => (Market.readBytes d).insFronted.toNat) same)
      (Nat.le_of_eq (congrArg (fun d => (Market.readBytes d).insurance.toNat) same.symm)),
    mktBufStepLaw_of_keepRecord (congrArg (fun d => (Market.readBytes d).status) same)
      (congrArg (fun d => (Market.readBytes d).buffer.toNat) same)
      (congrArg (fun d => (Market.readBytes d).insFronted.toNat) same)⟩

/-- The market projection tracked by the insurance and buffer laws. -/
def MarketInsBufEq (M N : Market) : Prop :=
  N.insurance = M.insurance ∧ N.insFronted = M.insFronted ∧ N.buffer = M.buffer ∧
    N.status = M.status ∧ N.maxFrontBps = M.maxFrontBps

theorem MarketInsBufEq.refl (M : Market) : MarketInsBufEq M M :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem MarketInsBufEq.trans {M N P : Market}
    (h1 : MarketInsBufEq M N) (h2 : MarketInsBufEq N P) : MarketInsBufEq M P :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

theorem insBufFieldsEq_of_lookup_data {o : Option ChainAcct} {m1 m2 a : ChainAcct}
    (new : o = some m2) (lookup : o = some a) (data : a.data = m1.data) : InsBufFieldsEq m1 m2 :=
  insBufFieldsEq_of_market_eq (congrArg Market.readBytes ((Option.some.inj (new.symm.trans lookup)) ▸ data))

theorem vault_laws_of_records {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {pid key : Pubkey} {post : SvmState} {m1 m2 : ChainAcct} (op : LiveOp)
    (h1 : c.accts key = some m1) (h2 : (commitTx c metas sg post).accts key = some m2)
    (hIns : CoreLiveOpRecord op sg m1 m2) (hBuf : CoreBufLiveOpRecord op sg m1 m2)
    (hSt : acctMktStatus m2 = acctMktStatus m1) (hFr : acctMktInsFronted m2 = acctMktInsFronted m1) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord op sg m1 m2 ∧ CoreBufLiveOpRecord op sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) :=
  ⟨key, m1, m2, h1, h2, hIns, hBuf, mktInsStepLaw_of_any_core_liveOp op hIns,
    mktBufStepLaw_of_any_core_buf_liveOp op hBuf, resolvedFrontedZero_of_fields hSt hFr⟩

theorem insBufFieldsEq_of_untouched_size {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {pid key otherKey : Pubkey} {m1 m2 other : ChainAcct}
    {post t : SvmState} {sz : Nat}
    (committed : commitTx c metas sg t = commitTx c metas sg post)
    (old : c.accts key = some m1) (new : (commitTx c metas sg post).accts key = some m2)
    (live : isLiveMktAcct pid m1) (lookup : c.accts otherKey = some other)
    (size : other.data.size = sz) (neq : MktOff.size.toNat ≠ sz)
    (untouched : ∀ k, k ≠ otherKey → (c.accts k = none → metaIsWritable metas k = false) →
      (commitTx c metas sg t).accts k = c.accts k) :
    InsBufFieldsEq m1 m2 := by
  have different : key ≠ otherKey := fun same =>
    neq (live.2.1.symm.trans ((Option.some.inj ((same ▸ old).symm.trans lookup)) ▸ size))
  exact insBufFieldsEq_of_lookup_data new ((congrArg (·.accts key) committed).symm.trans
    ((untouched key different (by simp [old])).trans old)) rfl

section Compiled
variable {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
include bounds

/-- Permissionless wind-down changes only status and derives the zero-charge shape. -/
theorem compiled_startWindDown_ins_buf_laws
    (run : Core.SimpleOps.handleStartWindDown ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .startWindDown sg m1 m2 ∧ CoreBufLiveOpRecord .startWindDown sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨t, defaultRun, committed⟩ :=
    TypedSimpleWire.simple_default_run (o := .startWindDown) (by simp) run
  obtain ⟨b, active, -, ⟨m2, hm2, -, -, read⟩, -⟩ :=
    AbstractSimpleSpecs.handleStartWindDown_spec bounds defaultRun
  rw [committed] at hm2
  have status : acctMktStatus m2 = STATUS_WINDDOWN := congrArg Market.status read
  have insRecord : InsSettleShape b.mktAcct m2 := insSettleShape_flip active status
    (congrArg (UInt64.toNat ∘ Market.insurance) read) (congrArg (UInt64.toNat ∘ Market.insFronted) read)
    (congrArg Market.maxFrontBps read)
  have bufRecord : CoreBufLiveOpRecord .startWindDown sg b.mktAcct m2 :=
    ⟨insRecord, 0, (Nat.add_zero _).trans (congrArg (UInt64.toNat ∘ Market.buffer) read),
      Or.inr ⟨active, status⟩, congrArg Market.maxFrontBps read⟩
  exact ⟨b.mktKey, b.mktAcct, m2, b.mkt_some, hm2, insRecord, bufRecord,
    mktInsStepLaw_of_any_core_liveOp .startWindDown insRecord,
    mktBufStepLaw_of_any_core_buf_liveOp .startWindDown bufRecord, fun _ resolved =>
      absurd (status.symm.trans resolved) (by decide)⟩

variable (policy : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
include policy hNe22

/-- Compiled insurance deposits derive both records without financial hypotheses. -/
theorem compiled_depositInsurance_ins_buf_laws
    (run : Core.VaultOps.handleDepositInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .depositInsurance sg m1 m2 ∧ CoreBufLiveOpRecord .depositInsurance sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, -, -, -, -, -, pre, result, noWrap⟩ :=
    AbstractVaultSpecs.handleDepositInsurance_gen_noWrap bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  exact vault_laws_of_records .depositInsurance pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le.intro ((congrArg (UInt64.toNat ∘ Market.insurance) read).trans (u64_add_toNat_noWrap noWrap)).symm⟩
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.buffer) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, congrArg Market.maxFrontBps read⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

/-- The compiled signer check supplies insurance-authority membership. -/
theorem compiled_withdrawInsurance_ins_buf_laws
    (run : Core.VaultOps.handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      acctMktInsuranceAuth m1 ≠ Pubkey.zero ∧ acctMktInsuranceAuth m1 ∈ sg ∧
      (acctMktInsurance m2).toNat < (acctMktInsurance m1).toNat ∧
      acctMktInsFronted m2 = acctMktInsFronted m1 ∧ acctMktStatus m2 = acctMktStatus m1 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨key, m1, m2, old, new, nonzero, signer, cash, front, status, ins, buf⟩ :=
    AbstractCoreInsBufLink.compiled_withdrawInsurance_ins_buf_laws bounds policy hNe22 run
  exact ⟨key, m1, m2, old, new, nonzero, signer, cash, front, status, ins, buf,
    resolvedFrontedZero_of_fields status front⟩

/-- Compiled buffer withdrawals derive both records, including signer membership. -/
theorem compiled_withdrawBuffer_ins_buf_laws
    (run : Core.VaultOps.handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .withdrawBuffer sg m1 m2 ∧ CoreBufLiveOpRecord .withdrawBuffer sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, auth, -, nonzero, authority, positive, funded, -, -, pre, result⟩ :=
    AbstractVaultSpecs.handleWithdrawBuffer_gen bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  have preRead : Market.readBytes (b.acct 1).data = Market.read b.sPre (b.dataPtr 1) := pre.stRead
  rw [← preRead] at nonzero authority funded
  have net : (acctMktBuffer m2).toNat + (byteArrayReadU64 ix 1).toNat = (acctMktBuffer (b.acct 1)).toNat := by
    have eqBuf := congrArg UInt64.toNat (congrArg Market.buffer read)
    rw [UInt64.toNat_sub_of_le _ _ funded] at eqBuf
    exact eqBuf ▸ Nat.sub_add_cancel (UInt64.le_iff_toNat_le.mp funded)
  exact vault_laws_of_records .withdrawBuffer pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩
    ⟨nonzero, (show acctMktBufferAuth (b.acct 1) = b.key 2 from authority) ▸ auth.signer,
      congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insurance) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, (byteArrayReadU64 ix 1).toNat,
      UInt64.lt_iff_toNat_lt.mp positive, net⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

/-- Compiled reward claims preserve every insurance and buffer field. -/
theorem compiled_claimReward_ins_buf_laws
    (run : Core.VaultOps.handleClaimReward ACC_MEM_LO
      (serializeTxWithCpi c metas sg ix pid hCpi) = .ok () post) :
    ∃ key m1 m2, c.accts key = some m1 ∧ (commitTx c metas sg post).accts key = some m2 ∧
      CoreLiveOpRecord .claimReward sg m1 m2 ∧ CoreBufLiveOpRecord .claimReward sg m1 m2 ∧
      MktInsStepLaw pid sg m1 m2 ∧ MktBufStepLaw pid sg m1 m2 ∧
      (ResolvedFrontedZero m1 → ResolvedFrontedZero m2) := by
  obtain ⟨b, -, -, -, -, -, -, -, -, pre, result, -⟩ :=
    AbstractVaultSpecs.handleClaimReward_complete bounds policy hNe22 run
  obtain ⟨m2, hm2, -, -, read⟩ := result.stateCommit
  exact vault_laws_of_records .claimReward pre.stPresent hm2
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.insFronted) read,
      Nat.le_of_eq (congrArg (UInt64.toNat ∘ Market.insurance) read).symm, congrArg Market.maxFrontBps read⟩
    ⟨congrArg Market.status read, congrArg (UInt64.toNat ∘ Market.buffer) read,
      congrArg (UInt64.toNat ∘ Market.insFronted) read, congrArg Market.maxFrontBps read⟩
    (congrArg Market.status read) (congrArg Market.insFronted read)

end Compiled

end Percolator.Verify.AbstractCoreLiveInsBuf
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreLiveInsBuf."
