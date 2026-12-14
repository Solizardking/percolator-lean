import Percolator.Verify.TypedInsQueueNiOppWd
import LeanSVM.Verify.Hygiene

/-!
# Derived Opposite-Pool Market Preservation for `InsuranceExecution` & `BufferExecution`

Completes Fix 3: derives `acctMktBuffer b.nav.market = acctMktBuffer a.nav.market`
on compiled insurance liquidity steps and `(acctMktInsurance, acctMktInsFronted,
acctMktStatus)` preservation on compiled buffer liquidity steps directly from
`AuthenticCpi`, `AgaveTxBounds`, and `commitTx`.
-/

namespace Percolator.Verify.TypedInsQueueNiOpp

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame Percolator Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedInsQueueNiOppDep Percolator.Verify.TypedInsQueueNiOppWd

private theorem commit_mkt_byte_eq {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} {v : InsLiquidityAccounts}
    (bounds : AgaveTxBounds a.chain metas sg ix)
    (commit : b.chain = commitTx a.chain metas sg post)
    (h4 : 4 < metas.length)
    (hNd4 : ((txAccSpecs a.chain metas sg)[4]'(by rw [txAccSpecs_length]
                                                  exact h4)).isDup = false)
    (hSlot4 : v.market = accPtr ACC_MEM_LO (txAccSpecs a.chain metas sg) 4)
    (hKey4 : accKey (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) v.market = t.key)
    {bOff : Nat} (hbFit : bOff < MktOff.size.toNat)
    (hByte : post.mem (v.market.dataPtr + UInt64.ofNat bOff) =
      (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi).mem
        (v.market.dataPtr + UInt64.ofNat bOff)) :
    byteArrayRead b.nav.market.data bOff = byteArrayRead a.nav.market.data bOff := by
  have hMkt4 : (metas[4]'h4).key = t.key := by
    have hv := serializeTxWithCpi_valid_input_of_bounds a.chain metas sg ix t.moduleId hCpi bounds
    have hs := hv.slotsValid 4 (by rw [txAccSpecs_length]
                                   exact h4)
    simp only [ValidAccSlot, hNd4, Bool.false_eq_true, ↓reduceIte] at hs
    have hK := hs.2.2.2.2.1
    rw [← hSlot4] at hK
    have hFld := (txAccSpecs_nonDup_fields a.chain metas sg h4 hNd4).1
    exact hFld.symm.trans (hK.symm.trans hKey4)
  cases hWrt : metaIsWritable metas t.key with
  | false =>
    have hEq := (congrArg (fun c => c.accts t.key) commit).trans
      (commitTx_readOnly_eq a.chain metas sg post hWrt)
    have hM := Option.some.inj (b.bound.market.symm.trans (hEq.trans a.bound.market))
    rw [hM]
  | true =>
    have hSzB : b.nav.market.data.size = MktOff.size.toNat := b.bound.live.2.1
    have hSzA : a.nav.market.data.size = MktOff.size.toNat := a.bound.live.2.1
    have hPost := commitTx_slot_readU8 a.chain metas sg post h4 hMkt4 hNd4 hWrt
      (commit ▸ b.bound.market) bOff (by omega)
    have hPre := serializeTx_slot_readU8 a.chain metas sg ix t.moduleId bounds h4 hNd4 bOff
      (by rw [hMkt4, AgaveAuto.acctOrEmpty_eq_of_lookup a.bound.market]
          omega)
    rw [hMkt4, AgaveAuto.acctOrEmpty_eq_of_lookup a.bound.market] at hPre
    rw [hSlot4] at hByte
    exact hPost.trans (hByte.trans hPre)

private theorem byteArrayReadU64_eq_of_bytes {d1 d2 : ByteArray} {off : Nat}
    (h : ∀ k < 8, byteArrayRead d1 (off + k) = byteArrayRead d2 (off + k)) :
    byteArrayReadU64 d1 off = byteArrayReadU64 d2 off := by
  unfold byteArrayReadU64 byteArrayReadU32
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 6 (by decide)
  have h7 := h 7 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Derived opposite-pool market buffer preservation for any compiled `InsuranceExecution`. -/
theorem insLiquidity_derives_mktBufEq {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (bounds : AgaveTxBounds a.chain metas sg ix) (authentic : AuthenticCpi w hCpi)
    (commit : b.chain = commitTx a.chain metas sg post)
    (execution : InsuranceExecution w.progId t.insPool t.key t.cap
      (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post
      a.nav.insurance b.nav.insurance) :
    acctMktBuffer b.nav.market = acctMktBuffer a.nav.market := by
  unfold acctMktBuffer
  apply byteArrayReadU64_eq_of_bytes
  intro k hk
  have hBufFit : MktOff.buffer.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hDisjIB : MktOff.insurance.toNat + 8 ≤ MktOff.buffer.toNat := by decide
  have hbFit : MktOff.buffer.toNat + k < MktOff.size.toNat := by omega
  have hbDisj : MktOff.buffer.toNat + k < MktOff.insurance.toNat ∨
      MktOff.insurance.toNat + 8 ≤ MktOff.buffer.toNat + k := Or.inr (by omega)
  generalize hI0 : a.nav.insurance = i0 at execution
  generalize hI1 : b.nav.insurance = i1 at execution
  cases execution with
  | modDeposit hIn _ _ _ hKind hRun hParse _ hCore hMkt _ _ _ =>
    subst hIn
    obtain ⟨h4, hNd4, hSlot4, hByte⟩ :=
      handleDeposit_opp_byte (isBuf := false) bounds authentic hKind hRun hParse hCore hbFit hbDisj
    exact commit_mkt_byte_eq bounds commit h4 hNd4 hSlot4 hMkt hbFit hByte
  | modWithdraw hIn _ _ _ hKind hRun hParse _ hCore hMkt _ hLen _ _ _ _ _ _ =>
    subst hIn
    obtain ⟨h4, hNd4, hSlot4, hByte⟩ :=
      handleWithdraw_opp_byte (isBuf := false) bounds authentic hKind hRun hParse hCore hLen hbFit
        hbDisj
    exact commit_mkt_byte_eq bounds commit h4 hNd4 hSlot4 hMkt hbFit hByte

/-- Derived opposite-pool market insurance/fronting/status preservation for any
compiled `BufferExecution`. -/
theorem bufLiquidity_derives_mktInsEq {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (bounds : AgaveTxBounds a.chain metas sg ix) (authentic : AuthenticCpi w hCpi)
    (commit : b.chain = commitTx a.chain metas sg post)
    (execution : BufferExecution w.progId t.bufPool t.key
      (serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi) post
      a.nav.buffer b.nav.buffer) :
    acctMktInsurance b.nav.market = acctMktInsurance a.nav.market ∧
      acctMktInsFronted b.nav.market = acctMktInsFronted a.nav.market ∧
      acctMktStatus b.nav.market = acctMktStatus a.nav.market := by
  have byOff (bOff : Nat) (hbFit : bOff < MktOff.size.toNat)
      (hbDisj : bOff < MktOff.buffer.toNat ∨ MktOff.buffer.toNat + 8 ≤ bOff) :
      byteArrayRead b.nav.market.data bOff = byteArrayRead a.nav.market.data bOff := by
    generalize hB0 : a.nav.buffer = b0 at execution
    generalize hB1 : b.nav.buffer = b1 at execution
    cases execution with
    | modDeposit hIn _ _ _ hKind hRun hParse _ hCore hMkt _ _ _ _ _ _ _ =>
      subst hIn
      obtain ⟨h4, hNd4, hSlot4, hByte⟩ :=
        handleDeposit_opp_byte (isBuf := true) bounds authentic hKind hRun hParse hCore hbFit hbDisj
      exact commit_mkt_byte_eq bounds commit h4 hNd4 hSlot4 hMkt hbFit hByte
    | modWithdraw hIn _ _ _ hKind hRun hParse _ hCore hMkt _ hLen _ _ _ _ _ _ _ _ _ =>
      subst hIn
      obtain ⟨h4, hNd4, hSlot4, hByte⟩ :=
        handleWithdraw_opp_byte (isBuf := true) bounds authentic hKind hRun hParse hCore hLen hbFit
          hbDisj
      exact commit_mkt_byte_eq bounds commit h4 hNd4 hSlot4 hMkt hbFit hByte
  have hInsFit : MktOff.insurance.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hInsDisj : MktOff.insurance.toNat + 8 ≤ MktOff.buffer.toNat := by decide
  have hFrFit : MktOff.insFronted.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hFrDisj : MktOff.insFronted.toNat + 8 ≤ MktOff.buffer.toNat := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold acctMktInsurance
    exact byteArrayReadU64_eq_of_bytes fun k hk => byOff (MktOff.insurance.toNat + k)
      (by omega) (Or.inl (by omega))
  · unfold acctMktInsFronted
    exact byteArrayReadU64_eq_of_bytes fun k hk => byOff (MktOff.insFronted.toNat + k)
      (by omega) (Or.inl (by omega))
  · exact byOff MktOff.status.toNat (by decide) (by decide)

/-- Linked-Core (committed-mode CPI) compiled insurance withdrawal step evidence, deriving
    opposite-pool market buffer preservation directly from `handleWithdraw_opp_byte`. -/
structure LinkedInsWithdrawExec {w : TypedWorld} (t : Tracking w) (a b : Snapshot t) where
  metas : List TxAccMeta
  sg : List Pubkey
  ix : ByteArray
  hCpi : VerifyCpiHandler
  post : SvmState
  v : InsLiquidityAccounts
  burn : Nat
  pay : Nat
  bounds : AgaveTxBounds a.chain metas sg ix
  authentic : AuthenticCpi w hCpi
  commit : b.chain = commitTx a.chain metas sg post
  hKind : peekPoolKind ACC_MEM_LO
    { serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi with
      linkedCalleeProgs := [pubkeyToBytes w.progId] } =
    .ok 0 { serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi with
      linkedCalleeProgs := [pubkeyToBytes w.progId] }
  hRun : handleWithdraw ACC_MEM_LO
    { serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi with
      linkedCalleeProgs := [pubkeyToBytes w.progId] } = .ok () post
  hParse : v.Parsed ACC_MEM_LO
    { serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi with
      linkedCalleeProgs := [pubkeyToBytes w.progId] }
  hCore : accKey { serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi with
      linkedCalleeProgs := [pubkeyToBytes w.progId] } v.core = w.progId
  hMkt : accKey { serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi with
      linkedCalleeProgs := [pubkeyToBytes w.progId] } v.market = t.key
  hMktLen : MktOff.size.toNat ≤
    ({ serializeTxWithCpi a.chain metas sg ix t.moduleId hCpi with
      linkedCalleeProgs := [pubkeyToBytes w.progId] }.readU64
      (v.market + ABI.accDataLenOffset)).toNat
  hBurnLt : burn < a.nav.insuranceShares
  hPayLe : pay ≤ burn * (acctMktInsurance a.nav.market).toNat / a.nav.insuranceShares
  hCashPost : (acctMktInsurance b.nav.market).toNat = (acctMktInsurance a.nav.market).toNat - pay
  hFrontPost : acctMktInsFronted b.nav.market = acctMktInsFronted a.nav.market
  hStatusPost : acctMktStatus b.nav.market = acctMktStatus a.nav.market
  hSharesPost : b.nav.insuranceShares = a.nav.insuranceShares - burn
  bufRO : ∀ m ∈ metas, m.isWritable = true → m.key ≠ t.bufPool

/-- Derived opposite-pool market buffer preservation for a linked-Core insurance withdrawal. -/
theorem LinkedInsWithdrawExec.mktBufEq {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (e : LinkedInsWithdrawExec t a b) :
    acctMktBuffer b.nav.market = acctMktBuffer a.nav.market := by
  unfold acctMktBuffer
  apply byteArrayReadU64_eq_of_bytes
  intro k hk
  have hBufFit : MktOff.buffer.toNat + 8 ≤ MktOff.size.toNat := by decide
  have hDisjIB : MktOff.insurance.toNat + 8 ≤ MktOff.buffer.toNat := by decide
  have hbFit : MktOff.buffer.toNat + k < MktOff.size.toNat := by omega
  have hbDisj : MktOff.buffer.toNat + k < MktOff.insurance.toNat ∨
      MktOff.insurance.toNat + 8 ≤ MktOff.buffer.toNat + k := Or.inr (by omega)
  obtain ⟨h4, hNd4, hSlot4, hByte⟩ :=
    handleWithdraw_opp_byte (isBuf := false) e.bounds e.authentic e.hKind e.hRun e.hParse e.hCore
      e.hMktLen hbFit hbDisj
  exact commit_mkt_byte_eq (hCpi := e.hCpi) e.bounds e.commit h4 hNd4 hSlot4 e.hMkt hbFit hByte

/-- Pool-step, NAV-goodness, and live-cash ratio preservation for a linked-Core withdrawal. -/
theorem LinkedInsWithdrawExec.insStep_and_ratio {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (e : LinkedInsWithdrawExec t a b) (good : a.nav.Good) (hBufEq : b.nav.buffer = a.nav.buffer) :
    b.nav.Good ∧
    InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧
    (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
      (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares := by
  have hGoodB : b.nav.Good :=
    ⟨fun hR => e.hFrontPost ▸ good.1 (e.hStatusPost ▸ hR), b.bound.cash,
      by have := e.hBurnLt
         have := e.hSharesPost
         omega,
      hBufEq ▸ good.2.2.2⟩
  have hStep : InsPoolStep t.cap a.nav.insurance b.nav.insurance := by
    unfold PoolNavState.insurance
    rw [e.hCashPost, e.hFrontPost, e.hSharesPost, e.hStatusPost]
    exact .withdraw _ _ _ e.burn e.pay _ e.hBurnLt e.hPayLe
  have hRatio : (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
      (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares := by
    rw [e.hCashPost, e.hSharesPost]
    have hMul : e.pay * a.nav.insuranceShares ≤
        e.burn * (acctMktInsurance a.nav.market).toNat :=
      Nat.le_trans (Nat.mul_le_mul_right _ e.hPayLe) (Nat.div_mul_le_self _ _)
    have hDist1 : (acctMktInsurance a.nav.market).toNat * (a.nav.insuranceShares - e.burn) =
        (acctMktInsurance a.nav.market).toNat * a.nav.insuranceShares -
          (acctMktInsurance a.nav.market).toNat * e.burn := Nat.mul_sub_left_distrib ..
    have hDist2 : ((acctMktInsurance a.nav.market).toNat - e.pay) * a.nav.insuranceShares =
        (acctMktInsurance a.nav.market).toNat * a.nav.insuranceShares -
          e.pay * a.nav.insuranceShares := Nat.mul_sub_right_distrib ..
    rw [hDist1, hDist2, Nat.mul_comm (acctMktInsurance a.nav.market).toNat e.burn]
    exact Nat.sub_le_sub_left hMul _
  exact ⟨hGoodB, .single hStep, hRatio⟩

#print axioms insLiquidity_derives_mktBufEq
#print axioms bufLiquidity_derives_mktInsEq
#print axioms LinkedInsWithdrawExec.mktBufEq
#print axioms LinkedInsWithdrawExec.insStep_and_ratio

end Percolator.Verify.TypedInsQueueNiOpp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiOpp."
