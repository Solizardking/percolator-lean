import Percolator.Verify.TypedInsQueueNiOppWd
import Percolator.Verify.AbstractAuthenticModuleExec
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
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.AbstractAuthenticModulePoolNav Percolator.Verify.AbstractAuthenticModulePoolWorld
open Percolator.Verify.AbstractAuthenticModuleDepositExec Percolator.Verify.AbstractAuthenticModuleExec
open Percolator.Verify.AbstractAuthenticModulePoolHelpers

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

/-- Linked-Core (committed-mode CPI) compiled `InsuranceModule.dispatch` Op 2 withdrawal step
    evidence, deriving opposite-pool preservation and all economic postconditions directly from
    `authentic_linked_withdraw_step`. -/
structure LinkedInsWithdrawExec {w : TypedWorld} (t : Tracking w) (a b : Snapshot t) where
  metas : List TxAccMeta
  sg : List Pubkey
  ix : ByteArray
  hCpi : VerifyCpiHandler
  post : SvmState
  env : ModuleEnv w t
  hInv : w.Inv a.chain
  hDex : (mktOf a.nav.market).dex = w.dexKey
  bounds : AgaveTxBounds a.chain metas sg ix
  authentic : AuthenticCpi w hCpi
  hLen : 1 ≤ ix.size
  hOp : byteArrayRead ix 0 = 2
  hPool0 : metas.head?.map TxAccMeta.key = some t.insPool
  hRetain : ∀ p, a.chain.accts t.insPool = some p →
    (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat
  hDisp : InsuranceModule.dispatch ACC_MEM_LO
    (serializeLinkedCoreTx w.progId a.chain metas sg ix t.moduleId hCpi) = .ok () post
  commit : b.chain = commitTx a.chain metas sg post

/-- Derived opposite-pool market buffer preservation for a linked-Core insurance withdrawal. -/
theorem LinkedInsWithdrawExec.mktBufEq {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (e : LinkedInsWithdrawExec t a b) (good : a.nav.Good) :
    acctMktBuffer b.nav.market = acctMktBuffer a.nav.market := by
  obtain ⟨_, _, s2, hCh, _, _, _, hInsExtra⟩ :=
    authentic_linked_withdraw_step false a e.env e.hInv e.hDex good e.bounds e.authentic
      e.hLen e.hOp e.hPool0 e.hRetain e.hDisp
  have hChEq : b.chain = s2.chain := e.commit.trans hCh.symm
  have hMktEq : b.nav.market = s2.nav.market :=
    Option.some.inj (b.bound.market.symm.trans
      ((congrArg (fun c => c.accts t.key) hChEq).trans s2.bound.market))
  apply UInt64.toNat_inj.mp
  rw [hMktEq, ← s2.bound.cash, (hInsExtra.1 rfl).2, a.bound.cash]

/-- Pool-step, buffer preservation, NAV-goodness, and live-cash ratio preservation for a
linked-Core compiled `InsuranceModule.dispatch` Op 2 withdrawal. -/
theorem LinkedInsWithdrawExec.insStep_and_ratio {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (e : LinkedInsWithdrawExec t a b) (good : a.nav.Good)
    (counters : b.nav.buffer.cumIn = a.nav.buffer.cumIn ∧
      b.nav.buffer.cumOut = a.nav.buffer.cumOut ∧
      b.nav.buffer.cumCharged = a.nav.buffer.cumCharged) :
    b.nav.Good ∧
    b.nav.buffer = a.nav.buffer ∧
    InsPoolTrace t.cap a.nav.insurance b.nav.insurance ∧
    (acctMktInsurance a.nav.market).toNat * b.nav.insuranceShares ≤
      (acctMktInsurance b.nav.market).toNat * a.nav.insuranceShares := by
  obtain ⟨_, _, s2, hCh, _, hGood2, hEdge, hInsExtra⟩ :=
    authentic_linked_withdraw_step false a e.env e.hInv e.hDex good e.bounds e.authentic
      e.hLen e.hOp e.hPool0 e.hRetain e.hDisp
  obtain ⟨hRatio2, hBuf2⟩ := hInsExtra.1 rfl
  have hChEq : b.chain = s2.chain := e.commit.trans hCh.symm
  have hMktEq : b.nav.market = s2.nav.market :=
    Option.some.inj (b.bound.market.symm.trans
      ((congrArg (fun c => c.accts t.key) hChEq).trans s2.bound.market))
  have hInsShEq : b.nav.insuranceShares = s2.nav.insuranceShares := by
    obtain ⟨pB, hpB, _, _, _, _, _, _, hShB⟩ := b.bound.insurancePool
    obtain ⟨p2, hp2, _, _, _, _, _, _, hSh2⟩ := s2.bound.insurancePool
    have hpEq := Option.some.inj (hpB.symm.trans
      ((congrArg (fun c => c.accts t.insPool) hChEq).trans hp2))
    rw [← hShB, hpEq, hSh2]
  have hBufShEq : b.nav.buffer.totalShares = s2.nav.buffer.totalShares := by
    obtain ⟨pB, hpB, _, _, _, _, _, _, hShB⟩ := b.bound.bufferPool
    obtain ⟨p2, hp2, _, _, _, _, _, _, hSh2⟩ := s2.bound.bufferPool
    have hpEq := Option.some.inj (hpB.symm.trans
      ((congrArg (fun c => c.accts t.bufPool) hChEq).trans hp2))
    rw [← hShB, hpEq, hSh2]
  have hBufEq : b.nav.buffer = a.nav.buffer := by
    have hCashB : b.nav.buffer.cash = a.nav.buffer.cash := by
      rw [b.bound.cash, hMktEq, ← s2.bound.cash, hBuf2]
    have hShB : b.nav.buffer.totalShares = a.nav.buffer.totalShares := by
      rw [hBufShEq, hBuf2]
    cases hb : b.nav.buffer
    cases ha : a.nav.buffer
    simp_all only
  have hNavEq : b.nav = s2.nav := by
    have hBS2 : b.nav.buffer = s2.nav.buffer := hBufEq.trans hBuf2.symm
    cases hb : b.nav
    cases h2 : s2.nav
    simp_all only
  exact ⟨hNavEq ▸ hGood2, hBufEq, hNavEq ▸ hEdge.1, hNavEq ▸ hRatio2⟩

/-- Linked-Core (committed-mode CPI) compiled `InsuranceModule.dispatch` Op 2 buffer withdrawal
    evidence (`kind = 1`), deriving insurance preservation and buffer ratio from
    `authentic_linked_withdraw_step true`. -/
structure LinkedBufWithdrawExec {w : TypedWorld} (t : Tracking w) (a b : Snapshot t) where
  metas : List TxAccMeta
  sg : List Pubkey
  ix : ByteArray
  hCpi : VerifyCpiHandler
  post : SvmState
  env : ModuleEnv w t
  hInv : w.Inv a.chain
  hDex : (mktOf a.nav.market).dex = w.dexKey
  bounds : AgaveTxBounds a.chain metas sg ix
  authentic : AuthenticCpi w hCpi
  hLen : 1 ≤ ix.size
  hOp : byteArrayRead ix 0 = 2
  hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool
  hRetain : ∀ p, a.chain.accts t.bufPool = some p →
    (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat
  hDisp : InsuranceModule.dispatch ACC_MEM_LO
    (serializeLinkedCoreTx w.progId a.chain metas sg ix t.moduleId hCpi) = .ok () post
  commit : b.chain = commitTx a.chain metas sg post
  hChg : b.nav.buffer.cumCharged = a.nav.buffer.cumCharged

theorem LinkedBufWithdrawExec.bufStep_and_ratio {w : TypedWorld} {t : Tracking w} {a b : Snapshot t}
    (e : LinkedBufWithdrawExec t a b) (good : a.nav.Good) :
    b.nav.Good ∧ b.nav.insurance = a.nav.insurance ∧
    a.nav.buffer.cash * b.nav.buffer.totalShares ≤ b.nav.buffer.cash * a.nav.buffer.totalShares := by
  obtain ⟨_, _, s2, hCh, _, hGood2, hEdge, hExtra⟩ :=
    authentic_linked_withdraw_step true a e.env e.hInv e.hDex good e.bounds e.authentic
      e.hLen e.hOp e.hPool0 e.hRetain e.hDisp
  obtain ⟨hIns2, hChg2, _, _⟩ := hExtra.2 rfl
  have hChEq : b.chain = s2.chain := e.commit.trans hCh.symm
  have hMktEq : b.nav.market = s2.nav.market :=
    Option.some.inj (b.bound.market.symm.trans ((congrArg (fun c => c.accts t.key) hChEq).trans s2.bound.market))
  have hInsShEq : b.nav.insuranceShares = s2.nav.insuranceShares := by
    obtain ⟨pB, hpB, _, _, _, _, _, _, hShB⟩ := b.bound.insurancePool
    obtain ⟨p2, hp2, _, _, _, _, _, _, hSh2⟩ := s2.bound.insurancePool
    rw [← hShB, Option.some.inj (hpB.symm.trans ((congrArg (fun c => c.accts t.insPool) hChEq).trans hp2)), hSh2]
  have hBufShEq : b.nav.buffer.totalShares = s2.nav.buffer.totalShares := by
    obtain ⟨pB, hpB, _, _, _, _, _, _, hShB⟩ := b.bound.bufferPool
    obtain ⟨p2, hp2, _, _, _, _, _, _, hSh2⟩ := s2.bound.bufferPool
    rw [← hShB, Option.some.inj (hpB.symm.trans ((congrArg (fun c => c.accts t.bufPool) hChEq).trans hp2)), hSh2]
  have hCashEq : b.nav.buffer.cash = s2.nav.buffer.cash := by rw [b.bound.cash, hMktEq, ← s2.bound.cash]
  have hInsEq : b.nav.insurance = a.nav.insurance := by
    unfold PoolNavState.insurance
    rw [hMktEq, hInsShEq]
    exact hIns2
  exact ⟨⟨hMktEq ▸ hGood2.1, b.bound.cash, hInsShEq ▸ hGood2.2.2.1, hBufShEq ▸ hGood2.2.2.2⟩,
    hInsEq, hCashEq ▸ hBufShEq ▸ hEdge.2.2.1 hChg2⟩

#print axioms insLiquidity_derives_mktBufEq
#print axioms bufLiquidity_derives_mktInsEq
#print axioms LinkedInsWithdrawExec.mktBufEq
#print axioms LinkedInsWithdrawExec.insStep_and_ratio
#print axioms LinkedBufWithdrawExec.bufStep_and_ratio

end Percolator.Verify.TypedInsQueueNiOpp

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsQueueNiOpp."
