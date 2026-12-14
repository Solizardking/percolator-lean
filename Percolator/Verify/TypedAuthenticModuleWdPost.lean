import Percolator.Verify.TypedAuthenticModuleWdExtract

/-!
Post-state & helper lemmas for `.committed`-mode `InsuranceModule.handleWithdraw`:
1. `poolWithdrawOp_kind`, `poolCashOff_kind`, `extSigner_pda`, `linked_ix_readU64_at1`.
2. `ten_slot_wd_mkt_spans`: derives the market-owner, core-key, and market-cash spans.
3. `wd_build_post`: constructs post-`Snapshot t`, `Good`, and `PoolNavEdgeFacts` for BOTH
   `pay > 0` and `pay = 0` withdrawals across both insurance (`isBuf = false`) and buffer
   (`isBuf = true`) pools.
-/
namespace Percolator.Verify.TypedAuthenticModuleWdPost

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.InsuranceModule Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCoreReplayPrims
open Percolator.Verify.TypedAuthenticModuleLayout Percolator.Verify.TypedAuthenticModulePoolHelpers
open Percolator.Verify.TypedCorePoolHistoryProjection Percolator.Verify.TypedAgavePoolTrace
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.TypedInsCoreLiveOpsLaw
open Percolator.Verify.TypedModuleMathAndIns Percolator.Verify.TypedBufferNavAndBounty
open Percolator.Verify.TypedBufferExitLiveness Percolator.Verify.TypedCoreLiveOpsDischarge
open Percolator.Verify.TypedCorePoolNavComplete

theorem poolWithdrawOp_kind (isBuf : Bool) :
    poolWithdrawOp (if isBuf then 1 else 0) =
      if isBuf then IxOp.withdrawBuffer else IxOp.withdrawInsurance := by
  cases isBuf
  · rfl
  · rfl

theorem poolCashOff_kind (isBuf : Bool) :
    poolCashOff (if isBuf then 1 else 0) = if isBuf then MktOff.buffer else MktOff.insurance := by
  cases isBuf
  · rfl
  · rfl

theorem extSigner_pda {w : TypedWorld} {t : Tracking w} (env : ModuleEnv w t) (isBuf : Bool) :
    ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas
      [if isBuf then t.bufPool else t.insPool] := fun x hx => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  cases isBuf
  · exact Or.inr ⟨env.insInbound, env.insOffCurve⟩
  · exact Or.inr ⟨env.bufInbound, env.bufOffCurve⟩

theorem linked_ix_readU64_at1 {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 9 ≤ ix.size) :
    (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).readU64
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1) = byteArrayReadU64 ix 1 := by
  have hB (j : Nat) (hj : j < 8) :
      (serializeLinkedCoreTx coreId c metas sg ix modId hCpi).mem
        (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + UInt64.ofNat j) =
        byteArrayRead ix (1 + j) := by
    have h1 := ChainLiveness.serializeTx_ix_readU8 c metas sg ix modId bounds (1 + j) (by omega)
    have hPtr : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + UInt64.ofNat (1 + j) =
        afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + UInt64.ofNat j := by
      rw [u64_add_assoc (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8)]
      congr 1
      apply UInt64.toNat_inj.mp
      have h1n : (1 : UInt64).toNat = 1 := rfl
      have hJ : (UInt64.ofNat j).toNat = j := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      rw [u64_add_toNat_noWrap (by omega), h1n, hJ, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [hPtr] at h1
    exact h1
  unfold byteArrayReadU64 byteArrayReadU32 SvmState.readU64 SvmState.readU32
  have h0 := hB 0 (by decide)
  have h1 := hB 1 (by decide)
  have h2 := hB 2 (by decide)
  have h3 := hB 3 (by decide)
  have h4 := hB 4 (by decide)
  have h5 := hB 5 (by decide)
  have h6 := hB 6 (by decide)
  have h7 := hB 7 (by decide)
  simp only [Nat.add_zero, show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at h0
  rw [show (UInt64.ofNat 1) = 1 from rfl] at h1
  rw [show (UInt64.ofNat 2) = 2 from rfl] at h2
  rw [show (UInt64.ofNat 3) = 3 from rfl] at h3
  rw [show (UInt64.ofNat 4) = 4 from rfl] at h4
  rw [show (UInt64.ofNat 5) = 5 from rfl] at h5
  rw [show (UInt64.ofNat 6) = 6 from rfl] at h6
  rw [show (UInt64.ofNat 7) = 7 from rfl] at h7
  have h41 : (1 + 4 + 1 : Nat) = 1 + 5 := rfl
  have h42 : (1 + 4 + 2 : Nat) = 1 + 6 := rfl
  have h43 : (1 + 4 + 3 : Nat) = 1 + 7 := rfl
  have hp5 : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + 4 + 1 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + 5 := by
    rw [u64_add_assoc]
    rfl
  have hp6 : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + 4 + 2 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + 6 := by
    rw [u64_add_assoc]
    rfl
  have hp7 : afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + 4 + 3 =
      afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8 + 1 + 7 := by
    rw [u64_add_assoc]
    rfl
  rw [h41, h42, h43, hp5, hp6, hp7, h0, h1, h2, h3, h4, h5, h6, h7]

theorem ten_slot_wd_mkt_spans {coreId modId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {kind : UInt8}
    (bounds : AgaveTxBounds c metas sg ix) (hLen : 10 ≤ metas.length)
    (hNd : ∀ j : Fin 10, ((txAccSpecs c metas sg)[j.val]'(txAccSpecs_length c metas sg ▸
      Nat.lt_of_lt_of_le j.isLt hLen)).isDup = false)
    (hSz4 : MktOff.size.toNat ≤ ((txAccSpecs c metas sg)[4]'(txAccSpecs_length c metas sg ▸ by omega)).dataLen.toNat) :
    let p (k : Nat) := accPtr ACC_MEM_LO (txAccSpecs c metas sg) k
    (STACK_MEM_HI.toNat ≤ (AccountView.ownerPtr (p 4)).toNat ∧ (AccountView.ownerPtr (p 4)).toNat + 32 ≤ 2 ^ 64) ∧
    (STACK_MEM_HI.toNat ≤ (AccountView.keyPtr (p 9)).toNat ∧ (AccountView.keyPtr (p 9)).toNat + 32 ≤ 2 ^ 64) ∧
    (STACK_MEM_HI.toNat ≤ (AccountView.dataPtr (p 4) + poolCashOff kind).toNat ∧
      (AccountView.dataPtr (p 4) + poolCashOff kind).toNat + 8 ≤ 2 ^ 64) := by
  intro p
  have hv := serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix modId hCpi bounds
  have hSL : 10 ≤ (txAccSpecs c metas sg).length := (txAccSpecs_length c metas sg).symm ▸ hLen
  have hSt : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hb4 := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 4 < 10) hSL) (hNd 4)
  have hb9 := nonDup_slot_bounds hv (Nat.lt_of_lt_of_le (by decide : 9 < 10) hSL) (hNd 9)
  dsimp only [p] at hb4 hb9 ⊢
  rw [hb4.2.2.1] at hb4
  rw [hb9.2.2.1] at hb9
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h8 : ABI.accKeyOffset.toNat = 8 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hFit := poolCashOff_fit kind
  have hO4 : (AccountView.ownerPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat + 40 := by
    rw [AccountView.ownerPtr, u64_add_toNat_noWrap (by omega), h40]
  have hK9 : (AccountView.keyPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 9).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8]
  have hD4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4)).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  have hC4 : (AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4) + poolCashOff kind).toNat =
      (accPtr ACC_MEM_LO (txAccSpecs c metas sg) 4).toNat + 88 + (poolCashOff kind).toNat := by
    rw [u64_add_toNat_noWrap (by omega), hD4]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Extended withdraw post-state facts: `PoolNavEdgeFacts` plus for insurance withdrawals
(`isBuf = false`), the exact live-cash ratio `I0 * S1 ≤ I1 * S0` and unchanged buffer state. -/
abbrev WdPostFacts {w : TypedWorld} {t : Tracking w} (isBuf : Bool) (s1 s2 : Snapshot t) : Prop :=
  PoolNavEdgeFacts t.cap s1.nav s2.nav ∧
    ((isBuf = false →
      (acctMktInsurance s1.nav.market).toNat * s2.nav.insuranceShares ≤
        (acctMktInsurance s2.nav.market).toNat * s1.nav.insuranceShares ∧
      s2.nav.buffer = s1.nav.buffer) ∧
     (isBuf = true →
      s2.nav.insurance = s1.nav.insurance ∧
      s2.nav.buffer.cumCharged = s1.nav.buffer.cumCharged ∧
      (∀ d1 d2, s1.chain.accts w.dexKey = some d1 → s2.chain.accts w.dexKey = some d2 →
        dexOf d2 = { dexOf d1 with
          totalBuffer := (dexOf d1).totalBuffer -
            ((mktOf s1.nav.market).buffer - (mktOf s2.nav.market).buffer),
          vaultBalance := (dexOf d1).vaultBalance -
            ((mktOf s1.nav.market).buffer - (mktOf s2.nav.market).buffer) }) ∧
      (∀ p1 p2, s1.chain.accts t.bufPool = some p1 → s2.chain.accts t.bufPool = some p2 →
        p2.data.size = p1.data.size ∧
        ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead p2.data d = byteArrayRead p1.data d) ∧
      (∀ v1 v2, s1.chain.accts w.vaultKey = some v1 → s2.chain.accts w.vaultKey = some v2 →
        v2.data.size = 165 → byteArrayReadU32 v2.data 109 = byteArrayReadU32 v1.data 109)))

theorem wd_build_post {w : TypedWorld} {t : Tracking w} {c' : Chain}
    {mPost : ChainAcct} {burn pay newTot : UInt64} (isBuf : Bool) (s1 : Snapshot t)
    (hGood : s1.nav.Good) (hDex : (mktOf s1.nav.market).dex = w.dexKey)
    (hMktPost : c'.accts t.key = some mPost)
    (hMOwn : mPost.owner = s1.nav.market.owner) (hMSz : mPost.data.size = s1.nav.market.data.size)
    (hMktEq : mktOf mPost =
      if isBuf then { mktOf s1.nav.market with buffer := (mktOf s1.nav.market).buffer - pay }
      else { mktOf s1.nav.market with insurance := (mktOf s1.nav.market).insurance - pay })
    (hPayLeCash : if isBuf then pay ≤ (mktOf s1.nav.market).buffer else pay ≤ (mktOf s1.nav.market).insurance)
    (hBurnLt : burn.toNat < if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares)
    (hNewTot : newTot.toNat = (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares) - burn.toNat)
    (hPayBound : pay.toNat ≤ (burn.toNat * (if isBuf then (acctMktBuffer s1.nav.market).toNat
      else (acctMktInsurance s1.nav.market).toNat)) /
      (if isBuf then s1.nav.buffer.totalShares else s1.nav.insuranceShares))
    (hInsPb : PoolBound t c' t.insPool 0 mPost (if isBuf then s1.nav.insuranceShares else newTot.toNat))
    (hBufPb : PoolBound t c' t.bufPool 1 mPost (if isBuf then newTot.toNat else s1.nav.buffer.totalShares))
    (hBufDex : isBuf = true → ∀ d1 d2, s1.chain.accts w.dexKey = some d1 → c'.accts w.dexKey = some d2 →
      dexOf d2 =
        { dexOf d1 with
          totalBuffer := (dexOf d1).totalBuffer - pay
          vaultBalance := (dexOf d1).vaultBalance - pay })
    (hBufFr : isBuf = true → ∀ p1 p2, s1.chain.accts t.bufPool = some p1 → c'.accts t.bufPool = some p2 →
      p2.data.size = p1.data.size ∧
      ∀ d < 168, d < 16 ∨ 24 ≤ d → byteArrayRead p2.data d = byteArrayRead p1.data d)
    (hVltNn : isBuf = true → ∀ v1 v2, s1.chain.accts w.vaultKey = some v1 → c'.accts w.vaultKey = some v2 →
      v2.data.size = 165 → byteArrayReadU32 v2.data 109 = byteArrayReadU32 v1.data 109) :
    ∃ s2 : Snapshot t, s2.chain = c' ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ WdPostFacts isBuf s1 s2 := by
  let insVal : UInt64 := if isBuf then (mktOf s1.nav.market).insurance
    else (mktOf s1.nav.market).insurance - pay
  let bufVal : UInt64 := if isBuf then (mktOf s1.nav.market).buffer - pay
    else (mktOf s1.nav.market).buffer
  have hMktEq' : mktOf mPost = { mktOf s1.nav.market with insurance := insVal, buffer := bufVal } := by
    cases isBuf
    · exact hMktEq
    · exact hMktEq
  obtain ⟨hLive2, hId2, hInsA2, hBufA2, hCap2, hDex2, hSt2, hFr2, hIns2, hBuf2⟩ :=
    mkt_post_bound_facts s1.bound.live s1.bound.marketId s1.bound.insuranceAuthority
      s1.bound.bufferAuthority s1.bound.cap hDex hMOwn hMSz hMktEq'
  have hZero2 : ResolvedFrontedZero mPost := fun hRes => by
    rw [hFr2]
    exact hGood.1 (hSt2.symm.trans hRes)
  cases isBuf with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hPayLeCash hBurnLt hNewTot hPayBound hInsPb hBufPb
    let nav2 : PoolNavState := ⟨mPost, newTot.toNat, s1.nav.buffer⟩
    have hCash2 : nav2.buffer.cash = (acctMktBuffer mPost).toNat :=
      s1.bound.cash.trans (congrArg UInt64.toNat hBuf2).symm
    let s2 : Snapshot t := ⟨c', nav2, ⟨hMktPost, hLive2, hId2, hInsA2, hBufA2, hCap2, hInsPb, hBufPb, hCash2⟩⟩
    have hInsSub : (acctMktInsurance mPost).toNat = (acctMktInsurance s1.nav.market).toNat - pay.toNat :=
      (congrArg UInt64.toNat hIns2).trans (UInt64.toNat_sub_of_le _ _ hPayLeCash)
    have hStep : InsPoolStep t.cap s1.nav.insurance s2.nav.insurance := by
      unfold PoolNavState.insurance
      dsimp only [s2, nav2]
      rw [hInsSub, hFr2, hSt2, hNewTot]
      exact .withdraw _ _ _ burn.toNat pay.toNat _ hBurnLt hPayBound
    have hRatio : (acctMktInsurance s1.nav.market).toNat * newTot.toNat ≤
        (acctMktInsurance mPost).toNat * s1.nav.insuranceShares := by
      rw [hInsSub, hNewTot]
      have hMul : pay.toNat * s1.nav.insuranceShares ≤
          burn.toNat * (acctMktInsurance s1.nav.market).toNat :=
        Nat.le_trans (Nat.mul_le_mul_right _ hPayBound) (Nat.div_mul_le_self _ _)
      have hDist1 : (acctMktInsurance s1.nav.market).toNat * (s1.nav.insuranceShares - burn.toNat) =
          (acctMktInsurance s1.nav.market).toNat * s1.nav.insuranceShares -
            (acctMktInsurance s1.nav.market).toNat * burn.toNat := Nat.mul_sub_left_distrib ..
      have hDist2 : ((acctMktInsurance s1.nav.market).toNat - pay.toNat) * s1.nav.insuranceShares =
          (acctMktInsurance s1.nav.market).toNat * s1.nav.insuranceShares -
            pay.toNat * s1.nav.insuranceShares := Nat.mul_sub_right_distrib ..
      rw [hDist1, hDist2, Nat.mul_comm (acctMktInsurance s1.nav.market).toNat burn.toNat]
      exact Nat.sub_le_sub_left hMul _
    refine ⟨s2, rfl, hDex2, ⟨hZero2, hCash2, by
        change 0 < newTot.toNat
        omega, hGood.2.2.2⟩,
      ⟨.single hStep, .refl _, fun _ => Nat.le_refl _, fun hLt => by
        rw [hFr2] at hLt
        omega⟩, ⟨fun _ => ⟨hRatio, rfl⟩, fun h => Bool.noConfusion h⟩⟩
  | true =>
    simp only [↓reduceIte] at hPayLeCash hBurnLt hNewTot hPayBound hInsPb hBufPb
    have hBufSub : (acctMktBuffer mPost).toNat = s1.nav.buffer.cash - pay.toNat :=
      (congrArg UInt64.toNat hBuf2).trans ((UInt64.toNat_sub_of_le _ _ hPayLeCash).trans (by
        rw [s1.bound.cash]
        rfl))
    have hPayLeC : pay.toNat ≤ s1.nav.buffer.cash := by
      rw [s1.bound.cash]
      exact UInt64.le_iff_toNat_le.mp hPayLeCash
    have hProp : pay.toNat * s1.nav.buffer.totalShares ≤ burn.toNat * s1.nav.buffer.cash := by
      rw [s1.bound.cash]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hPayBound) (Nat.div_mul_le_self _ _)
    let b2 : BufferState := ⟨s1.nav.buffer.cash - pay.toNat, newTot.toNat,
      s1.nav.buffer.cumIn, s1.nav.buffer.cumOut + pay.toNat, s1.nav.buffer.cumCharged⟩
    let nav2 : PoolNavState := ⟨mPost, s1.nav.insuranceShares, b2⟩
    let s2 : Snapshot t := ⟨c', nav2, ⟨hMktPost, hLive2, hId2, hInsA2, hBufA2, hCap2, hInsPb, hBufPb, hBufSub.symm⟩⟩
    have hInsEq : s2.nav.insurance = s1.nav.insurance := by
      unfold PoolNavState.insurance
      dsimp only [s2, nav2]
      rw [hIns2, hFr2, hSt2]
      rfl
    have hBufSt : BufferStep s1.nav.buffer b2 := by
      have hb : b2 = ⟨s1.nav.buffer.cash - pay.toNat, s1.nav.buffer.totalShares - burn.toNat,
          s1.nav.buffer.cumIn, s1.nav.buffer.cumOut + pay.toNat, s1.nav.buffer.cumCharged⟩ := by
        dsimp only [b2]
        rw [hNewTot]
      rw [hb]
      exact .withdraw burn.toNat pay.toNat (Nat.le_of_lt hBurnLt) hPayLeC hProp
    have hFair : s1.nav.buffer.cash * b2.totalShares ≤ b2.cash * s1.nav.buffer.totalShares := by
      dsimp only [b2]
      rw [hNewTot, Nat.mul_sub, Nat.sub_mul]
      have h1 : pay.toNat * s1.nav.buffer.totalShares ≤ s1.nav.buffer.cash * s1.nav.buffer.totalShares :=
        Nat.mul_le_mul_right _ hPayLeC
      have h2 : s1.nav.buffer.cash * burn.toNat = burn.toNat * s1.nav.buffer.cash := Nat.mul_comm _ _
      omega
    refine ⟨s2, rfl, hDex2, ⟨hZero2, hBufSub.symm, hGood.2.2.1, by
        change 0 < newTot.toNat
        omega⟩,
      ⟨hInsEq.symm ▸ .refl _, .step (.refl _) hBufSt, fun _ => hFair, fun hLt => by
        rw [hFr2] at hLt
        omega⟩, ⟨fun h => Bool.noConfusion h, fun _ => ⟨hInsEq, rfl, fun d1 d2 hD1 hD2 => by
          have hSubEq : (mktOf s1.nav.market).buffer - (mktOf mPost).buffer = pay := by
            rw [hMktEq]
            simp only [↓reduceIte]
            exact UInt64.toNat_inj.mp (by
              have hLeN := UInt64.le_iff_toNat_le.mp hPayLeCash
              rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
                rw [UInt64.toNat_sub_of_le _ _ hLeN]
                omega)), UInt64.toNat_sub_of_le _ _ hLeN]
              omega)
          change dexOf d2 =
            { dexOf d1 with
              totalBuffer := (dexOf d1).totalBuffer - ((mktOf s1.nav.market).buffer - (mktOf mPost).buffer)
              vaultBalance := (dexOf d1).vaultBalance - ((mktOf s1.nav.market).buffer - (mktOf mPost).buffer) }
          rw [hSubEq]
          exact hBufDex rfl d1 d2 hD1 hD2, hBufFr rfl, hVltNn rfl⟩⟩⟩

#print axioms poolWithdrawOp_kind
#print axioms poolCashOff_kind
#print axioms extSigner_pda
#print axioms linked_ix_readU64_at1
#print axioms ten_slot_wd_mkt_spans
#print axioms wd_build_post
end Percolator.Verify.TypedAuthenticModuleWdPost
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAuthenticModuleWdPost."
