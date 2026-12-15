/-
  Percolator.Verify.AbstractCompLpOps
  Pillar 3 (M9) Compiled Companion Refinement for `InsuranceLp` & `BufferLp` into `AbstractWorld`.

  Defines `AbstractLpOp` and `AbstractLpStep` covering compiled `InsuranceLp` (`kind = 0`) and
  `BufferLp` (`kind = 1`) queue/request, cancel, deposit, withdraw, and donate transitions
  (including post-`ResolveMarket` `status = 2` delayed exit requests for `#174`), and proves
  `compiled_compLp_refines : RefinesStep (AbsRel coreProgId) CompiledCompLpStep AbstractLpStep`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCorePoolOps
import Percolator.Verify.TypedShareLedgerOps
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompLpOps

open LeanSVM LeanSVM.Verify Percolator Percolator.InsuranceModule Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerOps
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCorePoolBridge Percolator.Verify.AbstractCorePoolOps

/-! ## 1. Abstract Companion LP Operations & Step Relation -/

/-- Companion LP pool flavor (`0 = InsuranceLp`, `1 = BufferLp`). -/
inductive LpPoolKind where
  | insurance | buffer
  deriving DecidableEq
/-- Wire kind byte passed to `InsuranceModule` handlers (`0` insurance, `1` buffer). -/
def LpPoolKind.code : LpPoolKind → UInt8
  | .insurance => 0
  | .buffer => 1
/-- Layer-2 companion LP operations covering both `InsuranceLp` and `BufferLp`. -/
inductive AbstractLpOp where
  | requestWithdraw (kind : LpPoolKind) (poolKey recKey : Pubkey) (reqShares curShares delaySlots : Nat)
  | cancelWithdraw (recKey : Pubkey)
  | deposit (kind : LpPoolKind) (dexKey mktKey srcKey vaultKey : Pubkey) (amount : UInt64)
  | withdraw (kind : LpPoolKind) (dexKey mktKey destKey vaultKey : Pubkey)
      (amount : UInt64) (burnShares curShares : Nat)
  | donate (kind : LpPoolKind) (dexKey mktKey srcKey vaultKey : Pubkey) (amount : UInt64)
/-- Exact typed state transition over `AbstractWorld` for each `AbstractLpOp`.
    Companion-only queue/request/cancel transitions leave `AbstractWorld` unchanged (`w' = w`)
    and allow post-`ResolveMarket` (`status = 2`) delayed exit requests. -/
def AbstractLpOpStep : AbstractLpOp → AbstractWorld → AbstractWorld → Prop
  | .requestWithdraw _ _ _ reqShares curShares delaySlots, w, w' =>
    reqShares ≤ curShares ∧ 0 < delaySlots ∧ w' = w
  | .cancelWithdraw _, w, w' => w' = w
  | .deposit .insurance d m s v a, w, w' => AbstractPoolOpStep (.depositInsurance d m s v a) w w'
  | .deposit .buffer d m s v a, w, w' => AbstractPoolOpStep (.depositBuffer d m s v a) w w'
  | .withdraw .insurance d m dst v a bS cS, w, w' =>
    bS ≤ cS ∧ AbstractPoolOpStep (.withdrawInsurance d m dst v a) w w'
  | .withdraw .buffer d m dst v a bS cS, w, w' =>
    bS ≤ cS ∧ AbstractPoolOpStep (.withdrawBuffer d m dst v a) w w'
  | .donate .insurance d m s v a, w, w' => AbstractPoolOpStep (.depositInsurance d m s v a) w w'
  | .donate .buffer d m s v a, w, w' => AbstractPoolOpStep (.depositBuffer d m s v a) w w'
/-- Inductive Layer-2 step relation for compiled `InsuranceLp` & `BufferLp` companion ops. -/
inductive AbstractLpStep : AbstractWorld → AbstractWorld → Prop where
  | mk (op : AbstractLpOp) {w w' : AbstractWorld} (step : AbstractLpOpStep op w w') : AbstractLpStep w w'

/-! ## 2. Companion-Only Account-Isolation Frame Lemma -/

/-- Any single-account write to a companion-owned account (`compProgId ≠ coreProgId`,
    `compProgId ≠ splTokenProgId`) preserves `AbsRel coreProgId` identically (`w' = w`):
    it NEVER modifies Core's `Dex`/`Market`/`Portfolio` accounts or any SPL vault balance. -/
theorem absRel_of_comp_only_frame {coreProgId compProgId rec : Pubkey}
    {c c' : AccountDb} {w : AbstractWorld} {a a' : ChainAcct}
    (hR : AbsRel coreProgId c w) (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
    (hSlot : c'.slot = c.slot) (hOld : c.accts rec = some a) (hNew : c'.accts rec = some a')
    (hOwn : a.owner = compProgId) (hOwn' : a'.owner = compProgId)
    (hFrame : AgaveAuto.AccountFrame c c' (fun k => k = rec)) : AbsRel coreProgId c' w := by
  have hClean (k : Pubkey) (hk : k ≠ rec) :
      (∀ x, c.accts k = some x → ∃ x', c'.accts k = some x' ∧ x'.owner = x.owner ∧ x'.data = x.data) ∧
      (c.accts k = none → ∀ x', c'.accts k = some x' → x'.data.size = 0) :=
    ⟨fun x hx => let ⟨x', hx', hO, hD, _⟩ := hFrame.present k x hk hx
                 ⟨x', hx', hO, hD⟩,
     fun hN x' hx' => (hFrame.absent k hk hN x' hx').2⟩
  refine ⟨hR.slotEq.trans (congrArg UInt64.toNat hSlot.symm), ?_, ?_, ?_, ?_⟩
  · intro k d
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.dexRel k d).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeCore (hOwn.symm.trans h.1.1)) (fun h => hNeCore (hOwn'.symm.trans h.1.1))
    · exact dex_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 d
  · intro k m
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.mktRel k m).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeCore (hOwn.symm.trans h.1.1)) (fun h => hNeCore (hOwn'.symm.trans h.1.1))
    · exact mkt_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 m
  · intro k p
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.pflRel k p).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeCore (hOwn.symm.trans h.1.1)) (fun h => hNeCore (hOwn'.symm.trans h.1.1))
    · exact pfl_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 p
  · intro k bal
    by_cases hEq : k = rec
    · subst hEq
      exact (hR.splRel k bal).trans <| acct_disjoint_at hOld hNew
        (fun h => hNeSpl (hOwn.symm.trans h.1.1)) (fun h => hNeSpl (hOwn'.symm.trans h.1.1))
    · exact spl_unchanged_at hR (hClean k hEq).1 (hClean k hEq).2 bal

/-! ## 3. Compiled Companion Handler Refinement Theorems -/

/-- **Op 4 Refinement (`RequestWithdraw`)**: compiled `InsuranceModule.handleRequestWithdrawK`
    for both `InsuranceLp` (`kind = 0`) and `BufferLp` (`kind = 1`) refines
    `AbstractLpOp.requestWithdraw` under `AbsRel coreProgId`, including post-`ResolveMarket`
    (`status = 2`) delayed exit requests. -/
theorem compiled_lp_requestWithdraw_refines {coreProgId compProgId : Pubkey}
    {c : AccountDb} {w : AbstractWorld} {kind : LpPoolKind}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {hCpi : VerifyCpiHandler} {post : SvmState} (hR : AbsRel coreProgId c w)
    (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : InsuranceModule.handleRequestWithdrawK kind.code ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨rec, a, a', hOld, hNew, hOwn, _, _, hOwnEq, _, _, _, _, hPendLe, hDelay, hFrame, _, _⟩ :=
    ins_request_commit_effect hB hRun
  have hR' := absRel_of_comp_only_frame (c' := commitTx c metas signers post)
    hR hNeCore hNeSpl rfl hOld hNew hOwn (hOwnEq.trans hOwn) hFrame
  let poolKey := byteArrayReadPubkey a.data InsRecOff.pool.toNat
  let reqSh := (byteArrayReadU64 a'.data InsRecOff.pendingWithdrawShares.toNat).toNat
  let curSh := (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat
  exact ⟨w, hR', .mk (.requestWithdraw kind poolKey rec reqSh curSh (insDelayOf c poolKey)) ⟨hPendLe, hDelay, rfl⟩⟩

/-- **Op 5 Refinement (`CancelWithdraw`)**: compiled `InsuranceModule.handleCancelWithdraw`
    refines `AbstractLpOp.cancelWithdraw` under `AbsRel coreProgId`. -/
theorem compiled_lp_cancelWithdraw_refines {coreProgId compProgId : Pubkey}
    {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState} (hR : AbsRel coreProgId c w)
    (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
    (hB : AgaveTxBounds c metas signers ix)
    (hRun : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨rec, a, a', hOld, hNew, hOwn, _, _, hOwnEq, _, _, _, _, _, hFrame, _⟩ :=
    ins_cancel_commit_effect hB hRun
  have hR' := absRel_of_comp_only_frame (c' := commitTx c metas signers post)
    hR hNeCore hNeSpl rfl hOld hNew hOwn (hOwnEq.trans hOwn) hFrame
  exact ⟨w, hR', .mk (.cancelWithdraw rec) rfl⟩

private theorem liftVaultSpl {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    (hR : AbsRel progId c w) (hV : DexHasVaultSpl progId c) :
    ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal := fun k d hd => by
  obtain ⟨a, ha, hIs, rfl⟩ := (hR.dexRel k d).mp hd
  obtain ⟨vA, hvLk, hvSpl⟩ := hV k a ha hIs
  exact ⟨vA.splAmount.toNat, (hR.splRel _ _).mpr ⟨vA, hvLk, hvSpl, rfl⟩⟩

/-- Compiled `DepositInsurance` (Core Op 8 CPI) refines `AbstractLpOp.deposit/donate .insurance`. -/
theorem compiled_lp_depositIns_refines {coreProgId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (isDonate : Bool) (hR : AbsRel coreProgId c w) (hV : DexHasVaultSpl coreProgId c)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave coreProgId hCpi)
    (hNe22 : coreProgId ≠ splToken2022ProgId)
    (hRun : handleDepositInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨b, auth, hPos, hLink, hSt, _, hPre, hPost, hInsNW⟩ :=
    handleDepositInsurance_gen_noWrap hB hPol hNe22 hRun
  obtain ⟨vBal, sBal', hR', hD, hM, hV', hDV, hNe, hVNW, hSrc, hCon⟩ :=
    market_deposit_commit hR b (liftVaultSpl hR hV) auth hPre hPost rfl rfl
  have hStep : AbstractPoolOpStep
      (.depositInsurance (b.key 0) (b.key 1) (b.key 3) (b.key 5) (byteArrayReadU64 ix 1)) w _ :=
    ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, sBal', hD, hM, hV',
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe,
      hSt.imp (fun h => (congrArg Market.status hPre.stRead).trans h)
        (fun h => (congrArg Market.status hPre.stRead).trans h),
      UInt64.lt_iff_toNat_lt.mp hPos, hInsNW, hVNW, hSrc, hCon, rfl⟩
  cases isDonate with
  | false => exact ⟨_, hR', .mk (.deposit .insurance (b.key 0) (b.key 1) (b.key 3) (b.key 5) _) hStep⟩
  | true => exact ⟨_, hR', .mk (.donate .insurance (b.key 0) (b.key 1) (b.key 3) (b.key 5) _) hStep⟩

/-- Compiled `DepositBuffer` (Core Op 24 CPI) refines `AbstractLpOp.deposit/donate .buffer`. -/
theorem compiled_lp_depositBuf_refines {coreProgId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} (isDonate : Bool) (hR : AbsRel coreProgId c w) (hV : DexHasVaultSpl coreProgId c)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave coreProgId hCpi)
    (hNe22 : coreProgId ≠ splToken2022ProgId)
    (hRun : handleDepositBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨b, auth, hPos, hLink, hSt, _, hPre, hPost, hBufNW⟩ :=
    handleDepositBuffer_gen_noWrap hB hPol hNe22 hRun
  obtain ⟨vBal, sBal', hR', hD, hM, hV', hDV, hNe, hVNW, hSrc, hCon⟩ :=
    market_deposit_commit hR b (liftVaultSpl hR hV) auth hPre hPost rfl rfl
  have hStep : AbstractPoolOpStep
      (.depositBuffer (b.key 0) (b.key 1) (b.key 3) (b.key 5) (byteArrayReadU64 ix 1)) w _ :=
    ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, sBal', hD, hM, hV',
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe,
      hSt.imp (fun h => (congrArg Market.status hPre.stRead).trans h)
        (fun h => (congrArg Market.status hPre.stRead).trans h),
      UInt64.lt_iff_toNat_lt.mp hPos, hBufNW, hVNW, hSrc, hCon, rfl⟩
  cases isDonate with
  | false => exact ⟨_, hR', .mk (.deposit .buffer (b.key 0) (b.key 1) (b.key 3) (b.key 5) _) hStep⟩
  | true => exact ⟨_, hR', .mk (.donate .buffer (b.key 0) (b.key 1) (b.key 3) (b.key 5) _) hStep⟩

/-- Compiled `WithdrawInsurance` (Core Op 9 CPI) refines `AbstractLpOp.withdraw .insurance`. -/
theorem compiled_lp_withdrawIns_refines {coreProgId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} {burnShares curShares : Nat} (hBurn : burnShares ≤ curShares)
    (hR : AbsRel coreProgId c w) (hV : DexHasVaultSpl coreProgId c) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave coreProgId hCpi) (hNe22 : coreProgId ≠ splToken2022ProgId)
    (hRun : handleWithdrawInsurance ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨b, auth, hLink, _, _, hPos, hInsLe, _, hVLe, hPre, hPost⟩ :=
    handleWithdrawInsurance_gen hB hPol hNe22 hRun
  obtain ⟨vBal, dBal', hR', hD, hM, hV', hDV, hNe, hSLe, hDst, hCon⟩ :=
    market_withdraw_commit hR b (liftVaultSpl hR hV) auth hPre hPost rfl rfl
  have hMeq : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  exact ⟨_, hR', .mk (.withdraw .insurance (b.key 0) (b.key 1) (b.key 3) (b.key 5)
      (byteArrayReadU64 ix 1) burnShares curShares)
    ⟨hBurn, dexOf (b.acct 0), mktOf (b.acct 1), vBal, dBal', hD, hM, hV',
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe, UInt64.lt_iff_toNat_lt.mp hPos,
      UInt64.le_iff_toNat_le.mp (hMeq.symm ▸ hInsLe), hVLe, hSLe, hDst, hCon, rfl⟩⟩

/-- Compiled `WithdrawBuffer` (Core Op 25 CPI) refines `AbstractLpOp.withdraw .buffer`. -/
theorem compiled_lp_withdrawBuf_refines {coreProgId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {post : SvmState} {burnShares curShares : Nat} (hBurn : burnShares ≤ curShares)
    (hR : AbsRel coreProgId c w) (hV : DexHasVaultSpl coreProgId c) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave coreProgId hCpi) (hNe22 : coreProgId ≠ splToken2022ProgId)
    (hRun : handleWithdrawBuffer ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
    ∃ w', AbsRel coreProgId (commitTx c metas signers post) w' ∧ AbstractLpStep w w' := by
  obtain ⟨b, auth, hLink, _, _, hPos, hBufLe, _, hVLe, hPre, hPost⟩ :=
    handleWithdrawBuffer_gen hB hPol hNe22 hRun
  obtain ⟨vBal, dBal', hR', hD, hM, hV', hDV, hNe, hSLe, hDst, hCon⟩ :=
    market_withdraw_commit hR b (liftVaultSpl hR hV) auth hPre hPost rfl rfl
  have hMeq : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
  exact ⟨_, hR', .mk (.withdraw .buffer (b.key 0) (b.key 1) (b.key 3) (b.key 5)
      (byteArrayReadU64 ix 1) burnShares curShares)
    ⟨hBurn, dexOf (b.acct 0), mktOf (b.acct 1), vBal, dBal', hD, hM, hV',
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe, UInt64.lt_iff_toNat_lt.mp hPos,
      UInt64.le_iff_toNat_le.mp (hMeq.symm ▸ hBufLe), hVLe, hSLe, hDst, hCon, rfl⟩⟩

/-! ## 4. Combined Compiled Companion LP Step & Forward Simulation -/

/-- Compiled concrete step relation for `InsuranceLp` & `BufferLp` companion handlers. -/
inductive CompiledCompLpStep (coreProgId compProgId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | requestWithdraw {c metas signers ix post} (kind : LpPoolKind)
      (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix)
      (hRun : InsuranceModule.handleRequestWithdrawK kind.code ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)
  | cancelWithdraw {c metas signers ix post}
      (hNeCore : compProgId ≠ coreProgId) (hNeSpl : compProgId ≠ splTokenProgId)
      (hB : AgaveTxBounds c metas signers ix)
      (hRun : InsuranceModule.handleCancelWithdraw ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix compProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)
  | depositIns {c metas signers ix post} (isDonate : Bool) (hV : DexHasVaultSpl coreProgId c)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave coreProgId hCpi)
      (hNe22 : coreProgId ≠ splToken2022ProgId)
      (hRun : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)
  | depositBuf {c metas signers ix post} (isDonate : Bool) (hV : DexHasVaultSpl coreProgId c)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave coreProgId hCpi)
      (hNe22 : coreProgId ≠ splToken2022ProgId)
      (hRun : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)
  | withdrawIns {c metas signers ix post} {burnShares curShares : Nat} (hBurn : burnShares ≤ curShares)
      (hV : DexHasVaultSpl coreProgId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave coreProgId hCpi) (hNe22 : coreProgId ≠ splToken2022ProgId)
      (hRun : handleWithdrawInsurance ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)
  | withdrawBuf {c metas signers ix post} {burnShares curShares : Nat} (hBurn : burnShares ≤ curShares)
      (hV : DexHasVaultSpl coreProgId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave coreProgId hCpi) (hNe22 : coreProgId ≠ splToken2022ProgId)
      (hRun : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix coreProgId hCpi) = .ok () post) :
      CompiledCompLpStep coreProgId compProgId hCpi c (commitTx c metas signers post)

/-- Master Layer-1 forward simulation: `CompiledCompLpStep ⊑ AbstractLpStep`. -/
theorem compiled_compLp_refines (coreProgId compProgId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId) (CompiledCompLpStep coreProgId compProgId hCpi) AbstractLpStep := by
  intro c c' w hR hStep
  cases hStep with
  | requestWithdraw _ hNeC hNeS hB hRun => exact compiled_lp_requestWithdraw_refines hR hNeC hNeS hB hRun
  | cancelWithdraw hNeC hNeS hB hRun => exact compiled_lp_cancelWithdraw_refines hR hNeC hNeS hB hRun
  | depositIns isD hV hB hPol hNe22 hRun => exact compiled_lp_depositIns_refines isD hR hV hB hPol hNe22 hRun
  | depositBuf isD hV hB hPol hNe22 hRun => exact compiled_lp_depositBuf_refines isD hR hV hB hPol hNe22 hRun
  | withdrawIns hBurn hV hB hPol hNe22 hRun => exact compiled_lp_withdrawIns_refines hBurn hR hV hB hPol hNe22 hRun
  | withdrawBuf hBurn hV hB hPol hNe22 hRun => exact compiled_lp_withdrawBuf_refines hBurn hR hV hB hPol hNe22 hRun
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompLpOps."
end Percolator.Verify.AbstractCompLpOps
