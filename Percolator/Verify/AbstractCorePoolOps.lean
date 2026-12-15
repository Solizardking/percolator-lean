/-
  Percolator.Verify.AbstractCorePoolOps
  Abstract Core pool and wind-down operational semantics (`AbstractPoolOp`,
  `AbstractPoolStep`) and Layer-1 refinement theorems connecting compiled Core
  handlers (Op 8, Op 9, Op 24, Op 25, Op 14) to `AbstractPoolStep` under `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCorePoolBridge
import Percolator.Verify.TypedSimpleSpecs

namespace Percolator.Verify.AbstractCorePoolOps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCorePoolBridge

/-! ## 1. Abstract Pool & Wind-Down Operations -/

/-- Second vertical slice of Core opcodes modeled in Layer 2 (Op 8, 9, 24, 25, 14). -/
inductive AbstractPoolOp where
  | depositInsurance (dexKey mktKey srcKey vaultKey : Pubkey) (amount : UInt64)
  | withdrawInsurance (dexKey mktKey destKey vaultKey : Pubkey) (amount : UInt64)
  | depositBuffer (dexKey mktKey srcKey vaultKey : Pubkey) (amount : UInt64)
  | withdrawBuffer (dexKey mktKey destKey vaultKey : Pubkey) (amount : UInt64)
  | startWindDown (mktKey : Pubkey)

/-- Exact typed state transition for each opcode in `AbstractPoolOp`. -/
def AbstractPoolOpStep : AbstractPoolOp → AbstractWorld → AbstractWorld → Prop
  | .depositInsurance dexKey mktKey srcKey vaultKey amount, w, w' =>
    ∃ d m vaultBal srcBal',
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.splBalances vaultKey = some vaultBal ∧
      m.dex = dexKey ∧ d.vaultPda = vaultKey ∧ srcKey ≠ vaultKey ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      0 < amount.toNat ∧ m.insurance.toNat + amount.toNat < 2 ^ 64 ∧
      vaultBal + amount.toNat < 2 ^ 64 ∧
      (∀ srcBal, w.splBalances srcKey = some srcBal →
        amount.toNat ≤ srcBal ∧ srcBal' = srcBal - amount.toNat) ∧
      let d' : Dex :=
        { d with vaultBalance := d.vaultBalance + amount, totalInsurance := d.totalInsurance + amount }
      (DexBucketsConserved d → DexBucketsConserved d') ∧
      w' = { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey { m with insurance := m.insurance + amount }
        splBalances := mapUpdate (mapUpdate w.splBalances srcKey srcBal') vaultKey (vaultBal + amount.toNat) }
  | .withdrawInsurance dexKey mktKey destKey vaultKey amount, w, w' =>
    ∃ d m vaultBal destBal',
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.splBalances vaultKey = some vaultBal ∧
      m.dex = dexKey ∧ d.vaultPda = vaultKey ∧ destKey ≠ vaultKey ∧
      0 < amount.toNat ∧ amount.toNat ≤ m.insurance.toNat ∧
      amount.toNat ≤ d.vaultBalance.toNat ∧ amount.toNat ≤ vaultBal ∧
      (∀ destBal, w.splBalances destKey = some destBal →
        destBal + amount.toNat < 2 ^ 64 ∧ destBal' = destBal + amount.toNat) ∧
      let d' : Dex :=
        { d with vaultBalance := d.vaultBalance - amount, totalInsurance := d.totalInsurance - amount }
      (DexBucketsConserved d → DexBucketsConserved d') ∧
      w' = { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey { m with insurance := m.insurance - amount }
        splBalances := mapUpdate (mapUpdate w.splBalances vaultKey (vaultBal - amount.toNat)) destKey destBal' }
  | .depositBuffer dexKey mktKey srcKey vaultKey amount, w, w' =>
    ∃ d m vaultBal srcBal',
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.splBalances vaultKey = some vaultBal ∧
      m.dex = dexKey ∧ d.vaultPda = vaultKey ∧ srcKey ≠ vaultKey ∧
      (m.status = STATUS_ACTIVE ∨ m.status = STATUS_WINDDOWN) ∧
      0 < amount.toNat ∧ m.buffer.toNat + amount.toNat < 2 ^ 64 ∧
      vaultBal + amount.toNat < 2 ^ 64 ∧
      (∀ srcBal, w.splBalances srcKey = some srcBal →
        amount.toNat ≤ srcBal ∧ srcBal' = srcBal - amount.toNat) ∧
      let d' : Dex :=
        { d with vaultBalance := d.vaultBalance + amount, totalBuffer := d.totalBuffer + amount }
      (DexBucketsConserved d → DexBucketsConserved d') ∧
      w' = { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey { m with buffer := m.buffer + amount }
        splBalances := mapUpdate (mapUpdate w.splBalances srcKey srcBal') vaultKey (vaultBal + amount.toNat) }
  | .withdrawBuffer dexKey mktKey destKey vaultKey amount, w, w' =>
    ∃ d m vaultBal destBal',
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.splBalances vaultKey = some vaultBal ∧
      m.dex = dexKey ∧ d.vaultPda = vaultKey ∧ destKey ≠ vaultKey ∧
      0 < amount.toNat ∧ amount.toNat ≤ m.buffer.toNat ∧
      amount.toNat ≤ d.vaultBalance.toNat ∧ amount.toNat ≤ vaultBal ∧
      (∀ destBal, w.splBalances destKey = some destBal →
        destBal + amount.toNat < 2 ^ 64 ∧ destBal' = destBal + amount.toNat) ∧
      let d' : Dex :=
        { d with vaultBalance := d.vaultBalance - amount, totalBuffer := d.totalBuffer - amount }
      (DexBucketsConserved d → DexBucketsConserved d') ∧
      w' = { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey { m with buffer := m.buffer - amount }
        splBalances := mapUpdate (mapUpdate w.splBalances vaultKey (vaultBal - amount.toNat)) destKey destBal' }
  | .startWindDown mktKey, w, w' =>
    ∃ m, w.markets mktKey = some m ∧ m.status = STATUS_ACTIVE ∧
      (if w.slot ≥ m.lastOracleSlot.toNat then w.slot - m.lastOracleSlot.toNat else 0) > m.maxStaleness.toNat ∧
      w' = { w with markets := mapUpdate w.markets mktKey { m with status := STATUS_WINDDOWN } }

/-- Inductive step relation over the 5-opcode pool & wind-down slice. -/
inductive AbstractPoolStep : AbstractWorld → AbstractWorld → Prop where
  | mk {op : AbstractPoolOp} {w w' : AbstractWorld} : AbstractPoolOpStep op w w' → AbstractPoolStep w w'

/-- Buffer-admin-tagged pool step relation (`isBuf = true` iff Op 24/25 `depositBuffer`/`withdrawBuffer`). -/
inductive AbstractPoolTaggedStep (isBuf : Bool) (w w' : AbstractWorld) : Prop where
  | mk {op : AbstractPoolOp}
      (hTag : (match op with | .depositBuffer .. | .withdrawBuffer .. => true | _ => false) = isBuf)
      (step : AbstractPoolOpStep op w w') : AbstractPoolTaggedStep isBuf w w'

/-! ## 2. Layer-1 Refinement Theorems (Compiled Handlers ⊑ AbstractPoolStep) -/

/-- **Op 8 Refinement (`DepositInsurance`)**: compiled `handleDepositInsurance` refines
    `AbstractPoolOp.depositInsurance` under `AbsRel`. -/
theorem compiled_op8_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractPoolTaggedStep false w w' := by
  obtain ⟨b, auth, hPos, hLink, hSt, _, hPre, hPost, hInsNW⟩ :=
    handleDepositInsurance_gen_noWrap hB hPol hNe22 hRun
  obtain ⟨vBal, sBal', hR', hD, hM, hV, hDV, hNe, hVNW, hSrc, hCon⟩ :=
    market_deposit_commit hR b hVaultSpl auth hPre hPost rfl rfl
  exact ⟨_, hR', .mk (op := .depositInsurance (b.key 0) (b.key 1) (b.key 3) (b.key 5) (byteArrayReadU64 ix 1)) rfl
    ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, sBal', hD, hM, hV,
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe,
      hSt.imp (fun h => (congrArg Market.status hPre.stRead).trans h)
        (fun h => (congrArg Market.status hPre.stRead).trans h),
      UInt64.lt_iff_toNat_lt.mp hPos, hInsNW, hVNW, hSrc, hCon, rfl⟩⟩

/-- **Op 9 Refinement (`WithdrawInsurance`)**: compiled `handleWithdrawInsurance` refines
    `AbstractPoolOp.withdrawInsurance` under `AbsRel`. -/
theorem compiled_op9_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractPoolTaggedStep false w w' := by
  obtain ⟨b, auth, hLink, _, _, hPos, hInsLe, _, hVLe, hPre, hPost⟩ :=
    handleWithdrawInsurance_gen hB hPol hNe22 hRun
  obtain ⟨vBal, dBal', hR', hD, hM, hV, hDV, hNe, hSLe, hDst, hCon⟩ :=
    market_withdraw_commit hR b hVaultSpl auth hPre hPost rfl rfl
  exact ⟨_, hR', .mk (op := .withdrawInsurance (b.key 0) (b.key 1) (b.key 3) (b.key 5) (byteArrayReadU64 ix 1)) rfl
    ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, dBal', hD, hM, hV,
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe, UInt64.lt_iff_toNat_lt.mp hPos,
      UInt64.le_iff_toNat_le.mp (by
        have hMeq : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
        rw [hMeq]
        exact hInsLe), hVLe, hSLe, hDst, hCon, rfl⟩⟩

/-- **Op 24 Refinement (`DepositBuffer`)**: compiled `handleDepositBuffer` refines
    `AbstractPoolOp.depositBuffer` under `AbsRel`. -/
theorem compiled_op24_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractPoolTaggedStep true w w' := by
  obtain ⟨b, auth, hPos, hLink, hSt, _, hPre, hPost, hBufNW⟩ :=
    handleDepositBuffer_gen_noWrap hB hPol hNe22 hRun
  obtain ⟨vBal, sBal', hR', hD, hM, hV, hDV, hNe, hVNW, hSrc, hCon⟩ :=
    market_deposit_commit hR b hVaultSpl auth hPre hPost rfl rfl
  exact ⟨_, hR', .mk (op := .depositBuffer (b.key 0) (b.key 1) (b.key 3) (b.key 5) (byteArrayReadU64 ix 1)) rfl
    ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, sBal', hD, hM, hV,
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe,
      hSt.imp (fun h => (congrArg Market.status hPre.stRead).trans h)
        (fun h => (congrArg Market.status hPre.stRead).trans h),
      UInt64.lt_iff_toNat_lt.mp hPos, hBufNW, hVNW, hSrc, hCon, rfl⟩⟩

/-- **Op 25 Refinement (`WithdrawBuffer`)**: compiled `handleWithdrawBuffer` refines
    `AbstractPoolOp.withdrawBuffer` under `AbsRel`. -/
theorem compiled_op25_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractPoolTaggedStep true w w' := by
  obtain ⟨b, auth, hLink, _, _, hPos, hBufLe, _, hVLe, hPre, hPost⟩ :=
    handleWithdrawBuffer_gen hB hPol hNe22 hRun
  obtain ⟨vBal, dBal', hR', hD, hM, hV, hDV, hNe, hSLe, hDst, hCon⟩ :=
    market_withdraw_commit hR b hVaultSpl auth hPre hPost rfl rfl
  exact ⟨_, hR', .mk (op := .withdrawBuffer (b.key 0) (b.key 1) (b.key 3) (b.key 5) (byteArrayReadU64 ix 1)) rfl
    ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, dBal', hD, hM, hV,
      (congrArg Market.dex hPre.stRead).trans hLink, hDV, hNe, UInt64.lt_iff_toNat_lt.mp hPos,
      UInt64.le_iff_toNat_le.mp (by
        have hMeq : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
        rw [hMeq]
        exact hBufLe), hVLe, hSLe, hDst, hCon, rfl⟩⟩

/-- **Op 14 Refinement (`StartWindDown`)**: compiled `handleStartWindDown` refines
    `AbstractPoolOp.startWindDown` under `AbsRel`. -/
theorem compiled_op14_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractPoolTaggedStep false w w' := by
  obtain ⟨⟨b, hAct, hStale, ⟨aM', hM'Lk, hM'Own, hM'Sz, hM'Rd⟩, _⟩, hMemAll⟩ :=
    startWindDown_effect hB hRun
  have hSz0 : (b.tx.acct 0).data.size = Market.size.toNat :=
    (congrArg (fun a => a.data.size) (AgaveAuto.acctOrEmpty_eq_of_lookup b.mkt_some)).trans b.mkt_size
  have hFrame : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0]) :=
    (hMemAll b).weaken fun x h => ⟨0, by simp, b.allNonDup 0,
      ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.mktKey)
      (b.tx.inDirtyDataSlots [0]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ => by
      match idx, hlt with
      | 0, _ => exact rfl
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post) (fun k => k = b.mktKey) := by
    svm_agave_close
  have hIsM : IsMktAcct progId b.mktAcct := ⟨b.mkt_owner, b.mkt_size.trans (by decide), b.mkt_magic⟩
  have hIsM' : IsMktAcct progId aM' := ⟨hM'Own, hM'Sz, by
    unfold mktOf
    rw [hM'Rd]
    exact hIsM.2.2⟩
  have hR' := absRel_mkt_step (c' := commitTx c metas signers post) hR rfl
    b.mkt_some (b.mkt_size.trans (by decide)) hM'Lk hIsM' hM'Rd
    (fun k hk => ⟨fun a ha => by
        obtain ⟨a', ha', hO, hD, _⟩ := hAg.present k a hk ha
        exact ⟨a', ha', hO, hD⟩,
      fun hN a' ha' => (hAg.absent k hk hN a' ha').2⟩)
  have hStaleNat : (if w.slot ≥ (mktOf b.mktAcct).lastOracleSlot.toNat
      then w.slot - (mktOf b.mktAcct).lastOracleSlot.toNat else 0) >
      (mktOf b.mktAcct).maxStaleness.toNat := by
    change (if c.slot ≥ (mktOf b.mktAcct).lastOracleSlot
      then c.slot - (mktOf b.mktAcct).lastOracleSlot else 0) > (mktOf b.mktAcct).maxStaleness at hStale
    rw [hR.slotEq]
    by_cases hGe : c.slot ≥ (mktOf b.mktAcct).lastOracleSlot
    · have hGeNat := UInt64.le_iff_toNat_le.mp hGe
      rw [ite_eq_left hGe] at hStale
      rw [ite_eq_left hGeNat]
      have hSub := UInt64.toNat_sub_of_le _ _ hGe
      have hGt := UInt64.lt_iff_toNat_lt.mp hStale
      omega
    · have hNotGe : ¬ c.slot.toNat ≥ (mktOf b.mktAcct).lastOracleSlot.toNat :=
        fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
      rw [ite_eq_right hGe] at hStale
      rw [ite_eq_right hNotGe]
      exact UInt64.lt_iff_toNat_lt.mp hStale
  exact ⟨_, hR', .mk (op := .startWindDown b.mktKey) rfl ⟨mktOf b.mktAcct,
    (hR.mktRel _ _).mpr ⟨b.mktAcct, b.mkt_some, hIsM, rfl⟩, hAct, hStaleNat, rfl⟩⟩

/-! ## 3. Combined Concrete Pool Slice Step & Forward Simulation -/

/-- Every DEX account in `c` has an initialized SPL Token v1 vault account. -/
def DexHasVaultSpl (progId : Pubkey) (c : AccountDb) : Prop :=
  ∀ k a, c.accts k = some a → IsDexAcct progId a →
    ∃ vA, c.accts (dexOf a).vaultPda = some vA ∧ vA.isInitSplTokenV1

/-- Compiled concrete step relation covering the 5-opcode pool & wind-down slice. -/
inductive CompiledPoolSliceStep (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | op8 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledPoolSliceStep progId hCpi c (commitTx c metas signers post)
  | op9 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawInsurance ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledPoolSliceStep progId hCpi c (commitTx c metas signers post)
  | op24 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledPoolSliceStep progId hCpi c (commitTx c metas signers post)
  | op25 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawBuffer ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledPoolSliceStep progId hCpi c (commitTx c metas signers post)
  | op14 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleStartWindDown ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledPoolSliceStep progId hCpi c (commitTx c metas signers post)

/-- Master Layer-1 forward simulation: `CompiledPoolSliceStep ⊑ AbstractPoolStep`. -/
theorem compiled_pool_slice_refines (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledPoolSliceStep progId hCpi) AbstractPoolStep := by
  intro c c' w hR hStep
  have liftV (hV : DexHasVaultSpl progId c) :
      ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal := fun k d hd => by
    obtain ⟨a, ha, hIs, rfl⟩ := (hR.dexRel k d).mp hd
    obtain ⟨vA, hvLk, hvSpl⟩ := hV k a ha hIs
    exact ⟨vA.splAmount.toNat, (hR.splRel _ _).mpr ⟨vA, hvLk, hvSpl, rfl⟩⟩
  cases hStep with
  | op8 hV hB hPol hNe22 hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op8_refines_abstract hR (liftV hV) hB hPol hNe22 hRun
    exact ⟨w', hR', .mk hOp⟩
  | op9 hV hB hPol hNe22 hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op9_refines_abstract hR (liftV hV) hB hPol hNe22 hRun
    exact ⟨w', hR', .mk hOp⟩
  | op24 hV hB hPol hNe22 hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op24_refines_abstract hR (liftV hV) hB hPol hNe22 hRun
    exact ⟨w', hR', .mk hOp⟩
  | op25 hV hB hPol hNe22 hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op25_refines_abstract hR (liftV hV) hB hPol hNe22 hRun
    exact ⟨w', hR', .mk hOp⟩
  | op14 hB hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op14_refines_abstract hR hB hRun
    exact ⟨w', hR', .mk hOp⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCorePoolOps."

end Percolator.Verify.AbstractCorePoolOps
