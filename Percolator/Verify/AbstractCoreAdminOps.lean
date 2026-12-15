/-
  Percolator.Verify.AbstractCoreAdminOps
  Abstract Core admin & lifecycle operational semantics (`AbstractAdminOp`,
  `AbstractAdminStep`) and Layer-1 refinement theorems connecting compiled Core
  handlers (Op 0, Op 1, Op 2, Op 3, Op 21) to `AbstractAdminStep` under `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCorePoolBridge
import Percolator.Verify.AbstractCorePoolOps
import Percolator.Verify.AbstractCoreAdminBridge
import Percolator.Verify.AbstractCoreAdminCommit

namespace Percolator.Verify.AbstractCoreAdminOps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.SimpleOps Percolator.Core.VaultOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedVaultSpecs Percolator.Verify.TypedToken2022Vault
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCorePoolBridge Percolator.Verify.AbstractCorePoolOps
open Percolator.Verify.AbstractCoreAdminBridge Percolator.Verify.AbstractCoreAdminCommit

/-! ## 1. Abstract Admin & Lifecycle Operations -/

/-- Third vertical slice of Core opcodes modeled in Layer 2 (Op 0, 1, 2, 3, 21). -/
inductive AbstractAdminOp where
  | initDex (dexKey vaultKey mintKey : Pubkey) (bump decimals freeze : UInt8)
  | createMarket (dexKey mktKey : Pubkey) (mNew : Market)
  | createPortfolio (dexKey pflKey ownerKey : Pubkey)
  | updateOracle (mktKey : Pubkey) (mNew : Market)
  | claimReward (dexKey mktKey destKey vaultKey : Pubkey) (amount : UInt64)

/-- Exact typed state transition for each opcode in `AbstractAdminOp`. -/
def AbstractAdminOpStep : AbstractAdminOp → AbstractWorld → AbstractWorld → Prop
  | .initDex dexKey vaultKey mintKey bump decimals freeze, w, w' =>
    w.dex dexKey = none ∧ w.splBalances vaultKey = none ∧ dexKey ≠ vaultKey ∧
    let dNew : Dex := { zeroDex with
      magic := MAGIC_DEX, vaultBump := bump, decimals := decimals, allowFreeze := freeze
      nextMarketId := 1, quoteMint := mintKey, vaultPda := vaultKey }
    w' = { w with dex := mapUpdate w.dex dexKey dNew, splBalances := mapUpdate w.splBalances vaultKey 0 }
  | .createMarket dexKey mktKey mNew, w, w' =>
    ∃ d, w.dex dexKey = some d ∧ w.markets mktKey = none ∧
      mNew.magic = MAGIC_MARKET ∧ mNew.status = STATUS_ACTIVE ∧
      mNew.insurance = 0 ∧ mNew.buffer = 0 ∧ mNew.totalPosPnl = 0 ∧ MktGlobalInv mNew ∧
      w' = { w with
        dex := mapUpdate w.dex dexKey { d with nextMarketId := d.nextMarketId + 1 }
        markets := mapUpdate w.markets mktKey mNew }
  | .createPortfolio dexKey pflKey ownerKey, w, w' =>
    ∃ d, w.dex dexKey = some d ∧ w.portfolios pflKey = none ∧
      let pNew : PortfolioState := {
        hdr := { zeroHeader with magic := MAGIC_PORTFOLIO, dex := dexKey, owner := ownerKey }
        legs := fun _ => zeroLeg }
      w' = { w with portfolios := mapUpdate w.portfolios pflKey pNew }
  | .updateOracle mktKey mNew, w, w' =>
    ∃ m, w.markets mktKey = some m ∧ m.status = STATUS_ACTIVE ∧ m.lastOracleSlot.toNat < w.slot ∧
      mNew.magic = MAGIC_MARKET ∧ mNew.dex = m.dex ∧ mNew.status = m.status ∧
      mNew.insurance = m.insurance ∧ mNew.buffer = m.buffer ∧ mNew.rewardAccrued = m.rewardAccrued ∧
      mNew.lastOracleSlot.toNat = w.slot ∧ mktFrozenFields mNew = mktFrozenFields m ∧
      (MktGlobalInv m → MktGlobalInv mNew) ∧ mNew.cumBadDebtPaid = m.cumBadDebtPaid ∧
      w' = { w with markets := mapUpdate w.markets mktKey mNew }
  | .claimReward dexKey mktKey destKey vaultKey amount, w, w' =>
    ∃ d m vaultBal destBal',
      w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.splBalances vaultKey = some vaultBal ∧
      m.dex = dexKey ∧ d.vaultPda = vaultKey ∧ destKey ≠ vaultKey ∧
      0 < amount.toNat ∧ amount.toNat ≤ m.rewardAccrued.toNat ∧
      amount.toNat ≤ d.vaultBalance.toNat ∧ amount.toNat ≤ vaultBal ∧
      (∀ destBal, w.splBalances destKey = some destBal →
        destBal + amount.toNat < 2 ^ 64 ∧ destBal' = destBal + amount.toNat) ∧
      let d' : Dex :=
        { d with vaultBalance := d.vaultBalance - amount, totalRewards := d.totalRewards - amount }
      (DexBucketsConserved d → DexBucketsConserved d') ∧
      w' = { w with
        dex := mapUpdate w.dex dexKey d'
        markets := mapUpdate w.markets mktKey { m with rewardAccrued := m.rewardAccrued - amount }
        splBalances := mapUpdate (mapUpdate w.splBalances vaultKey (vaultBal - amount.toNat)) destKey destBal' }

/-- Inductive step relation over the 5-opcode admin & lifecycle slice. -/
inductive AbstractAdminStep : AbstractWorld → AbstractWorld → Prop where
  | mk {op : AbstractAdminOp} {w w' : AbstractWorld} : AbstractAdminOpStep op w w' → AbstractAdminStep w w'

/-! ## 2. Layer-1 Refinement Theorems (Compiled Handlers ⊑ AbstractAdminStep) -/

/-- **Op 0 Refinement (`InitDex`)**: compiled `handleInitDex` refines `AbstractAdminOp.initDex` under `AbsRel`. -/
theorem compiled_op0_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractAdminStep w w' := by
  obtain ⟨kD, kV, kM, old, aD', aV', bump, dec, freeze, hNe, hOld, hSz, hMag0, hV0, hD', hIsD', hRdD',
    hV', hIsV', hAmtV', hOth⟩ := initDex_commit_spl hB hRun
  have hNoD : w.dex kD = none := by
    cases h : w.dex kD with
    | none => rfl
    | some d =>
      obtain ⟨a, ha, hIs, _⟩ := (hR.dexRel kD d).mp h
      obtain rfl := Option.some.inj (ha.symm.trans hOld)
      exact absurd (hIs.2.2.symm.trans hMag0) (by decide)
  have hNoV : w.splBalances kV = none := by
    cases h : w.splBalances kV with
    | none => rfl
    | some b =>
      obtain ⟨a, ha, hIs, _⟩ := (hR.splRel kV b).mp h
      exact absurd ((hV0 a ha).symm.trans hIs.2.1) (by decide)
  have hR' := absRel_initDex_step (c' := commitTx c metas signers post) hR rfl
    hOld hSz hV0 hD' hIsD' hRdD' hV' hIsV' hAmtV' hOth
  exact ⟨_, hR', .mk (op := .initDex kD kV kM bump dec freeze) ⟨hNoD, hNoV, hNe, rfl⟩⟩

/-- **Op 1 Refinement (`CreateMarket`)**: compiled `handleCreateMarket` refines
    `AbstractAdminOp.createMarket` under `AbsRel`. -/
theorem compiled_op1_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractAdminStep w w' := by
  obtain ⟨kD, kM, d, mNew, hR', hD, hNoM, hMag, hSt, hIns, hBuf, hPnl, hInv⟩ := createMarket_commit hR hB hRun
  exact ⟨_, hR', .mk (op := .createMarket kD kM mNew) ⟨d, hD, hNoM, hMag, hSt, hIns, hBuf, hPnl, hInv, rfl⟩⟩

/-- **Op 2 Refinement (`CreatePortfolio`)**: compiled `handleInitPortfolio` refines
    `AbstractAdminOp.createPortfolio` under `AbsRel`. -/
theorem compiled_op2_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractAdminStep w w' := by
  obtain ⟨kD, kP, kOwn, d, hR', hD, hNoP⟩ := createPortfolio_commit hR hB hRun
  exact ⟨_, hR', .mk (op := .createPortfolio kD kP kOwn) ⟨d, hD, hNoP, rfl⟩⟩

/-- **Op 3 Refinement (`UpdateOracle`)**: compiled `handleUpdateOracle` refines
    `AbstractAdminOp.updateOracle` under `AbsRel`. -/
theorem compiled_op3_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post : SvmState}
    (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractAdminStep w w' := by
  obtain ⟨kM, m, mNew, hR', hM, hAct, hLt, hMag, hDex, hSt, hIns, hBuf, hRew, hSlot, hFrz, hInv, hBd⟩ :=
    updateOracle_commit hR hB hRun
  exact ⟨_, hR', .mk (op := .updateOracle kM mNew)
    ⟨m, hM, hAct, hLt, hMag, hDex, hSt, hIns, hBuf, hRew, hSlot, hFrz, hInv, hBd, rfl⟩⟩

/-- **Op 21 Refinement (`ClaimReward`)**: compiled `handleClaimReward` refines
    `AbstractAdminOp.claimReward` under `AbsRel`. -/
theorem compiled_op21_refines_abstract {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState}
    (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractAdminStep w w' := by
  obtain ⟨b, auth, hLink, _, _, hPos, hRewLe, _, hVLe, hPre, hRes⟩ :=
    handleClaimReward_complete hB hPol hNe22 hRun
  let amt : UInt64 :=
    if byteArrayReadU64 ix 1 == 0 then (Market.read b.sPre (b.dataPtr 1)).rewardAccrued else byteArrayReadU64 ix 1
  have hPost := hRes.1
  have hDexW : w.dex (b.key 0) = some (dexOf (b.acct 0)) :=
    (hR.dexRel _ _).mpr ⟨b.acct 0, hPre.dexPresent, ⟨hPre.dexOwner, hPre.dexSize, hPre.dexMagic⟩, rfl⟩
  obtain ⟨vBal, hvBal⟩ := hVaultSpl _ _ hDexW
  have hvKey : b.key 4 = (dexOf (b.acct 0)).vaultPda :=
    auth.vault.trans (congrArg Dex.vaultPda hPre.dexRead.symm)
  rw [← hvKey] at hvBal
  obtain ⟨vA, hvLk, hvSpl, hvAmt⟩ := (hR.splRel _ _).mp hvBal
  have hEqV : b.acct 4 = vA := by simp [TxSlotBundle.acct, Chain.acctOrEmpty, hvLk]
  have hSpl := hPost.spl (auth.vaultOwner.symm.trans (hEqV ▸ hvSpl.1))
  obtain ⟨aD', hD'Lk, hD'Own, hD'Sz, hD'Rd⟩ := hPost.dexCommit
  obtain ⟨aM', hM'Lk, hM'Own, hM'Sz, hM'Rd⟩ := hPost.stateCommit
  obtain ⟨aS', hS'Lk, hS'Own, hS'Sz, _, _, hS'St, _, hS'Le, hS'Amt, _⟩ := hSpl.srcCommit
  obtain ⟨aT', hT'Lk, hT'Own, hT'Sz, _, _, hT'St, _, hT'NW, hT'Amt, _⟩ := hSpl.dstCommit
  have hSPre : c.accts (b.key 4) = some (b.acct 4) := present_of_data_size_pos (hSpl.srcSize.symm ▸ by decide)
  have hTPre : c.accts (b.key 5) = some (b.acct 5) := present_of_data_size_pos (hSpl.dstSize.symm ▸ by decide)
  have hvAmt' : (b.acct 4).splAmount.toNat = vBal := hEqV ▸ hvAmt
  have hVAmt' : aS'.splAmount.toNat = vBal - amt.toNat := by
    rw [hS'Amt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hS'Le), hvAmt']
  have hD'Rd' : dexOf aD' =
      { dexOf (b.acct 0) with
        vaultBalance := (dexOf (b.acct 0)).vaultBalance - amt
        totalRewards := (dexOf (b.acct 0)).totalRewards - amt } := hD'Rd
  have hM'Rd' : mktOf aM' = { mktOf (b.acct 1) with rewardAccrued := (mktOf (b.acct 1)).rewardAccrued - amt } := hM'Rd
  have hIsD' : IsDexAcct progId aD' := ⟨hD'Own.trans hPre.dexOwner, hD'Sz.trans hPre.dexSize, by
    rw [hD'Rd']
    exact hPre.dexMagic⟩
  have hIsM' : IsMktAcct progId aM' := ⟨hM'Own.trans hPre.stOwner, hM'Sz.trans hPre.stSize, by
    rw [hM'Rd']
    exact hPre.stMagic⟩
  have hR' := absRel_mktVault_step (c' := commitTx c metas signers post) hR rfl
    hPre.dexPresent (dex_size_val ▸ hPre.dexSize) hPre.stPresent (mkt_size_val ▸ hPre.stSize)
    hSPre hSpl.srcSize hTPre hSpl.dstSize hD'Lk hIsD' hD'Rd hM'Lk hIsM' hM'Rd
    hS'Lk ⟨hS'Own.trans hSpl.srcOwner, hS'Sz, hS'St⟩ hVAmt'
    hT'Lk ⟨hT'Own.trans hSpl.dstOwner, hT'Sz, hT'St⟩ rfl
    (fun k h0 h1 h2 h3 => ⟨fun a ha => hPost.others k a h0 h1 h2 h3 ha,
      fun hN a' ha' => (hPost.othersNone k h0 h1 h2 h3 hN a' ha').2⟩)
  exact ⟨_, hR', .mk (op := .claimReward (b.key 0) (b.key 1) (b.key 5) (b.key 4) amt)
    ⟨dexOf (b.acct 0), mktOf (b.acct 1), vBal, aT'.splAmount.toNat, hDexW,
      (hR.mktRel _ _).mpr ⟨b.acct 1, hPre.stPresent, ⟨hPre.stOwner, hPre.stSize, hPre.stMagic⟩, rfl⟩,
      hvBal, (congrArg Market.dex hPre.stRead).trans hLink, hvKey.symm, auth.distinctTokenAccounts,
      UInt64.lt_iff_toNat_lt.mp hPos,
      UInt64.le_iff_toNat_le.mp (by
        have hMeq : mktOf (b.acct 1) = Market.read b.sPre (b.dataPtr 1) := hPre.stRead
        rw [hMeq]
        exact hRewLe), hVLe, (hEqV ▸ hvAmt) ▸ hS'Le, fun dBal hdBal => by
          obtain ⟨aT, hTLk, _, hTAmt⟩ := (hR.splRel _ _).mp hdBal
          have hEqT : b.acct 5 = aT := Option.some.inj (hTPre.symm.trans hTLk)
          rw [← hEqT] at hTAmt
          exact ⟨hTAmt ▸ hT'NW, by rw [hT'Amt, UInt64.toNat_add, Nat.mod_eq_of_lt hT'NW, hTAmt]⟩,
      fun hC => by
        obtain ⟨aC, hCLk, _, _, hCon⟩ := hPost.conservationCommit hC
        obtain rfl := Option.some.inj (hCLk.symm.trans hD'Lk)
        rwa [hD'Rd] at hCon, rfl⟩⟩

/-! ## 3. Combined Concrete Admin Slice Step & Forward Simulation -/

/-- Compiled concrete step relation covering the 5-opcode admin & lifecycle slice. -/
inductive CompiledAdminSliceStep (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | op0 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledAdminSliceStep progId hCpi c (commitTx c metas signers post)
  | op1 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleCreateMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledAdminSliceStep progId hCpi c (commitTx c metas signers post)
  | op2 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleInitPortfolio ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledAdminSliceStep progId hCpi c (commitTx c metas signers post)
  | op3 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledAdminSliceStep progId hCpi c (commitTx c metas signers post)
  | op21 {c metas signers ix post} (hV : DexHasVaultSpl progId c) (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi) (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleClaimReward ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledAdminSliceStep progId hCpi c (commitTx c metas signers post)

/-- Master Layer-1 forward simulation: `CompiledAdminSliceStep ⊑ AbstractAdminStep`. -/
theorem compiled_admin_slice_refines (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledAdminSliceStep progId hCpi) AbstractAdminStep := by
  intro c c' w hR hStep
  cases hStep with
  | op0 hB hRun => exact compiled_op0_refines_abstract hR hB hRun
  | op1 hB hRun => exact compiled_op1_refines_abstract hR hB hRun
  | op2 hB hRun => exact compiled_op2_refines_abstract hR hB hRun
  | op3 hB hRun => exact compiled_op3_refines_abstract hR hB hRun
  | op21 hV hB hPol hNe22 hRun =>
    have liftV : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal := fun k d hd => by
      obtain ⟨a, ha, hIs, rfl⟩ := (hR.dexRel k d).mp hd
      obtain ⟨vA, hvLk, hvSpl⟩ := hV k a ha hIs
      exact ⟨vA.splAmount.toNat, (hR.splRel _ _).mpr ⟨vA, hvLk, hvSpl, rfl⟩⟩
    exact compiled_op21_refines_abstract hR liftV hB hPol hNe22 hRun

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreAdminOps."

end Percolator.Verify.AbstractCoreAdminOps
