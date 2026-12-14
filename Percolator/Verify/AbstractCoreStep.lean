/-
  Percolator.Verify.AbstractCoreStep
  Abstract Core operational semantics (`AbstractCoreOp`, `AbstractCoreStep`) and Layer-1
  refinement theorems connecting compiled Core handlers (Op 6, Op 7, Op 16, Op 17) to
  `AbstractCoreStep` under `AbsRel`, reusing existing proven handler specs.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreKernelBridge
import Percolator.Verify.AbstractCoreVaultBridge
import Percolator.Verify.AbstractCoreOp17
import Percolator.Verify.TypedSimpleSpecs
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreStep

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.SimpleOps Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedSimpleSpecs
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedTradeAndLiqSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreKernelBridge Percolator.Verify.AbstractCoreVaultBridge
open Percolator.Verify.AbstractCoreOp17

/-! ## 1. Abstract Core Operations & Step Relation -/

/-- First vertical slice of Core opcodes modeled in Layer 2. -/
inductive AbstractCoreOp where
  | depositCollateral (dexKey pflKey srcKey vaultKey : Pubkey) (amount : UInt64)
  | withdrawCollateral (dexKey pflKey destKey vaultKey : Pubkey) (amount : UInt64)
  | resolveMarket (dexKey mktKey : Pubkey)
  | claimResolved (dexKey mktKey pflKey : Pubkey) (slotIdx : Fin 8) (pay : UInt64)

/-- Exact typed state transition for Op 6 (`DepositCollateral`). -/
def DepositStep (dexKey pflKey srcKey vaultKey : Pubkey) (amount : UInt64)
    (w w' : AbstractWorld) : Prop :=
  ∃ d p vaultBal srcBal,
    w.dex dexKey = some d ∧ w.portfolios pflKey = some p ∧
    w.splBalances vaultKey = some vaultBal ∧ (∀ s, w.splBalances srcKey = some s → s = srcBal) ∧
    p.hdr.dex = dexKey ∧ d.vaultPda = vaultKey ∧ srcKey ≠ vaultKey ∧
    0 < amount.toNat ∧ amount.toNat ≤ srcBal ∧ p.hdr.capital.toNat + amount.toNat < 2 ^ 64 ∧
    vaultBal + amount.toNat < 2 ^ 64 ∧
    let d' : Dex := { d with vaultBalance := d.vaultBalance + amount, totalCapital := d.totalCapital + amount }
    let p' : PortfolioState := { p with hdr := { p.hdr with capital := p.hdr.capital + amount } }
    (DexBucketsConserved d → DexBucketsConserved d') ∧
    w' = { w with
      dex := mapUpdate w.dex dexKey d', portfolios := mapUpdate w.portfolios pflKey p'
      splBalances := mapUpdate (mapUpdate w.splBalances srcKey (srcBal - amount.toNat)) vaultKey
        (vaultBal + amount.toNat) }

/-- Exact typed state transition for Op 7 (`WithdrawCollateral`). -/
def WithdrawStep (dexKey pflKey destKey vaultKey : Pubkey) (amount : UInt64)
    (w w' : AbstractWorld) : Prop :=
  ∃ d p vaultBal destBal,
    w.dex dexKey = some d ∧ w.portfolios pflKey = some p ∧
    w.splBalances vaultKey = some vaultBal ∧ (∀ s, w.splBalances destKey = some s → s = destBal) ∧
    p.hdr.dex = dexKey ∧ d.vaultPda = vaultKey ∧ destKey ≠ vaultKey ∧
    0 < amount.toNat ∧ amount.toNat ≤ p.hdr.capital.toNat ∧
    amount.toNat ≤ d.vaultBalance.toNat ∧ amount.toNat ≤ vaultBal ∧ destBal + amount.toNat < 2 ^ 64 ∧
    let d' : Dex := { d with vaultBalance := d.vaultBalance - amount, totalCapital := d.totalCapital - amount }
    let p' : PortfolioState := { p with hdr := { p.hdr with capital := p.hdr.capital - amount } }
    (DexBucketsConserved d → DexBucketsConserved d') ∧
    w' = { w with
      dex := mapUpdate w.dex dexKey d', portfolios := mapUpdate w.portfolios pflKey p'
      splBalances := mapUpdate (mapUpdate w.splBalances vaultKey (vaultBal - amount.toNat))
        destKey (destBal + amount.toNat) }

/-- Exact typed state transition for Op 16 (`ResolveMarket`). -/
def ResolveStep (dexKey mktKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  ∃ d m d' m',
    w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ m.dex = dexKey ∧ m.status = STATUS_WINDDOWN ∧
    m.oiLong = 0 ∧ m.oiShort = 0 ∧ m.rawBasisLong = 0 ∧ m.rawBasisShort = 0 ∧ m.activeLegs = 0 ∧
    let mMid : Market := { m with
      status := STATUS_RESOLVED, resolvedNum := min m.realizedPool m.totalPosPnl
      resolvedDen := m.totalPosPnl, insFronted := 0 }
    DustSwept d d' mMid m' ∧
    w' = { w with dex := mapUpdate w.dex dexKey d', markets := mapUpdate w.markets mktKey m' }

/-- Exact typed state transition for Op 17 (`ClaimResolved`). -/
def ClaimStep (dexKey mktKey pflKey : Pubkey) (slotIdx : Fin 8) (pay : UInt64)
    (w w' : AbstractWorld) : Prop :=
  ∃ d m p d' m' p',
    w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios pflKey = some p ∧
    m.dex = dexKey ∧ p.hdr.dex = dexKey ∧ m.status = STATUS_RESOLVED ∧
    let leg := p.legs slotIdx
    leg.side = SIDE_FLAT ∧ leg.rawBasis = 0 ∧ pay.toNat = resolvedPayout m leg ∧
    pay.toNat ≤ m.realizedPool.toNat ∧ pay.toNat ≤ d.totalResidual.toNat ∧
    p.hdr.capital.toNat + pay.toNat < 2 ^ 64 ∧ d.totalCapital.toNat + pay.toNat < 2 ^ 64 ∧
    leg.posPnl.toNat ≤ m.totalPosPnl.toNat ∧
    let dMid : Dex := { d with totalResidual := d.totalResidual - pay, totalCapital := d.totalCapital + pay }
    let mMid : Market := { m with realizedPool := m.realizedPool - pay, totalPosPnl := m.totalPosPnl - leg.posPnl }
    DustSwept dMid d' mMid m' ∧ p'.hdr = { p.hdr with capital := p.hdr.capital + pay } ∧
    (p'.legs slotIdx).posPnl = 0 ∧ (∀ j : Fin 8, j ≠ slotIdx → p'.legs j = p.legs j) ∧
    w' = { w with
      dex := mapUpdate w.dex dexKey d', markets := mapUpdate w.markets mktKey m'
      portfolios := mapUpdate w.portfolios pflKey p' }

/-- Exact typed state transition for each opcode in `AbstractCoreOp`. -/
def AbstractCoreOpStep : AbstractCoreOp → AbstractWorld → AbstractWorld → Prop
  | .depositCollateral kD kP kS kV amt, w, w' => DepositStep kD kP kS kV amt w w'
  | .withdrawCollateral kD kP kT kV amt, w, w' => WithdrawStep kD kP kT kV amt w w'
  | .resolveMarket kD kM, w, w' => ResolveStep kD kM w w'
  | .claimResolved kD kM kP idx pay, w, w' => ClaimStep kD kM kP idx pay w w'

/-- Inductive step relation over the 4-opcode abstract Core slice. -/
inductive AbstractCoreStep (w w' : AbstractWorld) : Prop where
  | mk (op : AbstractCoreOp) (step : AbstractCoreOpStep op w w')

/-! ## 2. Layer-1 Refinement Theorems (Compiled Core Handlers ⊑ AbstractCoreStep) -/

section Refinements
variable {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {post : SvmState}

/-- **Op 6 Opcode Refinement (`DepositCollateral`)**. -/
theorem compiled_op6_refines_op (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w' kD kP kS kV amt, AbsRel progId (commitTx c metas signers post) w' ∧
      DepositStep kD kP kS kV amt w w' := by
  obtain ⟨kD, kP, kS, kV, amt, d, p, vBal, sBal, hR', hD, hP, hV, hS, hPD, hDV, hNe, hPos,
    hSLe, hCapNW, hVNW, hCon⟩ := deposit_commit_effect hR hVaultSpl hB hPol hNe22 hRun
  exact ⟨_, kD, kP, kS, kV, amt, hR', d, p, vBal, sBal,
    hD, hP, hV, hS, hPD, hDV, hNe, hPos, hSLe, hCapNW, hVNW, hCon, rfl⟩

/-- **Op 6 Refinement (`DepositCollateral`)** lifted to `AbstractCoreStep`. -/
theorem compiled_op6_refines_abstract (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleDepositCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractCoreStep w w' := by
  obtain ⟨w', kD, kP, kS, kV, amt, hR', hOp⟩ := compiled_op6_refines_op hR hVaultSpl hB hPol hNe22 hRun
  exact ⟨w', hR', .mk (.depositCollateral kD kP kS kV amt) hOp⟩

/-- **Op 7 Opcode Refinement (`WithdrawCollateral`)**. -/
theorem compiled_op7_refines_op (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w' kD kP kT kV amt, AbsRel progId (commitTx c metas signers post) w' ∧
      WithdrawStep kD kP kT kV amt w w' := by
  obtain ⟨kD, kP, kT, kV, amt, d, p, vBal, dBal, hR', hD, hP, hV, hT, hPD, hDV, hNe, hPos,
    hCapLe, hVLe, hSLe, hTNW, hCon⟩ := withdraw_commit_effect hR hVaultSpl hB hPol hNe22 hRun
  exact ⟨_, kD, kP, kT, kV, amt, hR', d, p, vBal, dBal,
    hD, hP, hV, hT, hPD, hDV, hNe, hPos, hCapLe, hVLe, hSLe, hTNW, hCon, rfl⟩

/-- **Op 7 Refinement (`WithdrawCollateral`)** lifted to `AbstractCoreStep`. -/
theorem compiled_op7_refines_abstract (hR : AbsRel progId c w)
    (hVaultSpl : ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hNe22 : progId ≠ splToken2022ProgId)
    (hRun : handleWithdrawCollateral ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractCoreStep w w' := by
  obtain ⟨w', kD, kP, kT, kV, amt, hR', hOp⟩ := compiled_op7_refines_op hR hVaultSpl hB hPol hNe22 hRun
  exact ⟨w', hR', .mk (.withdrawCollateral kD kP kT kV amt) hOp⟩

/-- **Op 16 Opcode Refinement (`ResolveMarket`)**. -/
theorem compiled_op16_refines_op (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w' kD kM, AbsRel progId (commitTx c metas signers post) w' ∧ ResolveStep kD kM w w' := by
  obtain ⟨⟨_, _, m1, _, hm1, _, hSt, hOiL, hOiS, hRawL, hRawS, hAct, _⟩,
    ⟨b, d, m, _, hd, hm, hIsD, hIsM, hLink, pf, hFr, hDexPre, hRf4, hSweep⟩⟩ :=
    resolveMarket_effect hB hRun
  have hDust := sweepResolvedDust_dustSwept pf hSweep
  rw [hDexPre, hRf4] at hDust
  have hMem : MemStackOr b.tx.sPre post
      (fun x => inSpan b.dexData Dex.size x ∨ inSpan b.mktData Market.size x) :=
    (hFr.weaken fun _ => Or.inr).trans_same ((sweepResolvedDust_frame pf hSweep).weaken fun _ h =>
      h.imp (inFieldSpans_inSpan pf.vd (by decide)) (inFieldSpans_inSpan pf.vm (by decide)))
  have hSz0 : (b.tx.acct 0).data.size = Dex.size.toNat :=
    (congrArg (fun a => a.data.size) (dmp_acctOrEmpty hd)).trans hIsD.2.1
  have hSz1 : (b.tx.acct 1).data.size = Market.size.toNat :=
    (congrArg (fun a => a.data.size) (dmp_acctOrEmpty hm)).trans hIsM.2.1
  have hFrame : MemStackOr b.tx.sPre post (b.tx.inDirtyDataSlots [0, 1]) :=
    hMem.weaken fun x hx => hx.elim
      (fun h => ⟨0, by simp, b.allNonDup 0, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz0.symm) (Nat.le_add_right _ _)) _)⟩⟩)
      (fun h => ⟨1, by simp, b.allNonDup 1, ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left
        (Nat.le_trans (Nat.le_of_eq hSz1.symm) (Nat.le_add_right _ _)) _)⟩⟩)
  obtain ⟨d', hd', hDOwn', hDSz', _, hDRd'⟩ :=
    Dex.readBytes_commitTx b.tx rfl hFrame (b.allNonDup 0) hd (hIsD.2.1 ▸ Nat.le_refl _) b.dex_writable
  obtain ⟨m', hm', hMOwn', hMSz', _, hMRd'⟩ :=
    Market.readBytes_commitTx b.tx rfl hFrame (b.allNonDup 1) hm (hIsM.2.1 ▸ Nat.le_refl _) b.mkt_writable
  have hAvoid : AgaveAuto.SlotsAvoid c metas signers (fun k => k = b.dexKey ∨ k = b.mktKey)
      (b.tx.inDirtyDataSlots [0, 1]) :=
    AgaveAuto.SlotsAvoid.of_dirtyDataSlots fun ⟨idx, hlt⟩ _ =>
      match idx, hlt with | 0, _ => Or.inl rfl | 1, _ => Or.inr rfl
  have hAg : AgaveAuto.AccountFrame c (commitTx c metas signers post)
      (fun k => k = b.dexKey ∨ k = b.mktKey) := by svm_agave_close
  obtain rfl : m1 = m := Option.some.inj (hm1.symm.trans hm)
  have hIsD' : IsDexAcct progId d' :=
    ⟨hDOwn'.trans hIsD.1, hDSz'.trans hIsD.2.1, (congrArg Dex.magic hDRd').trans (hDust.1.trans hIsD.2.2)⟩
  have hIsM' : IsMktAcct progId m' :=
    ⟨hMOwn'.trans hIsM.1, hMSz'.trans hIsM.2.1,
      (congrArg Market.magic hMRd').trans (hDust.2.2.2.2.2.2.1.trans hIsM.2.2)⟩
  have hR' := absRel_dexMkt_step (c' := commitTx c metas signers post) hR rfl
    hd (dex_size_val ▸ hIsD.2.1) hm (mkt_size_val ▸ hIsM.2.1) hd' hIsD' hDRd' hm' hIsM' hMRd'
    (fun k h0 h1 => ⟨fun a ha => by
        obtain ⟨a', ha', hO, hD, _⟩ := hAg.present k a (fun hOr => hOr.elim h0 h1) ha
        exact ⟨a', ha', hO, hD⟩,
      fun hN a' ha' => (hAg.absent k (fun hOr => hOr.elim h0 h1) hN a' ha').2⟩)
  exact ⟨_, b.dexKey, b.mktKey, hR', dexOf d, mktOf m1, Dex.read post b.dexData,
    Market.read post b.mktData, (hR.dexRel _ _).mpr ⟨d, hd, hIsD, rfl⟩,
    (hR.mktRel _ _).mpr ⟨m1, hm, hIsM, rfl⟩, hLink, hSt, hOiL, hOiS, hRawL, hRawS, hAct, hDust, rfl⟩

/-- **Op 16 Refinement (`ResolveMarket`)** lifted to `AbstractCoreStep`. -/
theorem compiled_op16_refines_abstract (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractCoreStep w w' := by
  obtain ⟨w', kD, kM, hR', hOp⟩ := compiled_op16_refines_op hR hB hRun
  exact ⟨w', hR', .mk (.resolveMarket kD kM) hOp⟩

/-- **Op 17 Opcode Refinement (`ClaimResolved`)**. -/
theorem compiled_op17_refines_op (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w' kD kM kP idx pay, AbsRel progId (commitTx c metas signers post) w' ∧
      ClaimStep kD kM kP idx pay w w' := by
  obtain ⟨kD, kM, kP, idx, pay, d, m, p, d', m', p', hR', hD, hM, hP, hMD, hPD, hSt, hSide, hRaw,
    hPay, hLeR, hLeRes, hCapNW, hTotNW, hPnlLe, hDust, hHdr', hPnl0, hOthLegs⟩ :=
    claim_resolved_commit_effect hR hB hRun
  exact ⟨_, kD, kM, kP, idx, pay, hR', d, m, p, d', m', p', hD, hM, hP, hMD, hPD, hSt, hSide,
    hRaw, hPay, hLeR, hLeRes, hCapNW, hTotNW, hPnlLe, hDust, hHdr', hPnl0, hOthLegs, rfl⟩

/-- **Op 17 Refinement (`ClaimResolved`)** lifted to `AbstractCoreStep`. -/
theorem compiled_op17_refines_abstract (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleClaimResolved ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractCoreStep w w' := by
  obtain ⟨w', kD, kM, kP, idx, pay, hR', hOp⟩ := compiled_op17_refines_op hR hB hRun
  exact ⟨w', hR', .mk (.claimResolved kD kM kP idx pay) hOp⟩

end Refinements

/-! ## 3. Combined Concrete Slice Step & Forward Simulation Theorem -/

/-- Compiled concrete step relation covering the 4-opcode Core slice (Op 6, 7, 16, 17). -/
inductive CompiledCoreSliceStep (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | op6 {c metas signers ix post}
      (hVaultSpl : ∀ k a, c.accts k = some a → IsDexAcct progId a →
        ∃ vA, c.accts (dexOf a).vaultPda = some vA ∧ vA.isInitSplTokenV1)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
      (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleDepositCollateral ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCoreSliceStep progId hCpi c (commitTx c metas signers post)
  | op7 {c metas signers ix post}
      (hVaultSpl : ∀ k a, c.accts k = some a → IsDexAcct progId a →
        ∃ vA, c.accts (dexOf a).vaultPda = some vA ∧ vA.isInitSplTokenV1)
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
      (hNe22 : progId ≠ splToken2022ProgId)
      (hRun : handleWithdrawCollateral ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCoreSliceStep progId hCpi c (commitTx c metas signers post)
  | op16 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleResolveMarket ACC_MEM_LO (serializeTx c metas signers ix progId) = .ok () post) :
      CompiledCoreSliceStep progId hCpi c (commitTx c metas signers post)
  | op17 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleClaimResolved ACC_MEM_LO
        (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledCoreSliceStep progId hCpi c (commitTx c metas signers post)

private theorem lift_vault_spl {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
    (hR : AbsRel progId c w)
    (hV : ∀ k a, c.accts k = some a → IsDexAcct progId a →
      ∃ vA, c.accts (dexOf a).vaultPda = some vA ∧ vA.isInitSplTokenV1) :
    ∀ k d, w.dex k = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal := by
  intro k d hd
  obtain ⟨a, ha, hIs, rfl⟩ := (hR.dexRel k d).mp hd
  obtain ⟨vA, hvLk, hvSpl⟩ := hV k a ha hIs
  exact ⟨vA.splAmount.toNat, (hR.splRel _ _).mpr ⟨vA, hvLk, hvSpl, rfl⟩⟩

/-- Master Layer-1 forward simulation: `CompiledCoreSliceStep ⊑ AbstractCoreStep`. -/
theorem compiled_core_slice_refines (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledCoreSliceStep progId hCpi) AbstractCoreStep := by
  intro c c' w hR hStep
  cases hStep with
  | op6 hV hB hPol hNe22 hRun => exact compiled_op6_refines_abstract hR (lift_vault_spl hR hV) hB hPol hNe22 hRun
  | op7 hV hB hPol hNe22 hRun => exact compiled_op7_refines_abstract hR (lift_vault_spl hR hV) hB hPol hNe22 hRun
  | op16 hB hRun => exact compiled_op16_refines_abstract hR hB hRun
  | op17 hB hRun => exact compiled_op17_refines_abstract hR hB hRun

end Percolator.Verify.AbstractCoreStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreStep."
