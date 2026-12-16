/-
  Percolator.Verify.AbstractCoreTradeOps
  Abstract Core trading & liquidation operational semantics (`AbstractTradeOp`,
  `AbstractTradeStep`) and Layer-1 refinement theorems connecting compiled Core
  handlers (Op 10 `refreshLeg`, Op 11 `trade`, Op 12 `liquidate`, Op 23
  `tradeWithMatcher`) to `AbstractTradeStep` under `AbsRel`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreHelpers
import Percolator.Verify.AbstractCoreTradeBridge
import Percolator.Verify.AbstractCoreLiqBridge
import Percolator.Verify.AbstractCoreOp10Op11
import Percolator.Verify.AbstractCoreOp23
import Percolator.Verify.AbstractBufferShortfallKernels
import Percolator.Verify.TypedLiqCrossState
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreTradeOps

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Core.Kernels.Specs (minU)
open Percolator.Core.Kernels.Specs.InvMkt Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire3
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreTradeBridge
open Percolator.Verify.AbstractCoreLiqBridge Percolator.Verify.AbstractCoreOp10Op11
open Percolator.Verify.AbstractCoreOp23 Percolator.Verify.AbstractBufferShortfallKernels
open Percolator.Verify.TypedLiqCrossState

/-! ## 1. Abstract Trading & Liquidation Operations -/

/-- Trading & liquidation Core opcode slice modeled in Layer 2 (Op 10, 11, 12, 23). -/
inductive AbstractTradeOp where
  | refreshLeg (dexKey mktKey pflKey : Pubkey)
  | trade (dexKey mktKey pflLKey pflSKey : Pubkey)
  | liquidate (dexKey mktKey vicKey vaultKey : Pubkey) (isTakeover : Bool) (fee : UInt64)
  | tradeWithMatcher (dexKey takerKey lpKey ctxKey : Pubkey) (mktKeys : List Pubkey)

/-- Exact typed state transition for Op 10 (`RefreshLeg`). -/
def RefreshLegStep (dexKey mktKey pflKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  ∃ d d' m m' p p',
    w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios pflKey = some p ∧
    m.dex = dexKey ∧ p.hdr.dex = dexKey ∧
    (MktGlobalInv m → DexBucketsConserved d → KeepsInv d m d' m') ∧
    m'.dex = m.dex ∧ p'.hdr.dex = p.hdr.dex ∧
    m'.buffer = m.buffer ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid ∧
    p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
      p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
    w' = { w with
      dex := mapUpdate w.dex dexKey d'
      markets := mapUpdate w.markets mktKey m'
      portfolios := mapUpdate w.portfolios pflKey p' }

/-- Exact typed state transition for Op 11 (`Trade`). -/
def TradeOpStep (dexKey mktKey pflLKey pflSKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  ∃ d d' m m' pL pL' pS pS',
    w.dex dexKey = some d ∧ w.markets mktKey = some m ∧
    w.portfolios pflLKey = some pL ∧ w.portfolios pflSKey = some pS ∧
    pflLKey ≠ pflSKey ∧ pL.hdr.dex = dexKey ∧ pS.hdr.dex = dexKey ∧
    DexPres d d' ∧ MktPres m m' ∧
    pL'.hdr.dex = pL.hdr.dex ∧ pS'.hdr.dex = pS.hdr.dex ∧
    m'.buffer = m.buffer ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid ∧
    pL'.hdr.capital.toNat + pL'.hdr.totalLockedMm.toNat +
      pS'.hdr.capital.toNat + pS'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
      pL.hdr.capital.toNat + pL.hdr.totalLockedMm.toNat +
      pS.hdr.capital.toNat + pS.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
    w' = { w with
      dex := mapUpdate w.dex dexKey d'
      markets := mapUpdate w.markets mktKey m'
      portfolios := mapUpdate (mapUpdate w.portfolios pflLKey pL') pflSKey pS' }

/-- Exact typed state transition for Op 12 (`Liquidate`), constraining BOTH sides of the
    SPL fee transfer (`vaultBal' = vaultBal - fee`, `liqBal' = liqBal + fee`) when `fee > 0`. -/
def LiquidateStep (dexKey mktKey vicKey vaultKey : Pubkey) (isTakeover : Bool) (fee : UInt64)
    (w w' : AbstractWorld) : Prop :=
  ∃ d d' m m' pV pV' pfls' spl',
    w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios vicKey = some pV ∧
    m.dex = dexKey ∧ pV.hdr.dex = dexKey ∧ d.vaultPda = vaultKey ∧
    (MktGlobalInv m → DexBucketsConserved d →
      MktGlobalInv m' ∧ DexBucketsConserved d' ∧ mktFrozenFields m' = mktFrozenFields m ∧
      d'.quoteMint = d.quoteMint ∧ d'.vaultPda = d.vaultPda ∧
      d'.vaultBalance.toNat + fee.toNat = d.vaultBalance.toNat) ∧
    m'.dex = m.dex ∧ pV'.hdr.dex = pV.hdr.dex ∧
    ((pfls' = mapUpdate w.portfolios vicKey pV' ∧
        pV'.hdr.capital.toNat + pV'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
          pV.hdr.capital.toNat + pV.hdr.totalLockedMm.toNat + d'.totalCapital.toNat) ∨
      ∃ kQ pQ pQ', kQ ≠ vicKey ∧ w.portfolios kQ = some pQ ∧ pQ.hdr.dex = dexKey ∧
        pQ'.hdr.dex = pQ.hdr.dex ∧ pfls' = mapUpdate (mapUpdate w.portfolios vicKey pV') kQ pQ' ∧
        pV'.hdr.capital.toNat + pV'.hdr.totalLockedMm.toNat +
          pQ'.hdr.capital.toNat + pQ'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
          pV.hdr.capital.toNat + pV.hdr.totalLockedMm.toNat +
          pQ.hdr.capital.toNat + pQ.hdr.totalLockedMm.toNat + d'.totalCapital.toNat) ∧
    ((fee = 0 ∧ spl' = w.splBalances) ∨
      (0 < fee.toNat ∧
        ∃ liqTokKey vBal lBal, liqTokKey ≠ vaultKey ∧ w.splBalances vaultKey = some vBal ∧
          (∀ s, w.splBalances liqTokKey = some s → s = lBal) ∧
          fee.toNat ≤ vBal ∧ lBal + fee.toNat < 2 ^ 64 ∧
          spl' = mapUpdate (mapUpdate w.splBalances vaultKey (vBal - fee.toNat))
            liqTokKey (lBal + fee.toNat))) ∧
    (∃ (legIdx : Fin 8) (sf : UInt64),
      (isTakeover = true → sf = 0) ∧
      (pV.legs legIdx).marketId = m.marketId ∧
      SettlementExact m pV.hdr (pV.legs legIdx) sf ∧ ChargeEffect m m' sf) ∧
    w' = { w with
      dex := mapUpdate w.dex dexKey d'
      markets := mapUpdate w.markets mktKey m'
      portfolios := pfls'
      splBalances := spl' }

/-- Exact typed state transition for Op 23 (`TradeWithMatcher`). -/
def TradeWithMatcherStep (dexKey takerKey lpKey ctxKey : Pubkey) (mktKeys : List Pubkey)
    (w w' : AbstractWorld) : Prop :=
  ∃ d d' pT pT' pL pL' mktUpds spl',
    w.dex dexKey = some d ∧ w.portfolios takerKey = some pT ∧ w.portfolios lpKey = some pL ∧
    takerKey ≠ lpKey ∧ pT.hdr.dex = dexKey ∧ pL.hdr.dex = dexKey ∧
    w.splBalances ctxKey = none ∧ (∀ k, k ≠ ctxKey → spl' k = w.splBalances k) ∧
    DexPres d d' ∧ pT'.hdr.dex = pT.hdr.dex ∧ pL'.hdr.dex = pL.hdr.dex ∧
    pT'.hdr.capital.toNat + pT'.hdr.totalLockedMm.toNat +
      pL'.hdr.capital.toNat + pL'.hdr.totalLockedMm.toNat + d.totalCapital.toNat =
      pT.hdr.capital.toNat + pT.hdr.totalLockedMm.toNat +
      pL.hdr.capital.toNat + pL.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧
    mktUpds.map Prod.fst = mktKeys ∧ mktKeys.Nodup ∧
    (∀ kv ∈ mktUpds, ∃ m, w.markets kv.1 = some m ∧ MktPres m kv.2 ∧
      kv.2.buffer = m.buffer ∧ kv.2.cumBadDebtPaid = m.cumBadDebtPaid) ∧
    w' = { w with
      dex := mapUpdate w.dex dexKey d'
      markets := mapUpdateList w.markets mktUpds
      portfolios := mapUpdate (mapUpdate w.portfolios takerKey pT') lpKey pL'
      splBalances := spl' }

/-- Exact typed state transition for each opcode in `AbstractTradeOp`. -/
def AbstractTradeOpStep : AbstractTradeOp → AbstractWorld → AbstractWorld → Prop
  | .refreshLeg kD kM kP, w, w' => RefreshLegStep kD kM kP w w'
  | .trade kD kM kL kS, w, w' => TradeOpStep kD kM kL kS w w'
  | .liquidate kD kM kV kVa isTk fee, w, w' => LiquidateStep kD kM kV kVa isTk fee w w'
  | .tradeWithMatcher kD kT kL kC mks, w, w' => TradeWithMatcherStep kD kT kL kC mks w w'

/-- Inductive step relation over the 4-opcode trading & liquidation Core slice. -/
inductive AbstractTradeStep (w w' : AbstractWorld) : Prop where
  | mk (op : AbstractTradeOp) (step : AbstractTradeOpStep op w w')

/-- Liquidation-mode-tagged trading step (`some isTk` iff Op 12 `liquidate`, `none` otherwise). -/
inductive AbstractTradeTaggedStep (liqMode : Option Bool) (w w' : AbstractWorld) : Prop where
  | mk {op : AbstractTradeOp}
      (hTag : (match op with | .liquidate _ _ _ _ isTk _ => some isTk | _ => none) = liqMode)
      (step : AbstractTradeOpStep op w w') : AbstractTradeTaggedStep liqMode w w'

/-! ## 2. Layer-1 Refinement Theorems (Compiled Handlers ⊑ AbstractTradeStep) -/

section Refinements
variable {progId : Pubkey} {c : AccountDb} {w : AbstractWorld}
  {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
  {hCpi : VerifyCpiHandler} {post : SvmState}

/-- **Op 10 Refinement (`RefreshLeg`)**: compiled `handleRefreshLeg` refines
    `AbstractTradeOp.refreshLeg` under `AbsRel`. -/
theorem compiled_op10_refines_abstract (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractTradeTaggedStep none w w' := by
  obtain ⟨kD, kM, kP, d, d', m, m', p, p', hR', hD, hM, hP, hMD, hPD, hK, hMD', hPD', hBuf, hBd, hCr, _⟩ :=
    refresh_commit_effect hR hB hRun
  exact ⟨_, hR', .mk (op := .refreshLeg kD kM kP) rfl
    ⟨d, d', m, m', p, p', hD, hM, hP, hMD, hPD, hK, hMD', hPD', hBuf, hBd, hCr, rfl⟩⟩

/-- **Op 11 Refinement (`Trade`)**: compiled `handleTrade` refines
    `AbstractTradeOp.trade` under `AbsRel`. -/
theorem compiled_op11_refines_abstract (hR : AbsRel progId c w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractTradeTaggedStep none w w' := by
  obtain ⟨kD, kM, kL, kS, d, d', m, m', pL, pL', pS, pS', hR', hD, hM, hL, hS, hNe, hLD, hSD, hDP, hMP,
    hLD', hSD', hBuf, hBd, hCr, _⟩ := trade_commit_effect hR hB hRun
  exact ⟨_, hR', .mk (op := .trade kD kM kL kS) rfl
    ⟨d, d', m, m', pL, pL', pS, pS', hD, hM, hL, hS, hNe, hLD, hSD, hDP, hMP, hLD', hSD', hBuf, hBd, hCr, rfl⟩⟩

/-- Targeted Op 12 (`liquidate`) step pinned to market `kM`, victim `kV`, and mode `isTk`. -/
inductive AbstractLiqStep (kM kV : Pubkey) (isTk : Bool) (w w' : AbstractWorld) : Prop where
  | mk {kD kVa : Pubkey} {fee : UInt64}
      (step : AbstractTradeOpStep (.liquidate kD kM kV kVa isTk fee) w w') :
      AbstractLiqStep kM kV isTk w w'

/-- **Op 12 Refinement (`Liquidate`)** at the transaction's `metas[1]`/`metas[2]` keys. -/
theorem compiled_op12_refines_at (hR : AbsRel progId c w)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧
      AbstractLiqStep (metaKeyOrZero metas 1) (metaKeyOrZero metas 2) (decide (liqIxMode ix = 1)) w w' := by
  obtain ⟨kD, kM, kV, kVa, fee, d, d', m, m', pV, pV', pfls', spl', hR',
    hD, hM, hV, hMD, hVD, hDV, hK, hMD', hVD', hP2, hSpl, hBD, rfl, rfl, _, _⟩ :=
    liq_commit_effect hR hVaultSpl hB hPol hRun
  exact ⟨_, hR', .mk ⟨d, d', m, m', pV, pV', pfls', spl', hD, hM, hV, hMD, hVD, hDV, hK, hMD', hVD',
    hP2, hSpl, hBD, rfl⟩⟩

/-- **Op 12 Refinement (`Liquidate`)**: compiled `handleLiquidate` refines
    `AbstractTradeOp.liquidate` under `AbsRel`. -/
theorem compiled_op12_refines_abstract (hR : AbsRel progId c w)
    (hVaultSpl : ∀ d, w.dex (metaKeyOrZero metas 0) = some d → ∃ vBal, w.splBalances d.vaultPda = some vBal)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧
      AbstractTradeTaggedStep (some (decide (liqIxMode ix = 1))) w w' := by
  obtain ⟨w', hR', ⟨hOp⟩⟩ := compiled_op12_refines_at hR hVaultSpl hB hPol hRun
  exact ⟨w', hR', .mk (op := .liquidate _ (metaKeyOrZero metas 1) (metaKeyOrZero metas 2) _
    (decide (liqIxMode ix = 1)) _) rfl hOp⟩

/-- **Op 23 Refinement (`TradeWithMatcher`)**: compiled `handleTradeWithMatcher` refines
    `AbstractTradeOp.tradeWithMatcher` under `AbsRel`. -/
theorem compiled_op23_refines_abstract (hR : AbsRel progId c w)
    (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
    (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
    ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ AbstractTradeTaggedStep none w w' := by
  obtain ⟨kD, kT, kL, kC, mktUpds, d, d', pT, pT', pL, pL', spl', hR',
    hD, hT, hL, hNe, hTD, hLD, hCNone, hSplNe, hDP, hTD', hLD', hCr, hNd, hMkts, _⟩ :=
    matcher_commit_effect hR hB hPol hRun
  exact ⟨_, hR', .mk (op := .tradeWithMatcher kD kT kL kC (mktUpds.map Prod.fst)) rfl
    ⟨d, d', pT, pT', pL, pL', mktUpds, spl', hD, hT, hL, hNe, hTD, hLD, hCNone, hSplNe, hDP, hTD', hLD', hCr,
      rfl, hNd, hMkts, rfl⟩⟩

end Refinements

/-! ## 3. Combined Concrete Trade Slice Step & Forward Simulation -/

/-- Compiled concrete step relation covering Op 10, Op 11, Op 12, and Op 23. -/
inductive CompiledTradeSliceStep (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    AccountDb → AccountDb → Prop where
  | op10 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleRefreshLeg ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledTradeSliceStep progId hCpi c (commitTx c metas signers post)
  | op11 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hRun : handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledTradeSliceStep progId hCpi c (commitTx c metas signers post)
  | op12 {c metas signers ix post} (hV : SingleDexHasVaultSpl progId c (metaKeyOrZero metas 0))
      (hB : AgaveTxBounds c metas signers ix) (hPol : CpiPolicyAgave progId hCpi)
      (hRun : handleLiquidate ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledTradeSliceStep progId hCpi c (commitTx c metas signers post)
  | op23 {c metas signers ix post} (hB : AgaveTxBounds c metas signers ix)
      (hPol : CpiPolicyAgave progId hCpi)
      (hRun : handleTradeWithMatcher ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) :
      CompiledTradeSliceStep progId hCpi c (commitTx c metas signers post)

/-- Master Layer-1 forward simulation: `CompiledTradeSliceStep ⊑ AbstractTradeStep`. -/
theorem compiled_trade_slice_refines (progId : Pubkey) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledTradeSliceStep progId hCpi) AbstractTradeStep := by
  intro c c' w hR hStep
  cases hStep with
  | op10 hB hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op10_refines_abstract hR hB hRun
    exact ⟨w', hR', .mk _ hOp⟩
  | op11 hB hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op11_refines_abstract hR hB hRun
    exact ⟨w', hR', .mk _ hOp⟩
  | op12 hV hB hPol hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ :=
      compiled_op12_refines_abstract hR (lift_single_vault_spl hR hV) hB hPol hRun
    exact ⟨w', hR', .mk _ hOp⟩
  | op23 hB hPol hRun =>
    obtain ⟨w', hR', ⟨_, hOp⟩⟩ := compiled_op23_refines_abstract hR hB hPol hRun
    exact ⟨w', hR', .mk _ hOp⟩

end Percolator.Verify.AbstractCoreTradeOps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreTradeOps."
