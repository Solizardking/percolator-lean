import Percolator.Verify.AbstractResolveDebtKernels
import Percolator.Verify.AbstractExactCoreSpecRefreshLeg
import Percolator.Verify.AbstractResolveDebtT2F0
import Percolator.Verify.AbstractResolveDebtT2E
import Percolator.Verify.AbstractResolveDebtLiqMode0
import LeanSVM.Verify.Hygiene
/-!
# Mode-0 finish of Op 12 (`liquidate`) for `DebtChainInv`, over the keystone tail (Issue #171)

`liq_mode0_finish` has the same statement and the same (step-free) commit lifting as the legacy
`AbstractResolveDebtLiqFinish0.liq_mode0_finish`. The only change: the `mode0Phase` debt step is
`AbstractResolveDebtLiqMode0.mode0_debt`, which is derived from the keystone factorization.
-/
namespace Percolator.Verify.AbstractResolveDebtLiqFinish0
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Math Percolator
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open TypedChainComposition TypedPnlSolvent AbstractResolveFrontedDebt
open AbstractTradeWire1 AbstractTradeWire2 TypedLiqPhases AbstractLiqMode1Base TypedLiqId TypedLiqEnv4
open AbstractKernelInvPfl AbstractMarketSumsTransport AbstractMarketSumsT1 AbstractMarketSumsT2
open AgaveAuto TxCommitFrame
open AbstractResolveDebtBase AbstractResolveDebtSettle AbstractExactCoreSpecSettleFrame
open AbstractResolveDebtKernels AbstractResolveDebtLegOps
open AbstractResolveDebtLegRaw AbstractResolveDebtDmp AbstractResolveDebtClaim AbstractResolveDebtDust
open AbstractResolveDebtSlot AbstractExactCoreSpecRefreshLeg
open AbstractResolveDebtT2FeeA AbstractResolveDebtT2D AbstractResolveDebtT2E AbstractResolveDebtT2F0

/-- Mode-0 liquidation: the tail `mode0Phase` and the commit keep `DebtChainInv`. -/
theorem liq_mode0_finish {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {b : TxSlotBundle c metas signers ix w.progId 7} {pKeys : List Pubkey} {U : Pubkey → Nat}
    {P : DMPCtx c metas signers ix w.progId}
    (pf : PFrame (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (hnd : ∀ j : Fin 7, b.nonDup j = true)
    (inv : DebtChainInv w.progId c pKeys U)
    {ds : List Nat} {feeOut sPost : SvmState} {side : UInt8}
    {rawClose cur i : UInt64}
    (hi : i.toNat < 8) (hSideOr : side = SIDE_LONG ∨ side = SIDE_SHORT)
    (hModeByte : (0 : UInt8) = if 2 ≤ ix.size then byteArrayRead ix 1 else 0)
    (hRoom : StackRoom feeOut 256)
    (hId : DMId (b.sPreCpi hCpi) feeOut (b.dataPtr 0) (b.dataPtr 1) (b.dataPtr 2))
    (FA : DebtFeeAccounting b hCpi feeOut ds)
    (hFindIdx : findLegIdx P.oP (mktOf P.oM).marketId = some i.toNat)
    (hMkI : (legOf P.oP i.toNat).market = b.key 1)
    (hActFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).active ≠ 0)
    (hMkFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).market = b.key 1)
    (hSideFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).side = side)
    (hRawLe : rawClose.toNat ≤ (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).rawBasis.toNat)
    (hSetFee : (Leg.read feeOut (legPtrAt (b.dataPtr 2) i)).entryK =
      Percolator.Core.Kernels.Specs.kSideOf (Market.read feeOut (b.dataPtr 1)) side)
    (hWfFee : ∀ j : UInt64, j.toNat < 8 →
      LegWellFormed w.progId c (Leg.read feeOut (legPtrAt (b.dataPtr 2) j)))
    (hOtherFee : ∀ mk' M', mk' ≠ b.key 1 →
      sideRaw SIDE_LONG (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        sideRaw SIDE_LONG (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      sideRaw SIDE_SHORT (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        sideRaw SIDE_SHORT (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealLong M' (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        unrealLong M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
      unrealShort M' (svmPflLegs mk' feeOut (b.dataPtr 2)) =
        unrealShort M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)))
    (hOkPre1 : MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
      (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++
        progOtherLegs1 w.progId (b.key 1) c pKeys (b.key 2)) (U (b.key 1)))
    (hPreToFee : ∀ ext,
      MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++ ext) (U (b.key 1)) →
      MktDebtOk (Market.read feeOut (b.dataPtr 1)) (svmPflLegs (b.key 1) feeOut (b.dataPtr 2) ++ ext)
        (U (b.key 1) + legUncoveredDebt (mktOf P.oM) (pflOf P.oP) (legOf P.oP i.toNat) +
          refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat)))
    (tail : mode0Phase (b.dataPtr 1) (b.dataPtr 2) i side rawClose cur feeOut = .ok () sPost) :
    let stRec : DebtStepRec :=
      { kind := .live .liquidate, pre := c, post := commitTx c metas signers sPost,
        metas := metas, ix := ix }
    DebtChainInv w.progId (commitTx c metas signers sPost) pKeys
      (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) := by
  intro stRec
  obtain ⟨ident, _, frame, _, _⟩ := mode0_id_frame_gsum pf hi side rawClose cur (hRoom.mono (by omega)) tail
  have hMode0Step : ∀ ext,
      MktDebtOk (Market.read (b.sPreCpi hCpi) (b.dataPtr 1))
        (svmPflLegs (b.key 1) (b.sPreCpi hCpi) (b.dataPtr 2) ++ ext) (U (b.key 1)) →
      MktDebtOk (Market.read sPost (b.dataPtr 1)) (svmPflLegs (b.key 1) sPost (b.dataPtr 2) ++ ext)
        (U (b.key 1) + (legUncoveredDebt (mktOf P.oM) (pflOf P.oP) (legOf P.oP i.toNat) +
          refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat))) ∧
      (∀ j : UInt64, j.toNat < 8 → LegWellFormed w.progId c (Leg.read sPost (legPtrAt (b.dataPtr 2) j))) ∧
      (∀ mk' M', mk' ≠ b.key 1 →
        sideRaw SIDE_LONG (svmPflLegs mk' sPost (b.dataPtr 2)) =
          sideRaw SIDE_LONG (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        sideRaw SIDE_SHORT (svmPflLegs mk' sPost (b.dataPtr 2)) =
          sideRaw SIDE_SHORT (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        unrealLong M' (svmPflLegs mk' sPost (b.dataPtr 2)) =
          unrealLong M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2)) ∧
        unrealShort M' (svmPflLegs mk' sPost (b.dataPtr 2)) =
          unrealShort M' (svmPflLegs mk' (b.sPreCpi hCpi) (b.dataPtr 2))) := by
    intro ext ok0
    have hOkF := hPreToFee ext ok0
    have hRes := AbstractResolveDebtLiqMode0.mode0_debt pf hi side rawClose cur (hRoom.mono (by omega))
      hActFee hMkFee hSideFee hSideOr hRawLe hSetFee tail hOkF hWfFee
    have hOk0 : MktDebtOk (Market.read sPost (b.dataPtr 1)) (svmPflLegs (b.key 1) sPost (b.dataPtr 2) ++ ext)
        (U (b.key 1) + (legUncoveredDebt (mktOf P.oM) (pflOf P.oP) (legOf P.oP i.toNat) +
          refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat))) := by
      have h0 := hRes.1
      rw [Nat.add_assoc] at h0
      exact h0
    refine ⟨hOk0, hRes.2.1, fun mk' M' hNe => ?_⟩
    have h1 := hRes.2.2 mk' M' hNe
    have h2 := hOtherFee mk' M' hNe
    exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
  obtain ⟨_, hWfPPost, hOthPPost⟩ := hMode0Step _ hOkPre1
  have hM1 : metaKeyAt metas 1 = some (b.key 1) := metaKeyAt_bundle b 1
  have hM2 : metaKeyAt metas 2 = some (b.key 2) := metaKeyAt_bundle b 2
  have hUeq : (fun mk => U mk + recUncoveredDebt stRec mk + recSatDebt stRec mk) =
      (fun mk => if mk = b.key 1 then
        U mk + (legUncoveredDebt (mktOf P.oM) (pflOf P.oP) (legOf P.oP i.toNat) +
          refreshSatExcess (mktOf P.oM) (legOf P.oP i.toNat))
      else U mk) := by
    funext mk
    dsimp only [recUncoveredDebt, recSatDebt, stRec]
    rw [← hModeByte, hM1, hM2]
    by_cases hEq : mk = b.key 1
    · rw [hEq]
      simp only [beq_self_eq_true, Bool.and_self, show ((0 : UInt8) == 1) = false by decide,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      dsimp only [acctPairDebt]
      have hM : c.accts (b.key 1) = some P.oM := P.hM
      have hP : c.accts (b.key 2) = some P.oP := P.hP
      rw [hM, hP]
      dsimp only [slotUncoveredDebt, slotSatExcess]
      rw [hFindIdx]
      dsimp only
      rw [hMkI]
      simp only [beq_self_eq_true, ↓reduceIte]
      omega
    · have hF : (some (b.key 1) == some mk) = false := beq_false_of_ne (fun e => hEq (Option.some.inj e).symm)
      simp only [hEq, hF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  rw [hUeq]
  exact debt_commit_mode0 P hnd inv FA
    (frame.weaken fun _ hit => dirty_lift (pflFoot_inDirty b hnd P hit))
    (hId.trans ident) hWfPPost hOthPPost (fun ext ok0 => (hMode0Step ext ok0).1)

end Percolator.Verify.AbstractResolveDebtLiqFinish0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractResolveDebtLiqFinish0."
