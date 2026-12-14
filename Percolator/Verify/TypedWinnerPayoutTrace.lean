import Percolator.Verify.TypedWinnerPayoutSetup
import Percolator.Verify.TypedExactTrace
import LeanSVM.Verify.Hygiene

/-!
Structured exact trace witnesses for the 7-transaction compiled `Core.dispatch` winner payout
chain, retaining every transaction's exact account metas, signer list (including `signers = []`
for both permissionless Op 10 steps), instruction bytes, opcode byte, `Core.dispatch = .ok () t`,
and intermediate `commitTx` chains, with direct projections to `ProgramAgaveTrace` (`AT`).
-/

namespace Percolator.Verify.TypedWinnerPayoutTrace

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core.Kernels
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedMultiMarketOutageExit (refreshIx)
open Percolator.Verify.TypedDepositStep (depositMetas depositIx)
open Percolator.Verify.TypedOracleChain (updateOracleMetas updateOracleIx)
open Percolator.Verify.TypedTradeChainHelpers (tradeMetas tradeIx)
open Percolator.Verify.TypedWinnerPayoutSetup (WinnerStoryKeys)
open Percolator.Verify.TypedExactTrace

/-- Exact structured trace of Stage 1: Op 6 Deposit (`[ownerW]`) → Op 11 Open (`[ownerW, ownerS]`)
→ slot tick → Op 4 UpdateOracle (`[oracle]`). -/
def Stage1Trace
    (K : WinnerStoryKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop)
    (principal qty p0 p1 : UInt64) (c0 c3 : Chain) : Prop :=
  ∃ c1 c2 c2t,
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (depositMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
      [K.ownerWKey] (depositIx principal) IxOp.depositCollateral c0 c1 ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflSKey K.ownerSKey)
      [K.ownerWKey, K.ownerSKey] (tradeIx 0 qty p0) IxOp.trade c1 c2 ∧
    CompiledTickStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      c2 c2t ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (updateOracleMetas K.mktKey K.oracleKey) [K.oracleKey] (updateOracleIx p1)
      IxOp.updateOracle c2t c3

theorem Stage1Trace.toAT
    {K : WinnerStoryKeys} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {principal qty p0 p1 : UInt64} {c0 c3 : Chain}
    (h : Stage1Trace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      principal qty p0 p1 c0 c3) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c3 := by
  obtain ⟨_, _, _, h1, h2, hT, h3⟩ := h
  exact h1.toAT.trans (h2.toAT.trans (hT.toAT.trans h3.toAT))

/-- Exact structured trace of Stage A: Stage 1 followed by Op 11 Close mode 2
(`[ownerW, ownerC]`). -/
def StageATrace
    (K : WinnerStoryKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop)
    (principal qty p0 p1 : UInt64) (c0 cClose : Chain) : Prop :=
  ∃ c3,
    Stage1Trace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      principal qty p0 p1 c0 c3 ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflCKey K.ownerCKey)
      [K.ownerWKey, K.ownerCKey] (tradeIx 2 qty p1) IxOp.trade c3 cClose

theorem StageATrace.toAT
    {K : WinnerStoryKeys} {isOffCurve : IsOffCurvePda}
    {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    {principal qty p0 p1 : UInt64} {c0 cClose : Chain}
    (h : StageATrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      principal qty p0 p1 c0 cClose) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cClose := by
  obtain ⟨_, h1, h4⟩ := h
  exact h1.toAT.trans h4.toAT

/-- Exact structured trace of the full 7-transaction compiled `Core.dispatch` winner payout chain
(plus clock tick):
  1. Op 6 `DepositCollateral` (`signers = [ownerWKey]`)
  2. Op 11 `Trade mode 0` (`signers = [ownerWKey, ownerSKey]`)
  3. Clock tick + Op 4 `UpdateOracle` (`signers = [oracleKey]`)
  4. Op 11 `Trade mode 2` (`signers = [ownerWKey, ownerCKey]`)
  5. Op 10 `RefreshLeg` on loser (`signers = []`, permissionless)
  6. Op 10 `RefreshLeg` on winner (`signers = []`, permissionless)
  7. Op 7 `WithdrawCollateral` (`signers = [ownerWKey]`). -/
def WinnerPayoutExactTrace
    (K : WinnerStoryKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop)
    (principal qty p0 p1 payout : UInt64) (c0 cClose cRealized cFinal : Chain) : Prop :=
  StageATrace K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
    principal qty p0 p1 c0 cClose ∧
  ∃ c5,
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (op17Metas K.dexKey K.mktKey K.pflSKey) [] refreshIx IxOp.refreshLeg cClose c5 ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (op17Metas K.dexKey K.mktKey K.pflWKey) [] refreshIx IxOp.refreshLeg c5 cRealized ∧
    CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
      (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
      [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral cRealized cFinal

theorem WinnerPayoutExactTrace.toAT_stageA
    {K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard principal qty p0 p1
      payout c0 cClose cRealized cFinal}
    (h : WinnerPayoutExactTrace K isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard principal qty p0 p1 payout c0 cClose cRealized cFinal) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cClose :=
  h.1.toAT

theorem WinnerPayoutExactTrace.toAT_stageB
    {K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard principal qty p0 p1
      payout c0 cClose cRealized cFinal}
    (h : WinnerPayoutExactTrace K isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard principal qty p0 p1 payout c0 cClose cRealized cFinal) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cClose cRealized := by
  obtain ⟨_, _, h5, h6, _⟩ := h
  exact h5.toAT.trans h6.toAT

theorem WinnerPayoutExactTrace.toAT_stageC
    {K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard principal qty p0 p1
      payout c0 cClose cRealized cFinal}
    (h : WinnerPayoutExactTrace K isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard principal qty p0 p1 payout c0 cClose cRealized cFinal) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard cRealized cFinal := by
  obtain ⟨_, _, _, _, h7⟩ := h
  exact h7.toAT

theorem WinnerPayoutExactTrace.toAT_all
    {K isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard principal qty p0 p1
      payout c0 cClose cRealized cFinal}
    (h : WinnerPayoutExactTrace K isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard principal qty p0 p1 payout c0 cClose cRealized cFinal) :
    AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 cFinal :=
  h.toAT_stageA.trans (h.toAT_stageB.trans h.toAT_stageC)

theorem winGain_openedLong {M0 : Market} {mktKey : Pubkey}
    {qty mm0 im0 slot0 p1 fee0 : UInt64} (hTot0 : M0.totalPosPnl = 0)
    (hUp : M0.markPrice < p1) (hDiff : (p1 - M0.markPrice).toNat * K_SCALE.toNat < 2 ^ 64)
    (hKL : M0.kLong.toNat + (p1 - M0.markPrice).toNat * K_SCALE.toNat < 2 ^ 64)
    (hPnlLt : qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat < 2 ^ 64) :
    let deltaK := (p1 - M0.markPrice) * K_SCALE
    let M3 := { openedMkt M0 qty fee0 with
      kLong := M0.kLong + deltaK, kShort := M0.kShort - deltaK
      markPrice := p1, lastOracleSlot := slot0 + 1 }
    let LW := openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0
    LW.entryK < M3.kLong ∧
    winGain LW M3 = UInt64.ofNat (qty.toNat * deltaK.toNat / (POS_SCALE * K_SCALE).toNat) := by
  dsimp only
  have hDiffPos : 0 < (p1 - M0.markPrice).toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hUp)]
    exact Nat.sub_pos_of_lt (UInt64.lt_iff_toNat_lt.mp hUp)
  have hDK : ((p1 - M0.markPrice) * K_SCALE).toNat = (p1 - M0.markPrice).toNat * K_SCALE.toNat :=
    (UInt64.toNat_mul ..).trans (Nat.mod_eq_of_lt hDiff)
  have hDKPos : 0 < ((p1 - M0.markPrice) * K_SCALE).toNat :=
    hDK.symm ▸ Nat.mul_pos hDiffPos (by decide)
  have hKLAdd : (M0.kLong + (p1 - M0.markPrice) * K_SCALE).toNat =
      M0.kLong.toNat + ((p1 - M0.markPrice) * K_SCALE).toNat :=
    u64_add_toNat_noWrap (hDK.symm ▸ hKL)
  have hLt : M0.kLong < M0.kLong + (p1 - M0.markPrice) * K_SCALE :=
    UInt64.lt_iff_toNat_lt.mpr (by omega)
  refine ⟨hLt, ?_⟩
  unfold winGain winRawGain satAddGain
  have hKs : TypedGeneralLiveness.kSideOf (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0)
      { openedMkt M0 qty fee0 with
        kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE
        kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
        markPrice := p1, lastOracleSlot := slot0 + 1 } =
      M0.kLong + (p1 - M0.markPrice) * K_SCALE := rfl
  rw [hKs]
  change (if M0.kLong < M0.kLong + (p1 - M0.markPrice) * K_SCALE then _ else 0) = _
  rw [ite_eq_left hLt]
  have hSub : (M0.kLong + (p1 - M0.markPrice) * K_SCALE) - M0.kLong = (p1 - M0.markPrice) * K_SCALE :=
    UInt64.toNat_inj.mp ((UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hLt)).trans
      (by rw [hKLAdd]
          exact Nat.add_sub_cancel_left _ _))
  have hM3Tot : ({ openedMkt M0 qty fee0 with
      kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE
      kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
      markPrice := p1, lastOracleSlot := slot0 + 1 }).totalPosPnl = 0 := hTot0
  rw [show (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0).rawBasis = qty from rfl,
    show (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0).entryK = M0.kLong from rfl,
    show (openedLeg M0 mktKey SIDE_LONG qty mm0 im0 slot0).posPnl = 0 from rfl,
    hM3Tot, hSub, UInt64.sub_zero, Nat.min_eq_right (Nat.le_sub_one_of_lt hPnlLt)]
  dsimp only
  rw [show (if (0xFFFFFFFFFFFFFFFF : UInt64) < 0xFFFFFFFFFFFFFFFF then
      (0xFFFFFFFFFFFFFFFF : UInt64) else 0xFFFFFFFFFFFFFFFF) = 0xFFFFFFFFFFFFFFFF from by decide]
  split
  · rfl
  · rename_i hNlt
    apply UInt64.toNat_inj.mp
    have hMax : (0xFFFFFFFFFFFFFFFF : UInt64).toNat = 2 ^ 64 - 1 := rfl
    have hNotLt : ¬ (UInt64.ofNat (qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat /
        (POS_SCALE * K_SCALE).toNat)).toNat < (0xFFFFFFFFFFFFFFFF : UInt64).toNat :=
      fun hlt => hNlt (UInt64.lt_iff_toNat_lt.mpr hlt)
    rw [hMax, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hPnlLt] at hNotLt ⊢
    omega

#print axioms Stage1Trace.toAT
#print axioms StageATrace.toAT
#print axioms WinnerPayoutExactTrace.toAT_all
#print axioms winGain_openedLong

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutTrace."

end Percolator.Verify.TypedWinnerPayoutTrace
