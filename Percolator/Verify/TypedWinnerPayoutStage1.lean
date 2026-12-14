import Percolator.Verify.TypedWinnerPayoutSetup
import LeanSVM.Verify.Hygiene

/-!
Stage 1 of the 7-transaction compiled `Core.dispatch` winner payout chain:
`Op 6 DepositCollateral → Op 11 Trade (mode = 0, Open Long/Short at p0) →
tick + Op 4 UpdateOracle (p0 → p1)`, plus the pure `winGain_openedLong` identity.
-/

namespace Percolator.Verify.TypedWinnerPayoutStage1

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.Verify.TypedDepositStep
open Percolator.Verify.TypedDepositChain Percolator.Verify.TypedOracleChain
open Percolator.Verify.TypedTradeChainHelpers Percolator.Verify.TypedTradeOpenCore
open Percolator.Verify.TypedTradeOpenChain Percolator.Verify.TypedWinnerPayoutSetup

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

private theorem m3_record_eq (M0 : Market) (qty fee0 p1 slot1 : UInt64) :
    { openedMkt M0 qty fee0 with
      kLong := (openedMkt M0 qty fee0).kLong + (p1 - (openedMkt M0 qty fee0).markPrice) * K_SCALE
      kShort := (openedMkt M0 qty fee0).kShort - (p1 - (openedMkt M0 qty fee0).markPrice) * K_SCALE
      markPrice := p1, lastOracleSlot := slot1 } =
    { openedMkt M0 qty fee0 with
      kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE
      kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
      markPrice := p1, lastOracleSlot := slot1 } := rfl

/-- Post-state of Stage 1 (`Op 6 Deposit → Op 11 Open → tick + Op 4 Oracle`). -/
structure Stage1Post (K : WinnerStoryKeys) (c0 c3 : Chain)
    (d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 d2 m3 fW2 fS2 tokW1 vlt1 : ChainAcct)
    (principal qty p1 : UInt64) : Prop where
  cdb : ChainDataBounded c3
  slot : c3.slot = c0.slot + 1
  accts : c3.accts K.dexKey = some d2 ∧ c3.accts K.mktKey = some m3 ∧
    c3.accts K.pflWKey = some fW2 ∧ c3.accts K.pflSKey = some fS2 ∧
    c3.accts K.pflCKey = some fC0 ∧ c3.accts K.tokWKey = some tokW1 ∧
    c3.accts K.mintKey = some mnt0 ∧ c3.accts K.vaultKey = some vlt1
  owner : d2.owner = K.pid ∧ m3.owner = K.pid ∧ fW2.owner = K.pid ∧ fS2.owner = K.pid ∧
    tokW1.owner = tokW0.owner ∧ vlt1.owner = vlt0.owner
  size : d2.data.size = Dex.size.toNat ∧ m3.data.size = Market.size.toNat ∧
    fW2.data.size = portfolioLayout.totalSize.toNat ∧ fS2.data.size = portfolioLayout.totalSize.toNat ∧
    tokW1.data.size = tokW0.data.size ∧ vlt1.data.size = vlt0.data.size
  rD : let D0 := Dex.readBytes d0.data
    let M0 := Market.readBytes m0.data
    Dex.readBytes d2.data = openedDex
      { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
      (UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps))
  rM : let M0 := Market.readBytes m0.data
    Market.readBytes m3.data = { openedMkt M0 qty
      (UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)) with
      kLong := M0.kLong + (p1 - M0.markPrice) * K_SCALE
      kShort := M0.kShort - (p1 - M0.markPrice) * K_SCALE
      markPrice := p1, lastOracleSlot := c0.slot + 1 }
  rHW : let M0 := Market.readBytes m0.data
    PortfolioHeader.readBytes fW2.data = openedHdr
      { PortfolioHeader.readBytes fW0.data with capital := principal }
      (UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps))
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm))
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm))
  rLW : let M0 := Market.readBytes m0.data
    portfolioLayout.readSlotBytes fW2.data 0 = openedLeg M0 K.mktKey SIDE_LONG qty
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm))
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm)) c0.slot
  roW : ∀ j, j < 8 → j ≠ 0 → portfolioLayout.readSlotBytes fW2.data j = zeroLeg
  rHS : let M0 := Market.readBytes m0.data
    PortfolioHeader.readBytes fS2.data = openedHdr (PortfolioHeader.readBytes fS0.data)
      (UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps))
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm))
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm))
  rLS : let M0 := Market.readBytes m0.data
    portfolioLayout.readSlotBytes fS2.data 0 = openedLeg M0 K.mktKey SIDE_SHORT qty
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.mmBps M0.minMm))
      (UInt64.ofNat (balMarginNat qty M0.markPrice M0.imBps M0.minMm)) c0.slot
  spl : tokW1.splAmount = tokW0.splAmount - principal ∧ vlt1.splAmount = vlt0.splAmount + principal ∧
    (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
      byteArrayRead tokW1.data off = byteArrayRead tokW0.data off) ∧
    (∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
      byteArrayRead vlt1.data off = byteArrayRead vlt0.data off)

/-- Stage 1 (`Op 6 Deposit → Op 11 Open → tick + Op 4 Oracle`): moves from initial `c0` to
post-oracle state `c3` where winner Long is in-the-money and loser Short is underwater. -/
theorem winner_deposit_open_oracle
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerStoryKeys) {c0 : Chain} {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 : ChainAcct}
    {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (sigS : allowedSigners K.ownerSKey ∧ ¬ isOffCurve K.ownerSKey)
    (sigO : allowedSigners K.oracleKey ∧ ¬ isOffCurve K.oracleKey) :
    ∃ c3 d2 m3 fW2 fS2 tokW1 vlt1,
      AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c3 ∧
      Stage1Post K c0 c3 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 d2 m3 fW2 fS2 tokW1 vlt1 principal qty p1 := by
  have hDist := pre.distinct
  have kn (i j : Nat) (hi : i < 13 := by decide) (hj : j < 13 := by decide) (hne : i ≠ j := by decide) :=
    nodup_getElem_ne hDist (i := i) (j := j) hi hj hne
  have hB1 : AgaveTxBounds c0 (depositMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey) [K.ownerWKey] (depositIx principal) :=
    agaveTxBounds_of_chainDataBounded c0 _ _ _ pre.cdb0 (by simp [depositMetas, MAX_TX_ACCOUNTS])
      (by simp [depositIx_size, PACKET_DATA_SIZE])
  have hDist1 : [K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
      K.tokProgKey].Nodup :=
    nodup_of_map hDist (idxs := [⟨0, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩,
      ⟨9, by simp⟩, ⟨10, by simp⟩, ⟨11, by simp⟩, ⟨12, by simp⟩]) (by simp)
  obtain ⟨t1, _, hSt1, hFr1, d1, fW1, tokW1, vlt1, hd1, hfW1, htok1, hvlt1,
      od1, ofW1, otok1, ovlt1, sd1, sfW1, stok1, svlt1, rD1, rHW1, rLW1, aTok1, aVlt1, bTok1, bVlt1⟩ :=
    op6_depositCollateral_constructive c0 K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey d0 fW0 tokW0 mnt0 vlt0 principal hB1 hDist1 pre.hd pre.hfW pre.htokW
      pre.hmnt pre.hvlt ⟨pre.owner.1, pre.owner.2.2.1⟩ ⟨pre.size.1, pre.size.2.2.1⟩
      ⟨pre.magic.1, pre.magic.2.2.1⟩ pre.linked.2.2.1 pre.depFits.1 pre.depFits.2
      (by
        rw [pre.winStartCap0, UInt64.toNat_zero, Nat.zero_add]
        exact UInt64.toNat_lt_size principal) pre.depSpl
  obtain ⟨c1, hc1Eq⟩ : ∃ c1, c1 = commitTx c0 (depositMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey
      K.mintKey K.vaultKey K.tokProgKey) [K.ownerWKey] t1 := ⟨_, rfl⟩
  rw [← hc1Eq] at hd1 hfW1 htok1 hvlt1 hFr1
  have hTr1 : AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c0 c1 :=
    .single (hc1Eq.symm ▸ hSt1 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW)
  have hc1 := cdb_update4 pre.cdb0 pre.hd pre.hfW pre.htokW pre.hvlt hd1 hfW1 htok1 hvlt1 sd1 sfW1 stok1 svlt1 hFr1
  have hSlot1 : c1.slot = c0.slot := (congrArg Chain.slot hc1Eq).trans (commitTx_slot _ _ _ _)
  have rHW1' : PortfolioHeader.readBytes fW1.data =
      { PortfolioHeader.readBytes fW0.data with capital := principal } := by
    rw [rHW1, pre.winStartCap0, UInt64.zero_add]
  have hm1 : c1.accts K.mktKey = some m0 := (hFr1 K.mktKey (kn 1 0) (kn 1 3) (kn 1 9) (kn 1 11)).trans pre.hm
  have hfS1 : c1.accts K.pflSKey = some fS0 := (hFr1 K.pflSKey (kn 5 0) (kn 5 3) (kn 5 9) (kn 5 11)).trans pre.hfS
  have hfC1 : c1.accts K.pflCKey = some fC0 := (hFr1 K.pflCKey (kn 7 0) (kn 7 3) (kn 7 9) (kn 7 11)).trans pre.hfC
  have hmnt1 : c1.accts K.mintKey = some mnt0 :=
    (hFr1 K.mintKey (kn 10 0) (kn 10 3) (kn 10 9) (kn 10 11)).trans pre.hmnt
  have hB2 : AgaveTxBounds c1 (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflSKey K.ownerSKey)
      [K.ownerWKey, K.ownerSKey] (tradeIx 0 qty (Market.readBytes m0.data).markPrice) :=
    agaveTxBounds_of_chainDataBounded c1 _ _ _ hc1 (by simp [tradeMetas, MAX_TX_ACCOUNTS])
      (by simp [tradeIx_size, PACKET_DATA_SIZE])
  have hDist2 : [K.dexKey, K.mktKey, K.pflWKey, K.ownerWKey, K.pflSKey, K.ownerSKey].Nodup :=
    nodup_of_map hDist (idxs := [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩,
      ⟨4, by simp⟩, ⟨5, by simp⟩, ⟨6, by simp⟩]) (by simp)
  obtain ⟨t2, _, hSt2, hFr2, d2, m2, fW2, fS2, hd2, hm2, hfW2, hfS2,
      od2, om2, ofW2, ofS2, sd2, sm2, sfW2, sfS2, rD2, rM2, rHW2, rHS2, rLW2, rLS2, roW2, _⟩ :=
    op11_trade_open_constructive c1 K.pid K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflSKey K.ownerSKey
      d1 m0 fW1 fS0 qty hB2 hDist2 hd1 hm1 hfW1 hfS1 ⟨od1, pre.owner.2.1, ofW1, pre.owner.2.2.2.1⟩
      ⟨sd1.trans pre.size.1, pre.size.2.1, sfW1.trans pre.size.2.2.1, pre.size.2.2.2.1⟩
      ⟨(congrArg Dex.magic rD1).trans pre.magic.1, pre.magic.2.1,
        (congrArg PortfolioHeader.magic rHW1').trans pre.magic.2.2.1, pre.magic.2.2.2.1⟩
      ⟨pre.linked.1, (congrArg PortfolioHeader.dex rHW1').trans pre.linked.2.2.1, pre.linked.2.2.2.2.1,
        (congrArg PortfolioHeader.owner rHW1').trans pre.linked.2.2.2.1, pre.linked.2.2.2.2.2.1⟩
      (UInt64.le_trans (UInt64.le_of_lt pre.pxBounds.1) pre.pxBounds.2)
      (fun j hj => (rLW1 j hj).trans (pre.flatW j hj)) pre.flatS
      (by
        rw [rD1, rHW1', hSlot1]
        exact pre.openOk)
  obtain ⟨c2, hc2Eq⟩ : ∃ c2, c2 = commitTx c1
      (tradeMetas K.dexKey K.mktKey K.pflWKey K.ownerWKey K.pflSKey K.ownerSKey)
      [K.ownerWKey, K.ownerSKey] t2 := ⟨_, rfl⟩
  rw [← hc2Eq] at hd2 hm2 hfW2 hfS2 hFr2
  have hTr2 : AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c1 c2 :=
    .single (hc2Eq.symm ▸ hSt2 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW sigS)
  have hc2 := cdb_update4 hc1 hd1 hm1 hfW1 hfS1 hd2 hm2 hfW2 hfS2 sd2 sm2 sfW2 sfS2 hFr2
  have hSlot2 : c2.slot = c0.slot := ((congrArg Chain.slot hc2Eq).trans (commitTx_slot _ _ _ _)).trans hSlot1
  let c2t : Chain := { c2 with slot := c0.slot + 1 }
  have hTick : AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c2 c2t :=
    .single (.tick (by
      rw [hSlot2]
      change c0.slot.toNat ≤ (c0.slot + 1).toNat
      rw [u64_add_toNat_noWrap pre.slotLt]
      omega) rfl)
  have hB3 : AgaveTxBounds c2t (updateOracleMetas K.mktKey K.oracleKey) [K.oracleKey] (updateOracleIx p1) :=
    agaveTxBounds_of_chainDataBounded c2t _ _ _ (cdb_tick hc2) (by simp [updateOracleMetas, MAX_TX_ACCOUNTS])
      (by simp [updateOracleIx_size, PACKET_DATA_SIZE])
  have hSlotGt3 : (Market.readBytes m2.data).lastOracleSlot < c2t.slot := by
    rw [rM2]
    change (Market.readBytes m0.data).lastOracleSlot < c0.slot + 1
    rw [pre.mktUnfunded.2.2.2.2]
    exact UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_add_toNat_noWrap pre.slotLt]
      exact Nat.lt_succ_self _)
  obtain ⟨t3, _, hSt3, ⟨m3, hm3, om3, sm3, rM3⟩, hFr3⟩ :=
    op4_updateOracle_up_constructive c2t K.pid K.mktKey K.oracleKey m2 p1 hB3 (kn 1 2) hm2 om2
      (sm2.trans pre.size.2.1) ((congrArg Market.magic rM2).trans pre.magic.2.1)
      ((congrArg Market.status rM2).trans pre.openOk.active)
      ((congrArg Market.oracleAuth rM2).trans pre.linked.2.1) hSlotGt3
      (by
        rw [rM2]
        exact pre.pxBounds.1) pre.pxBounds.2
      ⟨by
          rw [rM2]
          exact pre.openOk.qtyPos, (congrArg Market.oiLong rM2).trans (congrArg Market.rawBasisLong rM2).symm⟩
      ⟨by
          rw [rM2]
          exact pre.openOk.qtyPos, (congrArg Market.oiShort rM2).trans (congrArg Market.rawBasisShort rM2).symm⟩
      ((congrArg Market.fundingCfg rM2).trans pre.openOk.noFund)
      (by
        rw [rM2]
        exact ⟨pre.oracleClamp.1, pre.oracleClamp.2.1⟩)
      (by
        rw [rM2]
        simpa [openedMkt] using pre.oracleClamp.2.2)
      (by
        rw [rM2]
        exact pre.oracleK)
  obtain ⟨c3, hc3Eq⟩ : ∃ c3, c3 = commitTx c2t (updateOracleMetas K.mktKey K.oracleKey) [K.oracleKey] t3 := ⟨_, rfl⟩
  rw [← hc3Eq] at hm3 hFr3
  have hTr3 : AT K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard c2t c3 :=
    .single (hc3Eq.symm ▸ hSt3 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigO)
  have hc3 : ChainDataBounded c3 := cdb_update1 (cdb_tick hc2) hm2 hm3 sm3 hFr3
  refine ⟨c3, d2, m3, fW2, fS2, tokW1, vlt1, hTr1.trans (hTr2.trans (hTick.trans hTr3)),
    { cdb := hc3
      slot := (congrArg Chain.slot hc3Eq).trans (commitTx_slot _ _ _ _)
      accts := ⟨(hFr3 K.dexKey (kn 0 1)).trans hd2, hm3, (hFr3 K.pflWKey (kn 3 1)).trans hfW2,
        (hFr3 K.pflSKey (kn 5 1)).trans hfS2,
        (hFr3 K.pflCKey (kn 7 1)).trans ((hFr2 K.pflCKey (kn 7 0) (kn 7 1) (kn 7 3) (kn 7 5)).trans hfC1),
        (hFr3 K.tokWKey (kn 9 1)).trans ((hFr2 K.tokWKey (kn 9 0) (kn 9 1) (kn 9 3) (kn 9 5)).trans htok1),
        (hFr3 K.mintKey (kn 10 1)).trans ((hFr2 K.mintKey (kn 10 0) (kn 10 1) (kn 10 3) (kn 10 5)).trans hmnt1),
        (hFr3 K.vaultKey (kn 11 1)).trans ((hFr2 K.vaultKey (kn 11 0) (kn 11 1) (kn 11 3) (kn 11 5)).trans hvlt1)⟩
      owner := ⟨od2, om3, ofW2, ofS2, otok1, ovlt1⟩
      size := ⟨sd2.trans (sd1.trans pre.size.1), sm3.trans (sm2.trans pre.size.2.1),
        sfW2.trans (sfW1.trans pre.size.2.2.1), sfS2.trans pre.size.2.2.2.1, stok1, svlt1⟩
      rD := by rw [rD2, rD1]
      rM := by
        rw [rM3, rM2]
        exact m3_record_eq (Market.readBytes m0.data) qty _ p1 (c0.slot + 1)
      rHW := by rw [rHW2, rHW1']
      rLW := by rw [rLW2, hSlot1]
      roW := roW2
      rHS := rHS2
      rLS := by rw [rLS2, hSlot1]
      spl := ⟨aTok1, aVlt1, bTok1, bVlt1⟩ }⟩

#print axioms winGain_openedLong
#print axioms winner_deposit_open_oracle

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutStage1."

end Percolator.Verify.TypedWinnerPayoutStage1
