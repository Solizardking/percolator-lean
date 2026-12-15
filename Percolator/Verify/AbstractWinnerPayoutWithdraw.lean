import Percolator.Verify.AbstractWinnerPayoutGeneralRealize
import LeanSVM.Verify.Hygiene

/-!
Stage C of the 7-transaction compiled `Core.dispatch` winner payout chain:
executes Op 7 `WithdrawCollateral` (PDA-signed SPL Token `TransferChecked` CPI) from an
independently supplied qualifying post-realize `STATUS_ACTIVE` state `c6`, paying exact
`payout = principal - openFee + pnl` back into winner's SPL token account `K.tokWKey`.
-/

namespace Percolator.Verify.AbstractWinnerPayoutWithdraw

open LeanSVM LeanSVM.Verify LeanSVM.Math LeanSVM.Verify.MathSpecs LeanSVM.Input
open LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedGeneralLiveness Percolator.Verify.TypedLiqMultiLegCover
open Percolator.Verify.TypedLiqMultiLegFinal Percolator.Verify.TypedWindDownAndLiveness
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedLiveWinnerRealize Percolator.Verify.TypedTradeChainHelpers
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedTradeCloseStep
open Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedWinnerPayoutSetup Percolator.Verify.TypedWinnerPayoutBytes Percolator.Verify.TypedExactTrace
open Percolator.Verify.AbstractWinnerPayoutData Percolator.Verify.AbstractWinnerPayoutGeneralRealize

/-- Structured Stage C (`Op 7 WithdrawCollateral`, PDA-signed SPL `TransferChecked` CPI):
retains exact `CompiledTxStep` (`signers = [ownerWKey]`, `op = IxOp.withdrawCollateral`,
`Core.dispatch = .ok () t`, `commitTx`) from any independently supplied qualifying `c6`. -/
theorem stageC_withdraw_exact_step
    {isOffCurve : IsOffCurvePda} {isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop}
    {matcherIxGuard : ByteArray → Prop}
    (K : WinnerStoryKeys) {c0 c6 : Chain}
    {d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 d6 fW6 tokW1 vlt1 : ChainAcct}
    {principal qty p1 : UInt64}
    (pre : WinnerStoryPre K c0 d0 m0 fW0 fS0 fC0 tokW0 mnt0 vlt0 principal qty p1)
    (sigW : allowedSigners K.ownerWKey ∧ ¬ isOffCurve K.ownerWKey)
    (hc6 : ChainDataBounded c6) (hd6 : c6.accts K.dexKey = some d6)
    (hfW6 : c6.accts K.pflWKey = some fW6) (htok6 : c6.accts K.tokWKey = some tokW1)
    (hmnt6 : c6.accts K.mintKey = some mnt0) (hvlt6 : c6.accts K.vaultKey = some vlt1)
    (od6 : d6.owner = K.pid) (ofW6 : fW6.owner = K.pid)
    (otok1 : tokW1.owner = tokW0.owner) (ovlt1 : vlt1.owner = vlt0.owner)
    (sd6 : d6.data.size = Dex.size.toNat) (sfW6 : fW6.data.size = portfolioLayout.totalSize.toNat)
    (stok1 : tokW1.data.size = tokW0.data.size) (svlt1 : vlt1.data.size = vlt0.data.size)
    (hD6Cap : let D0 := Dex.readBytes d0.data
      let M0 := Market.readBytes m0.data
      let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
      let closeFee := UInt64.ofNat (tradeFeeNat qty p1 M0.tradeFeeBps)
      (Dex.readBytes d6.data).totalCapital = (closedDex (openedDex
        { D0 with vaultBalance := D0.vaultBalance + principal, totalCapital := D0.totalCapital + principal }
        openFee) closeFee).totalCapital)
    (hD6Vb : (Dex.readBytes d6.data).vaultBalance = (Dex.readBytes d0.data).vaultBalance + principal)
    (hD6Meta : (Dex.readBytes d6.data).magic = MAGIC_DEX ∧
      (Dex.readBytes d6.data).quoteMint = K.mintKey ∧
      (Dex.readBytes d6.data).vaultPda = K.vaultKey ∧
      (Dex.readBytes d6.data).decimals = (Dex.readBytes d0.data).decimals ∧
      (Dex.readBytes d6.data).vaultBump = (Dex.readBytes d0.data).vaultBump)
    (hHW6 : let M0 := Market.readBytes m0.data
      let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
      let pnl := UInt64.ofNat (qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat)
      PortfolioHeader.readBytes fW6.data = { PortfolioHeader.readBytes fW0.data with
        capital := (principal - openFee) + pnl, totalLockedMm := 0, totalMm := 0, totalIm := 0 })
    (hFlat6 : ∀ j, j < 8 → portfolioLayout.readSlotBytes fW6.data j = zeroLeg)
    (aTok1 : tokW1.splAmount = tokW0.splAmount - principal)
    (aVlt1 : vlt1.splAmount = vlt0.splAmount + principal)
    (bTok1 : ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
      byteArrayRead tokW1.data off = byteArrayRead tokW0.data off)
    (bVlt1 : ∀ off, off < 165 → (off < 64 ∨ 72 ≤ off) →
      byteArrayRead vlt1.data off = byteArrayRead vlt0.data off) :
    let M0 := Market.readBytes m0.data
    let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
    let pnl := UInt64.ofNat (qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat)
    let payout := (principal - openFee) + pnl
    ∃ cFinal dFinal fWFinal tokWFinal vltFinal,
      CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard
        (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey K.tokProgKey)
        [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral c6 cFinal ∧
      cFinal.accts K.dexKey = some dFinal ∧ cFinal.accts K.pflWKey = some fWFinal ∧
      cFinal.accts K.tokWKey = some tokWFinal ∧ cFinal.accts K.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = (tokW0.splAmount - principal) + payout ∧
      tokWFinal.splAmount.toNat + openFee.toNat = tokW0.splAmount.toNat + pnl.toNat ∧
      vltFinal.splAmount = (vlt0.splAmount + principal) - payout := by
  dsimp only
  let D0 := Dex.readBytes d0.data
  let M0 := Market.readBytes m0.data
  let openFee := UInt64.ofNat (tradeFeeNat qty M0.markPrice M0.tradeFeeBps)
  let closeFee := UInt64.ofNat (tradeFeeNat qty p1 M0.tradeFeeBps)
  let pnl := UInt64.ofNat (qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat)
  let payout := (principal - openFee) + pnl
  have hPnlNat : pnl.toNat = qty.toNat * ((p1 - M0.markPrice) * K_SCALE).toNat / (POS_SCALE * K_SCALE).toNat :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.exactPnl.2.1)
  have hOpenFeeNat : openFee.toNat = tradeFeeNat qty M0.markPrice M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.openOk.feeFit)
  have hCloseFeeNat : closeFee.toNat = tradeFeeNat qty p1 M0.tradeFeeBps :=
    UInt64.toNat_ofNat'.trans (Nat.mod_eq_of_lt pre.closeBuyer.2.2.2.1)
  have hCapSub : (principal - openFee).toNat = principal.toNat - openFee.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hOpenFeeNat.symm ▸ pre.openOk.capLGeFee))
  have hPayoutNat : payout.toNat = principal.toNat - openFee.toNat + pnl.toNat := by
    have hFit : (principal - openFee).toNat + pnl.toNat < 2 ^ 64 := by
      rw [hCapSub, hOpenFeeNat, hPnlNat]
      exact pre.payoutFits.2.1
    rw [u64_add_toNat_noWrap hFit, hCapSub]
  have hDist7 : [K.dexKey, K.pflWKey, K.ownerWKey, K.tokWKey, K.mintKey, K.vaultKey,
      K.tokProgKey].Nodup :=
    nodup_of_map pre.distinct (idxs := [⟨0, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩,
      ⟨9, by simp⟩, ⟨10, by simp⟩, ⟨11, by simp⟩, ⟨12, by simp⟩]) (by simp)
  have hB7 : AgaveTxBounds c6 (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey) [K.ownerWKey] (withdrawIx payout) :=
    agaveTxBounds_of_chainDataBounded c6 _ _ _ hc6 (by simp [withdrawMetas, MAX_TX_ACCOUNTS])
      (by simp [withdrawIx_size, PACKET_DATA_SIZE])
  have hD6TotCapNat : (Dex.readBytes d6.data).totalCapital.toNat =
      D0.totalCapital.toNat + principal.toNat - 2 * openFee.toNat - closeFee.toNat := by
    rw [hD6Cap]
    exact d4_totCap_toNat pre.depFits.2 (by
      have hAdd := u64_add_toNat_noWrap pre.depFits.2
      rw [hOpenFeeNat, ← hAdd]
      exact pre.openOk.totCapGe2Fee) (by
        rw [hCloseFeeNat]
        exact pre.closeBuyer.2.2.2.2.2.1)
  have hVlt1Bal : vlt1.splAmount.toNat = vlt0.splAmount.toNat + principal.toNat := by
    rw [aVlt1, u64_add_toNat_noWrap pre.depSpl.vaultNoOv]
  have hTok1Bal : tokW1.splAmount.toNat = tokW0.splAmount.toNat - principal.toNat := by
    rw [aTok1, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr pre.depSpl.srcBal)]
  obtain ⟨t7, hDisp7, hSt7, _, d7, fW7, vlt7, tokW7, hd7, hfW7, hvlt7, htok7,
      _, _, _, _, _, _, _, _, _, _, hCap7, hVlt7Amt, hTok7Amt⟩ :=
    op7_withdraw_constructive c6 K.pid K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey
      K.vaultKey K.tokProgKey d6 fW6 tokW1 mnt0 vlt1 (withdrawIx payout) payout hB7 hDist7
      hd6 hfW6 htok6 hmnt6 hvlt6 (withdrawIx_op payout) (by simp [withdrawIx_size])
      (withdrawIx_amount payout) (by
        rw [hPayoutNat, hOpenFeeNat, hPnlNat]
        exact pre.payoutFits.1)
      ⟨od6, ofW6⟩ ⟨sd6, sfW6⟩
      ⟨hD6Meta.1, (congrArg PortfolioHeader.magic hHW6).trans pre.magic.2.2.1⟩
      ⟨(congrArg PortfolioHeader.dex hHW6).trans pre.linked.2.2.1,
        (congrArg PortfolioHeader.owner hHW6).trans pre.linked.2.2.2.1⟩
      pre.depSpl.tokId hD6Meta.2.1 hD6Meta.2.2.1
      (fun j hj => Or.inl (by
        change (portfolioLayout.readSlotBytes fW6.data j.toNat).active = 0
        rw [hFlat6 j.toNat hj]
        rfl))
      (by
        change payout.toNat ≤ (PortfolioHeader.readBytes fW6.data).capital.toNat
        rw [hHW6]
        exact Nat.le_refl _)
      (by
        change ((PortfolioHeader.readBytes fW6.data).capital.toNat - payout.toNat) +
          (PortfolioHeader.readBytes fW6.data).totalLockedMm.toNat < 2 ^ 64
        rw [hHW6]
        change (payout.toNat - payout.toNat) + (0 : UInt64).toNat < 2 ^ 64
        rw [Nat.sub_self, UInt64.toNat_zero]
        decide)
      (by
        change (PortfolioHeader.readBytes fW6.data).totalIm.toNat ≤ _
        rw [hHW6]
        exact Nat.zero_le _)
      (by
        rw [hD6TotCapNat, hPayoutNat, hOpenFeeNat, hCloseFeeNat, hPnlNat]
        exact pre.payoutFits.2.2.1)
      (by
        change payout.toNat ≤ (Dex.readBytes d6.data).vaultBalance.toNat
        rw [hD6Vb, u64_add_toNat_noWrap pre.depFits.1, hPayoutNat, hOpenFeeNat, hPnlNat]
        exact pre.payoutFits.2.2.2.1)
      ⟨ovlt1.trans pre.depSpl.splOwn.1, pre.depSpl.splOwn.2.1, otok1.trans pre.depSpl.splOwn.2.2⟩
      ⟨svlt1.trans pre.depSpl.splSz.1, pre.depSpl.splSz.2.1, stok1.trans pre.depSpl.splSz.2.2⟩
      pre.depSpl.mintInit (pre.depSpl.mintDec.trans hD6Meta.2.2.2.1.symm)
      ((bVlt1 108 (by decide) (Or.inr (by decide))).trans pre.depSpl.vaultSt)
      ((bTok1 108 (by decide) (Or.inr (by decide))).trans pre.depSpl.srcSt)
      ((byteArrayReadPubkey_congr fun j hj => bVlt1 (0 + j) (by omega) (Or.inl (by omega))).trans pre.depSpl.vaultMint)
      ((byteArrayReadPubkey_congr fun j hj => bTok1 (0 + j) (by omega) (Or.inl (by omega))).trans pre.depSpl.srcMint)
      ((byteArrayReadU32_congr fun j hj => bVlt1 (109 + j) (by omega) (Or.inr (by omega))).trans pre.depSpl.vaultNN)
      ((byteArrayReadU32_congr fun j hj => bTok1 (109 + j) (by omega) (Or.inr (by omega))).trans pre.depSpl.srcNN)
      ((byteArrayReadPubkey_congr fun j hj => bVlt1 (32 + j) (by omega) (Or.inl (by omega))).trans pre.vltPda.2.2.1)
      (by
        rw [hVlt1Bal, hPayoutNat, hOpenFeeNat, hPnlNat]
        exact pre.payoutFits.2.2.2.2.1)
      (by
        rw [hTok1Bal, hPayoutNat, hOpenFeeNat, hPnlNat]
        exact pre.payoutFits.2.2.2.2.2)
      (by
        change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT K.dexKey (Dex.readBytes d6.data).vaultBump) _ = _
        rw [hD6Meta.2.2.2.2]
        exact pre.vltPda.1)
      pre.vltPda.2.1
      (fun hTag => by
        rw [byteArrayReadU32_congr fun j hj => bVlt1 (72 + j) (by omega) (Or.inr (by omega))] at hTag
        rw [byteArrayReadPubkey_congr fun j hj => bVlt1 (76 + j) (by omega) (Or.inr (by omega))]
        exact pre.vltPda.2.2.2 hTag)
  obtain ⟨c7, hc7Eq⟩ : ∃ c7, c7 = commitTx c6 (withdrawMetas K.dexKey K.pflWKey K.ownerWKey
      K.tokWKey K.mintKey K.vaultKey K.tokProgKey) [K.ownerWKey] t7 := ⟨_, rfl⟩
  rw [← hc7Eq] at hd7 hfW7 hvlt7 htok7
  have hStep7 : CompiledTxStep K.pid isOffCurve isProgPda allowedSigners allowedInboundPdas
      matcherIxGuard (withdrawMetas K.dexKey K.pflWKey K.ownerWKey K.tokWKey K.mintKey K.vaultKey
        K.tokProgKey) [K.ownerWKey] (withdrawIx payout) IxOp.withdrawCollateral c6 c7 :=
    ⟨hc7Eq.symm ▸ hSt7 isOffCurve isProgPda allowedSigners allowedInboundPdas matcherIxGuard sigW,
      hB7, by simp [withdrawIx_size], withdrawIx_op payout, ⟨t7, hDisp7, hc7Eq⟩⟩
  have hNetSpl : tokW7.splAmount.toNat + openFee.toNat = tokW0.splAmount.toNat + pnl.toNat := by
    rw [hTok7Amt, u64_add_toNat_noWrap (by
      rw [hTok1Bal, hPayoutNat, hOpenFeeNat, hPnlNat]
      exact pre.payoutFits.2.2.2.2.2), hTok1Bal, hPayoutNat]
    have hFeeLe : openFee.toNat ≤ principal.toNat := hOpenFeeNat.symm ▸ pre.openOk.capLGeFee
    have hPriLe := pre.depSpl.srcBal
    omega
  refine ⟨c7, d7, fW7, tokW7, vlt7, hStep7, hd7, hfW7, htok7, hvlt7, ?_,
    hTok7Amt.trans (congrArg (· + payout) aTok1), hNetSpl,
    hVlt7Amt.trans (congrArg (· - payout) aVlt1)⟩
  have hCap7' : (PortfolioHeader.readBytes fW7.data).capital =
      (PortfolioHeader.readBytes fW6.data).capital - payout := hCap7
  rw [hCap7', hHW6]
  exact UInt64.sub_self _

/-- Complete creation-compatible `WinnerStoryPre` witness on `concreteTypedWorld`
(`principal = 1000`, `qty = POS_SCALE`, `p0 = 1000`, `p1 = 1020`, `tradeFeeBps = 100`,
`openFee = 10`, `realisedPnL = 20`, `payout = 1010`). -/
theorem wStoryPre :
    WinnerStoryPre wKeys wChain wDexAcct wMktAcct wPflWAcct wPflSAcct wPflCAcct
      wTokWAcct wMintAcct wVltAcct 1000 POS_SCALE 1020 where
  distinct := wDistinct
  cdb0 := wCdb0
  slotLt := by decide
  hd := wChain_accts.1
  hm := wChain_accts.2.1
  hfW := wChain_accts.2.2.1
  hfS := wChain_accts.2.2.2.1
  hfC := wChain_accts.2.2.2.2.1
  htokW := wChain_accts.2.2.2.2.2.1
  hmnt := wChain_accts.2.2.2.2.2.2.1
  hvlt := wChain_accts.2.2.2.2.2.2.2
  owner := ⟨rfl, rfl, rfl, rfl, rfl⟩
  size := ⟨wSparse_size 136 _, wSparse_size 464 _, wSparse_size 976 _, wSparse_size 976 _, wSparse_size 976 _⟩
  magic := by
    rw [wDex_read, wMkt_read, wPflW_read, wPflS_read, wPflC_read]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  linked := by
    rw [wMkt_read, wPflW_read, wPflS_read, wPflC_read]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  flatW := wPfl_flat concreteTypedWorld.dexKey wOwnerW 0
  flatS := wPfl_flat concreteTypedWorld.dexKey wOwnerS 500
  flatC := wPfl_flat concreteTypedWorld.dexKey wOwnerC 500
  winStartCap0 := by
    rw [wPflW_read]
    rfl
  mktUnfunded := by
    rw [wMkt_read]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  pxBounds := by
    rw [wMkt_read]
    decide
  depFits := by
    rw [wDex_read]
    decide
  depSpl := wDepSpl
  vltPda := wVltPda
  openOk := by
    rw [wDex_read, wMkt_read, wPflW_read, wPflS_read]
    exact ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩, rfl, by decide, by decide, by decide, by decide,
      by decide, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
  oracleClamp := by
    rw [wMkt_read]
    decide
  oracleK := by
    rw [wMkt_read]
    decide
  exactPnl := by
    rw [wMkt_read]
    decide
  closeBuyer := by
    rw [wDex_read, wMkt_read, wPflC_read]
    decide
  loserSolvent := by
    rw [wDex_read, wMkt_read, wPflS_read]
    decide
  payoutFits := by
    rw [wDex_read, wMkt_read, wVlt_spl, wTokW_spl]
    decide

#print axioms stageC_withdraw_exact_step
#print axioms wStoryPre

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutWithdraw."

end Percolator.Verify.AbstractWinnerPayoutWithdraw
