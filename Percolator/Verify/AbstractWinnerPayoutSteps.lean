import Percolator.Verify.AbstractWinnerPayoutStageA
import LeanSVM.Verify.Hygiene

/-!
Stage B (`Op 10 RefreshLeg` loser -> `Op 10 RefreshLeg` winner, both `signers = []`) and Stage C
(`Op 7 WithdrawCollateral`, PDA-signed SPL `TransferChecked` CPI, `payout = 1010`) on the concrete
post-close state from `winner_concrete_stageA`, assembling `WinnerPayoutExactTrace` and all
post-close/post-realize/post-withdraw readbacks.
-/

namespace Percolator.Verify.AbstractWinnerPayoutSteps

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness LeanSVM.Verify.MathSpecs LeanSVM.Input
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedWindDownAndLiveness Percolator.Verify.TypedWindDownLosingLeg
open Percolator.Verify.TypedWindDownTrace Percolator.Verify.TypedGeneralLiveness
open Percolator.Verify.TypedLiqMultiLegExists Percolator.Verify.TypedLiqMultiLegFinal
open Percolator.Verify.TypedLiveRefresh Percolator.Verify.TypedLiveWinnerRealize
open Percolator.Verify.TypedLiveWinnerLosersSeq Percolator.Verify.TypedLiveWinnerSeq
open Percolator.Verify.TypedMultiMarketOutageExit Percolator.Verify.TypedWinnerPayoutSetup
open Percolator.Verify.TypedWinnerPayoutBytes Percolator.Verify.TypedExactTrace
open Percolator.Verify.AbstractWinnerPayoutData Percolator.Verify.AbstractWinnerPayoutStageA

/-- Exact structured trace of the full 7-transaction compiled `Core.dispatch` winner payout chain. -/
def WinnerPayoutExactTrace (K : WinnerStoryKeys) (isOffCurve : IsOffCurvePda)
    (isProgPda allowedSigners allowedInboundPdas : Pubkey → Prop)
    (matcherIxGuard : ByteArray → Prop) (principal qty p0 p1 payout : UInt64)
    (c0 cClose cRealized cFinal : Chain) : Prop :=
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

private def wD5Rec : Dex :=
  { wD4Rec with totalCapital := wD4Rec.totalCapital - 20, totalResidual := wD4Rec.totalResidual + 20 }
private def wM5Rec : Market := { wM4Rec with realizedPool := 20 }
private def wD6Rec : Dex :=
  { wD5Rec with totalResidual := wD5Rec.totalResidual - 20, totalCapital := wD5Rec.totalCapital + 20 }
private def wM6Rec : Market := { wM5Rec with realizedPool := 0, totalPosPnl := 0 }
private def wHW6Rec : PortfolioHeader := { wHW4Rec with capital := 1010 }
private def wLS2Mk : Leg := { wLS2Rec with entryK := K_ZERO - 20 * K_SCALE }

private theorem wSolD_eq : solventD wD4Rec wHS2Rec wLS2Rec wM4Rec = wD5Rec := by decide
private theorem wSolM_eq : solventM wHS2Rec wLS2Rec wM4Rec = wM5Rec := by decide
private theorem wRelD_eq : realizeD wD5Rec wM5Rec 20 = wD6Rec := by decide
private theorem wRelM_eq : realizeM wM5Rec 20 = wM6Rec := by decide

private theorem wStageB_pre_facts :
    (wD4Rec.magic = MAGIC_DEX ∧ wM4Rec.magic = MAGIC_MARKET ∧ wHS2Rec.magic = MAGIC_PORTFOLIO) ∧
    (wM4Rec.dex = wKeys.dexKey ∧ wHS2Rec.dex = wKeys.dexKey) ∧
    (wLS2Rec.active ≠ 0 ∧ wLS2Rec.marketId = wM4Rec.marketId ∧ wLS2Rec.market = wMkt) ∧
    wLS2Rec.side ≠ SIDE_FLAT ∧ 0 < wLS2Rec.rawBasis.toNat ∧ LiveMarket wM4Rec wLS2Rec ∧
    legShortfallNat wHS2Rec wLS2Rec wM4Rec = 0 ∧ LiveFits wD4Rec wM4Rec wHS2Rec wLS2Rec ∧
    kSideOf wLS2Rec wM4Rec < wLS2Rec.entryK ∧ wLS2Rec.posPnl.toNat ≤ legLossNat wLS2Rec wM4Rec ∧
    (wD5Rec.magic = MAGIC_DEX ∧ wM5Rec.magic = MAGIC_MARKET ∧ wHW4Rec.magic = MAGIC_PORTFOLIO) ∧
    (wM5Rec.dex = wKeys.dexKey ∧ wHW4Rec.dex = wKeys.dexKey) ∧ wM5Rec.status = STATUS_ACTIVE ∧
    (wLW4Rec.active ≠ 0 ∧ wLW4Rec.marketId = wM5Rec.marketId ∧ wLW4Rec.market = wMkt ∧
      wLW4Rec.side = SIDE_FLAT ∧ wLW4Rec.rawBasis = 0 ∧ wLW4Rec.cachedMm = 0 ∧
      wLW4Rec.cachedIm = 0 ∧ wLW4Rec.lockedMm = 0) ∧
    wM5Rec.totalPosPnl.toNat ≤ wM5Rec.realizedPool.toNat ∧
    PayoutFits wD5Rec wM5Rec wHW4Rec wLW4Rec.posPnl := by
  have hLF : LiveFits wD4Rec wM4Rec wHS2Rec wLS2Rec := by
    refine ⟨fun _ => ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
      ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide,
        by decide, by decide, by decide, by decide⟩, fun D' M' H' r hPay => ?_⟩
    have hMP0 : markedPnl wLS2Rec wM4Rec = 0 := by decide
    have hMM : markedM wHS2Rec wLS2Rec wM4Rec = wM5Rec := by decide
    have hMH : markedH wHS2Rec wLS2Rec wM4Rec = { wHS2Rec with capital := wHS2Rec.capital - 20 } := by
      decide
    have hML : markedL wHS2Rec wLS2Rec wM4Rec = wLS2Mk := by decide
    rw [hMP0, hMM, hMH] at hPay
    rw [hML]
    cases hPay
    all_goals exact ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, ⟨by decide, by decide, by decide, by decide⟩,
    by decide, hLF, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, fun _ => by decide, fun _ => by decide, fun _ => by decide,
      by decide, by decide, by decide, by decide⟩⟩

private theorem wD6_wd_facts :
    wD6Rec.magic = MAGIC_DEX ∧ wHW6Rec.magic = MAGIC_PORTFOLIO ∧ wHW6Rec.dex = wKeys.dexKey ∧
    wHW6Rec.owner = wKeys.ownerWKey ∧ wD6Rec.quoteMint = wKeys.mintKey ∧ wD6Rec.vaultPda = wKeys.vaultKey ∧
    (1010 : UInt64).toNat ≤ wHW6Rec.capital.toNat ∧
    (wHW6Rec.capital.toNat - (1010 : UInt64).toNat) + wHW6Rec.totalLockedMm.toNat < 2 ^ 64 ∧
    wHW6Rec.totalIm.toNat ≤ (wHW6Rec.capital.toNat - (1010 : UInt64).toNat) + wHW6Rec.totalLockedMm.toNat ∧
    (1010 : UInt64).toNat ≤ wD6Rec.totalCapital.toNat ∧ (1010 : UInt64).toNat ≤ wD6Rec.vaultBalance.toNat ∧
    byteArrayRead wMintAcct.data 44 = wD6Rec.decimals ∧
    pdaDerive (pda3SeedsBytes TAG_DEX_VAULT wKeys.dexKey wD6Rec.vaultBump) (pubkeyToBytes wKeys.pid) =
      pubkeyToBytes wKeys.vaultKey :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide +kernel, concreteTypedWorld.hVaultDerived⟩

/-- Closed concrete 7-transaction compiled `Core.dispatch` execution from `wChain` to `cFinal`. -/
theorem winner_concrete_full :
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      WinnerPayoutExactTrace wKeys concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True) 1000 POS_SCALE 1000 1020 1010 wChain cClose
        cRealized cFinal ∧
      cClose.accts wMkt = some m4 ∧ cClose.accts wPflW = some fW4 ∧
      (Market.readBytes m4.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m4.data).realizedPool = 0 ∧ (Market.readBytes m4.data).maxFrontBps = 0 ∧
      (Market.readBytes m4.data).totalPosPnl = 20 ∧ (PortfolioHeader.readBytes fW4.data).capital = 990 ∧
      (portfolioLayout.readSlotBytes fW4.data 0).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW4.data 0).posPnl = 20 ∧
      cRealized.accts wMkt = some m6 ∧ cRealized.accts wPflW = some fW6 ∧
      (Market.readBytes m6.data).status = STATUS_ACTIVE ∧ (Market.readBytes m6.data).realizedPool = 0 ∧
      (Market.readBytes m6.data).totalPosPnl = 0 ∧ (PortfolioHeader.readBytes fW6.data).capital = 1010 ∧
      portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
      cFinal.accts concreteTypedWorld.dexKey = some dFinal ∧ cFinal.accts wPflW = some fWFinal ∧
      cFinal.accts wTokW = some tokWFinal ∧ cFinal.accts concreteTypedWorld.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = 2010 ∧ vltFinal.splAmount = 990 := by
  have kn (i j : Nat) (hi : i < 13 := by decide) (hj : j < 13 := by decide)
      (hne : i ≠ j := by decide) := nodup_getElem_ne wDistinct (i := i) (j := j) hi hj hne
  obtain ⟨c4, d4, m4, fW4, fS2, tokW1, vlt1, hTrA, hc4, _, hd4, hm4, hfW4, hfS4, htok4, hmnt4,
      hvlt4, od4, om4, ofW4, ofS2, otok1, ovlt1, sd4, sm4, sfW4, sfS2, stok1, svlt1,
      rD4, rM4, rHW4, rLW4, roW4, rHS2, rLS2, aTok1, aVlt1, bTok1, bVlt1⟩ := winner_concrete_stageA
  obtain ⟨hMg4, hLk4, hTg4, hSd4, hRk4, hLv4, hNb4, hFt4, hLsK, hLsB,
      hMg5, hLk5, hAct5, hTg5, hFd5, hPF5⟩ := wStageB_pre_facts
  have hRecS : RefreshRecords wKeys.dexKey wKeys.mktKey wD4Rec wM4Rec fS2 0 :=
    ⟨rHS2.symm ▸ hMg4, rHS2.symm ▸ hLk4, by decide, fun _ h => absurd h (Nat.not_lt_zero _),
      rLS2.symm ▸ hTg4, rLS2.symm ▸ hSd4, rLS2.symm ▸ hRk4, rLS2.symm ▸ hLv4,
      rHS2.symm ▸ rLS2.symm ▸ hNb4, rHS2.symm ▸ rLS2.symm ▸ hFt4⟩
  have hLosers : SolventLosersReady wKeys.pid wKeys.dexKey wKeys.mktKey c4 (Dex.readBytes d4.data)
      (Market.readBytes m4.data) [(wKeys.pflSKey, 0)] wD5Rec wM5Rec :=
    .cons (kn 5 0) (kn 5 1) (by simp) hfS4 ofS2 sfS2 (rD4 ▸ rM4 ▸ hRecS)
      (rM4 ▸ rLS2.symm ▸ hLsK) (rM4 ▸ rLS2.symm ▸ hLsB)
      (by rw [UInt64.toNat_zero, rHS2, rLS2, rD4, rM4, wSolD_eq, wSolM_eq]
          exact .nil wD5Rec wM5Rec)
  obtain ⟨c6, d6, m6, fW6, hSeqB, hc6, _, hd6, hm6, hfW6, od6, _, ofW6, sd6, _, sfW6,
      rD6, rM6, _, rHW6, rLW6, roW6, hFr6⟩ :=
    permissionless_live_realize_flat_winner_exact_seq (isOffCurve := concreteTypedWorld.isOffCurve)
      (isProgPda := fun k => k = concreteTypedWorld.vaultKey)
      (allowedSigners := concreteTypedWorld.allowedSigners)
      (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
      (idxW := 0) ⟨kn 0 1, kn 3 0, kn 3 1, fun h => absurd (List.mem_singleton.mp h) (kn 3 5), hLosers,
        hc4, hd4, hm4, hfW4, ⟨od4, om4, ofW4⟩, ⟨sd4, sm4, sfW4⟩,
        ⟨hMg5.1, hMg5.2.1, rHW4.symm ▸ hMg5.2.2⟩, ⟨hLk5.1, rHW4.symm ▸ hLk5.2⟩, hAct5,
        by decide, fun _ h => absurd h (Nat.not_lt_zero _),
        by rw [UInt64.toNat_zero, rLW4]
           exact hTg5, Or.inl hFd5, by rw [UInt64.toNat_zero, rHW4, rLW4]
                                       exact hPF5⟩
  cases hSeqB with
  | cons hStep5 hTail5 =>
    cases hTail5 with
    | cons hStep6 hNil6 =>
      cases hNil6
      rename_i c5
      have hLW4Pos : wLW4Rec.posPnl = 20 := by decide
      have rD6' : Dex.readBytes d6.data = wD6Rec := by rw [rD6, UInt64.toNat_zero, rLW4, hLW4Pos, wRelD_eq]
      have rM6' : Market.readBytes m6.data = wM6Rec := by rw [rM6, UInt64.toNat_zero, rLW4, hLW4Pos, wRelM_eq]
      have rHW6' : PortfolioHeader.readBytes fW6.data = wHW6Rec := by
        rw [rHW6, UInt64.toNat_zero, rHW4, rLW4, hLW4Pos]
        rfl
      have hFlat6 : ∀ j, j < 8 → portfolioLayout.readSlotBytes fW6.data j = zeroLeg := by
        intro j hj
        by_cases h0 : j = 0
        · rw [h0, ← UInt64.toNat_zero, rLW6]
        · exact (roW6 j hj h0).trans (roW4 j hj h0)
      have htok6 := (hFr6 wKeys.tokWKey (kn 9 0) (kn 9 1) (kn 9 3)
        (fun h => absurd (List.mem_singleton.mp h) (kn 9 5))).trans htok4
      have hmnt6 := (hFr6 wKeys.mintKey (kn 10 0) (kn 10 1) (kn 10 3)
        (fun h => absurd (List.mem_singleton.mp h) (kn 10 5))).trans hmnt4
      have hvlt6 := (hFr6 wKeys.vaultKey (kn 11 0) (kn 11 1) (kn 11 3)
        (fun h => absurd (List.mem_singleton.mp h) (kn 11 5))).trans hvlt4
      have hDist7 := nodup_of_map wDistinct (idxs := [⟨0, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩,
        ⟨9, by simp⟩, ⟨10, by simp⟩, ⟨11, by simp⟩, ⟨12, by simp⟩]) (by decide)
      have hB7 : AgaveTxBounds c6 (withdrawMetas wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey
          wKeys.tokWKey wKeys.mintKey wKeys.vaultKey wKeys.tokProgKey) [wKeys.ownerWKey] (withdrawIx 1010) :=
        agaveTxBounds_of_chainDataBounded c6 _ _ _ hc6 (by decide) (by decide)
      obtain ⟨wd1, wd2, wd3, wd4, wd5, wd6, wd7, wd8, wd9, wd10, wd11, wd12, wd13⟩ := wD6_wd_facts
      have hCap6 := congrArg (fun h => h.capital.toNat) rHW6'
      have hLm6 := congrArg (fun h => h.totalLockedMm.toNat) rHW6'
      have hIm6 := congrArg (fun h => h.totalIm.toNat) rHW6'
      obtain ⟨t7, hDisp7, hSt7, _, d7, fW7, vlt7, tokW7, hd7, hfW7, hvlt7, htok7,
          _, _, _, _, _, _, _, _, _, _, hCap7, hVlt7Amt, hTok7Amt⟩ :=
        op7_withdraw_constructive c6 wKeys.pid wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey
          wKeys.tokWKey wKeys.mintKey wKeys.vaultKey wKeys.tokProgKey d6 fW6 tokW1 wMintAcct vlt1
          (withdrawIx 1010) 1010 hB7 hDist7 hd6 hfW6 htok6 hmnt6 hvlt6
          (withdrawIx_op 1010) (by decide) (withdrawIx_amount 1010) (by decide) ⟨od6, ofW6⟩ ⟨sd6, sfW6⟩
          ⟨(congrArg Dex.magic rD6').trans wd1, (congrArg PortfolioHeader.magic rHW6').trans wd2⟩
          ⟨(congrArg PortfolioHeader.dex rHW6').trans wd3, (congrArg PortfolioHeader.owner rHW6').trans wd4⟩
          rfl ((congrArg Dex.quoteMint rD6').trans wd5) ((congrArg Dex.vaultPda rD6').trans wd6)
          (fun j hj => Or.inl (by
            change (portfolioLayout.readSlotBytes fW6.data j.toNat).active = 0
            rw [hFlat6 j.toNat hj]
            rfl))
          (hCap6.symm ▸ wd7) (hCap6.symm ▸ hLm6.symm ▸ wd8) (hCap6.symm ▸ hLm6.symm ▸ hIm6.symm ▸ wd9)
          ((congrArg (fun d => d.totalCapital.toNat) rD6').symm ▸ wd10)
          ((congrArg (fun d => d.vaultBalance.toNat) rD6').symm ▸ wd11)
          ⟨ovlt1, rfl, otok1⟩ ⟨svlt1, wSparse_size 82 _, stok1⟩
          (by decide +kernel) (wd12.trans (congrArg Dex.decimals rD6').symm)
          ((bVlt1 108 (by decide) (Or.inr (by decide))).trans (by decide +kernel))
          ((bTok1 108 (by decide) (Or.inr (by decide))).trans (by decide +kernel))
          ((byteArrayReadPubkey_congr fun j hj =>
            bVlt1 (0 + j) (by omega) (Or.inl (by omega))).trans (by decide +kernel))
          ((byteArrayReadPubkey_congr fun j hj =>
            bTok1 (0 + j) (by omega) (Or.inl (by omega))).trans (by decide +kernel))
          ((byteArrayReadU32_congr fun j hj =>
            bVlt1 (109 + j) (by omega) (Or.inr (by omega))).trans (by decide +kernel))
          ((byteArrayReadU32_congr fun j hj =>
            bTok1 (109 + j) (by omega) (Or.inr (by omega))).trans (by decide +kernel))
          ((byteArrayReadPubkey_congr fun j hj => bVlt1 (32 + j) (by omega) (Or.inl (by omega))).trans wVltPda.2.2.1)
          (by rw [aVlt1]
              decide) (by rw [aTok1]
                          decide)
          (by change pdaDerive (pda3SeedsBytes TAG_DEX_VAULT wKeys.dexKey (Dex.readBytes d6.data).vaultBump) _ = _
              rw [congrArg Dex.vaultBump rD6']
              exact wd13) wVltPda.2.1
          (fun hTag => by
            rw [byteArrayReadU32_congr fun j hj => bVlt1 (72 + j) (by omega) (Or.inr (by omega))] at hTag
            rw [byteArrayReadPubkey_congr fun j hj => bVlt1 (76 + j) (by omega) (Or.inr (by omega))]
            exact wVltPda.2.2.2 hTag)
      let c7 := commitTx c6 (withdrawMetas wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey
        wKeys.tokWKey wKeys.mintKey wKeys.vaultKey wKeys.tokProgKey) [wKeys.ownerWKey] t7
      have hStep7 : CompiledTxStep wKeys.pid concreteTypedWorld.isOffCurve (fun k => k = concreteTypedWorld.vaultKey)
          concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True)
          (withdrawMetas wKeys.dexKey wKeys.pflWKey wKeys.ownerWKey wKeys.tokWKey wKeys.mintKey
            wKeys.vaultKey wKeys.tokProgKey) [wKeys.ownerWKey] (withdrawIx 1010) IxOp.withdrawCollateral c6 c7 :=
        ⟨hSt7 _ _ _ _ _ wSigOf, hB7, by decide, withdrawIx_op 1010, ⟨t7, hDisp7, rfl⟩⟩
      exact ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7, ⟨hTrA, c5, hStep5, hStep6, hStep7⟩, hm4, hfW4,
        rM4.symm ▸ rfl, rM4.symm ▸ rfl, rM4.symm ▸ rfl, rM4.symm ▸ by decide, rHW4.symm ▸ rfl, rLW4.symm ▸ rfl,
        rLW4.symm ▸ by decide, hm6, hfW6, rM6'.symm ▸ rfl, rM6'.symm ▸ by decide, rM6'.symm ▸ by decide,
        rHW6'.symm ▸ rfl, UInt64.toNat_zero ▸ rLW6, hd7, hfW7, htok7, hvlt7,
        (by change (PortfolioHeader.readBytes fW7.data).capital = 0
            rw [show (PortfolioHeader.readBytes fW7.data).capital = (PortfolioHeader.readBytes fW6.data).capital - 1010
              from hCap7, rHW6']
            rfl), (by rw [hTok7Amt, aTok1]
                      rfl), (by rw [hVlt7Amt, aVlt1]
                                rfl)⟩

end Percolator.Verify.AbstractWinnerPayoutSteps

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutSteps."
