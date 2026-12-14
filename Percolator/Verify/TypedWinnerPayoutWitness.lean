import Percolator.Verify.TypedWinnerPayoutFixture
import LeanSVM.Verify.Hygiene

/-!
Closed compiled non-vacuity witness for the 7-transaction `Core.dispatch` winner payout chain on
`concreteTypedWorld` (real `ConcreteIsOffCurvePda`, real SHA-256 vault PDA at bump 255, real SPL
Token `TransferChecked` CPIs) using `CreateMarket`-valid risk parameters (`maxMoveBps = 400`,
`mmBps = 2200`, `imBps = 2800`, `tradeFeeBps = 100`, nonzero `rewardRecipient`):
  - `principal = 1000`, `qty = POS_SCALE = 1_000_000`, `p0 = 1000 → p1 = 1020`
  - `openFee = 10` (`> 0`), `realisedPnL = 20` (`> 0`), provably deferred post-close
    (`realizedPool = 0, maxFrontBps = 0, totalPosPnl = 20, fW4.slot0.posPnl = 20, fW4.capital = 990`)
  - Permissionless Op 10 Loser Refresh + Winner Realize (`signers = []`) turns deferred `20` into
    `fW6.capital = 1010` on `STATUS_ACTIVE` and frees slot 0 to `zeroLeg`
  - Op 7 `WithdrawCollateral` pays exact **`payout = 1010 = 1000 + 20 - 10 > 1000`**!
  - Winner's SPL Token balance moves `2000 → 1000 (after deposit) → 2010 (after withdraw)`
    (`+10 = +20 - 10` strictly positive net SPL profit), vault SPL moves `1000 → 2000 → 990`!
-/

namespace Percolator.Verify.TypedWinnerPayoutWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedWinnerPayoutChain
open Percolator.Verify.TypedWinnerPayoutTrace Percolator.Verify.TypedWinnerPayoutFixture
open Percolator.Verify.TypedMarketCreateRules

private theorem wSigW : concreteTypedWorld.allowedSigners wKeys.ownerWKey ∧
    ¬ concreteTypedWorld.isOffCurve wKeys.ownerWKey :=
  ⟨by
      change wOwnerW ≠ concreteTypedWorld.vaultKey
      decide +kernel,
    by
      change ¬ ConcreteIsOffCurvePda wOwnerW
      unfold ConcreteIsOffCurvePda
      decide +kernel⟩

private theorem wSigS : concreteTypedWorld.allowedSigners wKeys.ownerSKey ∧
    ¬ concreteTypedWorld.isOffCurve wKeys.ownerSKey :=
  ⟨by
      change wOwnerS ≠ concreteTypedWorld.vaultKey
      decide +kernel,
    by
      change ¬ ConcreteIsOffCurvePda wOwnerS
      unfold ConcreteIsOffCurvePda
      decide +kernel⟩

private theorem wSigC : concreteTypedWorld.allowedSigners wKeys.ownerCKey ∧
    ¬ concreteTypedWorld.isOffCurve wKeys.ownerCKey :=
  ⟨by
      change wOwnerC ≠ concreteTypedWorld.vaultKey
      decide +kernel,
    by
      change ¬ ConcreteIsOffCurvePda wOwnerC
      unfold ConcreteIsOffCurvePda
      decide +kernel⟩

private theorem wSigO : concreteTypedWorld.allowedSigners wKeys.oracleKey ∧
    ¬ concreteTypedWorld.isOffCurve wKeys.oracleKey :=
  ⟨by
      change wOracle ≠ concreteTypedWorld.vaultKey
      decide +kernel,
    by
      change ¬ ConcreteIsOffCurvePda wOracle
      unfold ConcreteIsOffCurvePda
      decide +kernel⟩

/-- Closed creation-compatible compiled witness executing the exact 7-transaction `Core.dispatch`
chain (`WinnerPayoutExactTrace`: Op 6 Deposit 1000 → Op 11 Open → tick + Op 4 Oracle 1000→1020 →
Op 11 Close (deferred 20 PnL) → Op 10 Loser Refresh (signers = []) → Op 10 Winner Realize
(signers = []) → Op 7 Withdraw 1010) on `concreteTypedWorld` with `CreateMarketBounds` satisfied:
strictly positive profit (`realisedPnL = 20 > 0`, `fees = 10`, `payout = 1010 > 1000`,
winner SPL `2000 → 2010 > 2000`, vault SPL `1000 → 990`). -/
theorem winner_open_close_realise_withdraw_concrete_exact_witness :
    CreateMarketBounds (Market.readBytes wMktAcct.data) ∧
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      WinnerPayoutExactTrace wKeys concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True)
        1000 POS_SCALE 1000 1020 1010 wChain cClose cRealized cFinal ∧
      cClose.accts wMkt = some m4 ∧ cClose.accts wPflW = some fW4 ∧
      (Market.readBytes m4.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m4.data).realizedPool = 0 ∧ (Market.readBytes m4.data).maxFrontBps = 0 ∧
      (Market.readBytes m4.data).totalPosPnl = 20 ∧
      (PortfolioHeader.readBytes fW4.data).capital = 990 ∧
      (portfolioLayout.readSlotBytes fW4.data 0).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW4.data 0).posPnl = 20 ∧
      cRealized.accts wMkt = some m6 ∧ cRealized.accts wPflW = some fW6 ∧
      (Market.readBytes m6.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m6.data).realizedPool = 0 ∧ (Market.readBytes m6.data).totalPosPnl = 0 ∧
      (PortfolioHeader.readBytes fW6.data).capital = 1010 ∧
      portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
      cFinal.accts concreteTypedWorld.dexKey = some dFinal ∧
      cFinal.accts wPflW = some fWFinal ∧ cFinal.accts wTokW = some tokWFinal ∧
      cFinal.accts concreteTypedWorld.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = 2010 ∧ vltFinal.splAmount = 990 := by
  obtain ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
      hTr, hm4, hfW4, hM4Act, hM4R, hM4F, hM4Tot, hHW4, hLW4S, hLW4P,
      hm6, hfW6, hM6Act, hM6R, hM6Tot, hHW6, hLW6, hd7, hfW7, htok7, hvlt7,
      _, _, hCap7, hTok7, _, hVlt7⟩ :=
    winner_open_close_realise_withdraw_exact_trace
      (isOffCurve := concreteTypedWorld.isOffCurve)
      (isProgPda := fun k => k = concreteTypedWorld.vaultKey)
      (allowedSigners := concreteTypedWorld.allowedSigners)
      (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas)
      (matcherIxGuard := fun _ => True)
      wKeys wStoryPre wSigW wSigS wSigC wSigO
  have hP0 : (Market.readBytes wMktAcct.data).markPrice = 1000 := by
    rw [wMkt_read]
    rfl
  have hFee : UInt64.ofNat (tradeFeeNat POS_SCALE
      (Market.readBytes wMktAcct.data).markPrice (Market.readBytes wMktAcct.data).tradeFeeBps) = 10 := by
    rw [wMkt_read]
    decide
  have hPnl : UInt64.ofNat (POS_SCALE.toNat *
      ((1020 - (Market.readBytes wMktAcct.data).markPrice) * K_SCALE).toNat /
        (POS_SCALE * K_SCALE).toNat) = 20 := by
    rw [wMkt_read]
    decide
  rw [hFee, hPnl, hP0] at hTr
  rw [hPnl] at hM4Tot hLW4P
  rw [hFee] at hHW4
  rw [hFee, hPnl] at hHW6 hTok7 hVlt7
  rw [wTokW_spl] at hTok7
  rw [wVlt_spl] at hVlt7
  exact ⟨wMkt_creation_valid.1, c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
    hTr, hm4, hfW4, hM4Act, hM4R, hM4F, hM4Tot, hHW4, hLW4S, hLW4P,
    hm6, hfW6, hM6Act, hM6R, hM6Tot, hHW6, hLW6, hd7, hfW7, htok7, hvlt7, hCap7, hTok7, hVlt7⟩

/-- `AT` corollary of `winner_open_close_realise_withdraw_concrete_exact_witness` (creation-valid
market, `p0 = 1000 → p1 = 1020`, `payout = 1010`, winner SPL `2000 → 2010`, vault SPL `1000 → 990`). -/
theorem winner_open_close_realise_withdraw_concrete_witness :
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      AT concreteTypedWorld.progId concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True) wChain cClose ∧
      AT concreteTypedWorld.progId concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True) cClose cRealized ∧
      AT concreteTypedWorld.progId concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True) cRealized cFinal ∧
      AT concreteTypedWorld.progId concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True) wChain cFinal ∧
      cClose.accts wMkt = some m4 ∧ cClose.accts wPflW = some fW4 ∧
      (Market.readBytes m4.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m4.data).realizedPool = 0 ∧ (Market.readBytes m4.data).maxFrontBps = 0 ∧
      (Market.readBytes m4.data).totalPosPnl = 20 ∧
      (PortfolioHeader.readBytes fW4.data).capital = 990 ∧
      (portfolioLayout.readSlotBytes fW4.data 0).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW4.data 0).posPnl = 20 ∧
      cRealized.accts wMkt = some m6 ∧ cRealized.accts wPflW = some fW6 ∧
      (Market.readBytes m6.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m6.data).realizedPool = 0 ∧ (Market.readBytes m6.data).totalPosPnl = 0 ∧
      (PortfolioHeader.readBytes fW6.data).capital = 1010 ∧
      portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
      cFinal.accts concreteTypedWorld.dexKey = some dFinal ∧
      cFinal.accts wPflW = some fWFinal ∧ cFinal.accts wTokW = some tokWFinal ∧
      cFinal.accts concreteTypedWorld.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = 2010 ∧ vltFinal.splAmount = 990 := by
  obtain ⟨_, c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7, hTr, rest⟩ :=
    winner_open_close_realise_withdraw_concrete_exact_witness
  exact ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
    hTr.toAT_stageA, hTr.toAT_stageB, hTr.toAT_stageC, hTr.toAT_all, rest⟩

#print axioms winner_open_close_realise_withdraw_concrete_exact_witness
#print axioms winner_open_close_realise_withdraw_concrete_witness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutWitness."

end Percolator.Verify.TypedWinnerPayoutWitness
