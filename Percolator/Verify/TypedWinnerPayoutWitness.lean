import Percolator.Verify.TypedWinnerPayoutFixture
import LeanSVM.Verify.Hygiene

/-!
Closed compiled non-vacuity witness for the 7-transaction `Core.dispatch` winner payout chain on
`concreteTypedWorld` (real `ConcreteIsOffCurvePda`, real SHA-256 vault PDA at bump 255, real SPL
Token `TransferChecked` CPIs):
  - `principal = 1000`
  - `qty = POS_SCALE = 1_000_000`, `p0 = 1000 → p1 = 1100`, `tradeFeeBps = 100`
  - `openFee = 10` (`> 0`)
  - `realisedPnL = 100` (`> 0`), provably deferred post-close (`realizedPool = 0, maxFrontBps = 0,
    totalPosPnl = 100, fW4.slot0.posPnl = 100, fW4.capital = 990`)
  - Permissionless Op 10 Loser Refresh + Winner Realize (`signers = []`) turns deferred `100` into
    `fW6.capital = 1090` on `STATUS_ACTIVE` and frees slot 0 to `zeroLeg`
  - Op 7 `WithdrawCollateral` pays exact **`payout = 1090 = 1000 + 100 - 10 > 1000`**!
  - Winner's SPL Token balance moves `2000 → 1000 (after deposit) → 2090 (after withdraw)`
    (`+90 = +100 - 10` strictly positive net SPL profit)!
-/

namespace Percolator.Verify.TypedWinnerPayoutWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness
open Percolator Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedWinnerPayoutChain
open Percolator.Verify.TypedWinnerPayoutFixture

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

/-- Closed compiled non-vacuity witness executing the real 7-transaction `Core.dispatch` chain
(`Op 6 Deposit 1000 → Op 11 Open → tick + Op 4 Oracle 1000→1100 → Op 11 Close (deferred 100 PnL) →
Op 10 Loser Refresh (signers = []) → Op 10 Winner Realize (100 PnL → capital 1090, signers = []) →
Op 7 Withdraw 1090`) on `concreteTypedWorld` (`ConcreteIsOffCurvePda`, real SHA-256 vault PDA):
strictly positive profit (`realisedPnL = 100 > 0`, `fees = 10`, `payout = 1090 > 1000`,
winner SPL token balance `2000 → 2090 > 2000`, vault SPL token balance `1000 → 910`). -/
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
      (Market.readBytes m4.data).totalPosPnl = 100 ∧
      (PortfolioHeader.readBytes fW4.data).capital = 990 ∧
      (portfolioLayout.readSlotBytes fW4.data 0).side = SIDE_FLAT ∧
      (portfolioLayout.readSlotBytes fW4.data 0).posPnl = 100 ∧
      cRealized.accts wMkt = some m6 ∧ cRealized.accts wPflW = some fW6 ∧
      (Market.readBytes m6.data).status = STATUS_ACTIVE ∧
      (Market.readBytes m6.data).realizedPool = 0 ∧ (Market.readBytes m6.data).totalPosPnl = 0 ∧
      (PortfolioHeader.readBytes fW6.data).capital = 1090 ∧
      portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
      cFinal.accts concreteTypedWorld.dexKey = some dFinal ∧
      cFinal.accts wPflW = some fWFinal ∧ cFinal.accts wTokW = some tokWFinal ∧
      cFinal.accts concreteTypedWorld.vaultKey = some vltFinal ∧
      (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
      tokWFinal.splAmount = 2090 ∧ vltFinal.splAmount = 910 := by
  obtain ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
      hTrA, hTrB, hTrC, hTrAll, hm4, hfW4, hM4Act, hM4R, hM4F, hM4Tot, hHW4, hLW4S, hLW4P,
      hm6, hfW6, hM6Act, hM6R, hM6Tot, hHW6, hLW6, hd7, hfW7, htok7, hvlt7,
      _, _, hCap7, hTok7, _, hVlt7⟩ :=
    winner_open_close_realise_withdraw_exact_payout
      (isOffCurve := concreteTypedWorld.isOffCurve)
      (isProgPda := fun k => k = concreteTypedWorld.vaultKey)
      (allowedSigners := concreteTypedWorld.allowedSigners)
      (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas)
      (matcherIxGuard := fun _ => True)
      wKeys wStoryPre wSigW wSigS wSigC wSigO
  have hFee : UInt64.ofNat (tradeFeeNat POS_SCALE
      (Market.readBytes wMktAcct.data).markPrice (Market.readBytes wMktAcct.data).tradeFeeBps) = 10 := by
    rw [wMkt_read]
    decide
  have hPnl : UInt64.ofNat (POS_SCALE.toNat *
      ((1100 - (Market.readBytes wMktAcct.data).markPrice) * K_SCALE).toNat /
        (POS_SCALE * K_SCALE).toNat) = 100 := by
    rw [wMkt_read]
    decide
  rw [hPnl] at hM4Tot hLW4P
  rw [hFee] at hHW4
  rw [hFee, hPnl] at hHW6 hTok7 hVlt7
  rw [wTokW_spl] at hTok7
  rw [wVlt_spl] at hVlt7
  exact ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
    hTrA, hTrB, hTrC, hTrAll, hm4, hfW4, hM4Act, hM4R, hM4F, hM4Tot, hHW4, hLW4S, hLW4P,
    hm6, hfW6, hM6Act, hM6R, hM6Tot, hHW6, hLW6, hd7, hfW7, htok7, hvlt7, hCap7, hTok7, hVlt7⟩

#print axioms winner_open_close_realise_withdraw_concrete_witness

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedWinnerPayoutWitness."

end Percolator.Verify.TypedWinnerPayoutWitness
