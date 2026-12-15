import Percolator.Verify.AbstractWinnerPayoutSteps
import LeanSVM.Verify.Hygiene

/-!
Closed compiled non-vacuity witness for the 7-transaction `Core.dispatch` winner payout chain on
`concreteTypedWorld` (`CreateMarket`-valid risk params, `principal = 1000`, `qty = POS_SCALE`,
`p0 = 1000 -> p1 = 1020`, `openFee = 10`, `realisedPnL = 20`, `payout = 1010 > 1000`,
winner SPL `2000 -> 1000 -> 2010`, vault SPL `1000 -> 2000 -> 990`).
-/

namespace Percolator.Verify.AbstractWinnerPayoutWitness

open LeanSVM LeanSVM.Verify LeanSVM.Verify.ChainLiveness Percolator Percolator.Core.Kernels
open Percolator.Core.Kernels.Specs Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOutageExit
open Percolator.Verify.TypedMarketCreateRules
open Percolator.Verify.AbstractWinnerPayoutData Percolator.Verify.AbstractWinnerPayoutSteps

/-- Concrete `AT` step predicate for `concreteTypedWorld` with vault PDA and unrestricted matcher guard. -/
abbrev ConcreteWinnerAT (cA cB : Chain) : Prop :=
  AT concreteTypedWorld.progId concreteTypedWorld.isOffCurve (fun k => k = concreteTypedWorld.vaultKey)
    concreteTypedWorld.allowedSigners concreteTypedWorld.allowedInboundPdas (fun _ => True) cA cB

/-- Shared post-close, post-realize, and post-withdraw concrete state readbacks. -/
abbrev WinnerPayoutPost (cClose cRealized cFinal : Chain)
    (m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal : ChainAcct) : Prop :=
  cClose.accts wMkt = some m4 ∧ cClose.accts wPflW = some fW4 ∧
  (Market.readBytes m4.data).status = STATUS_ACTIVE ∧
  (Market.readBytes m4.data).realizedPool = 0 ∧ (Market.readBytes m4.data).maxFrontBps = 0 ∧
  (Market.readBytes m4.data).totalPosPnl = 20 ∧ (PortfolioHeader.readBytes fW4.data).capital = 990 ∧
  (portfolioLayout.readSlotBytes fW4.data 0).side = SIDE_FLAT ∧
  (portfolioLayout.readSlotBytes fW4.data 0).posPnl = 20 ∧
  cRealized.accts wMkt = some m6 ∧ cRealized.accts wPflW = some fW6 ∧
  (Market.readBytes m6.data).status = STATUS_ACTIVE ∧
  (Market.readBytes m6.data).realizedPool = 0 ∧ (Market.readBytes m6.data).totalPosPnl = 0 ∧
  (PortfolioHeader.readBytes fW6.data).capital = 1010 ∧ portfolioLayout.readSlotBytes fW6.data 0 = zeroLeg ∧
  cFinal.accts concreteTypedWorld.dexKey = some dFinal ∧
  cFinal.accts wPflW = some fWFinal ∧ cFinal.accts wTokW = some tokWFinal ∧
  cFinal.accts concreteTypedWorld.vaultKey = some vltFinal ∧
  (PortfolioHeader.readBytes fWFinal.data).capital = 0 ∧
  tokWFinal.splAmount = 2010 ∧ vltFinal.splAmount = 990

/-- Closed creation-compatible compiled witness executing the exact 7-transaction `Core.dispatch`
    chain (`WinnerPayoutExactTrace`) on `concreteTypedWorld` with `CreateMarketBounds` satisfied:
    `realisedPnL = 20 > 0`, `fees = 10`, `payout = 1010 > 1000`, winner SPL `2000 -> 2010`. -/
theorem winner_open_close_realise_withdraw_concrete_exact_witness :
    CreateMarketBounds (Market.readBytes wMktAcct.data) ∧
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      WinnerPayoutExactTrace wKeys concreteTypedWorld.isOffCurve
        (fun k => k = concreteTypedWorld.vaultKey) concreteTypedWorld.allowedSigners
        concreteTypedWorld.allowedInboundPdas (fun _ => True)
        1000 POS_SCALE 1000 1020 1010 wChain cClose cRealized cFinal ∧
      WinnerPayoutPost cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal :=
  ⟨wMkt_creation_valid.1, winner_concrete_full⟩

/-- `AT` corollary of `winner_open_close_realise_withdraw_concrete_exact_witness`. -/
theorem winner_open_close_realise_withdraw_concrete_witness :
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      ConcreteWinnerAT wChain cClose ∧ ConcreteWinnerAT cClose cRealized ∧
      ConcreteWinnerAT cRealized cFinal ∧ ConcreteWinnerAT wChain cFinal ∧
      WinnerPayoutPost cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal := by
  obtain ⟨_, c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7, hTr, rest⟩ :=
    winner_open_close_realise_withdraw_concrete_exact_witness
  obtain ⟨hTrA, _, h5, h6, h7⟩ := hTr
  have hB := h5.toAT.trans h6.toAT
  exact ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
    hTrA.toAT, hB, h7.toAT, hTrA.toAT.trans (hB.trans h7.toAT), rest⟩

#print axioms winner_open_close_realise_withdraw_concrete_exact_witness
#print axioms winner_open_close_realise_withdraw_concrete_witness

end Percolator.Verify.AbstractWinnerPayoutWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutWitness."
