import Percolator.Verify.TypedWinnerPayoutFixture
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
open Percolator.Verify.TypedTradeOpenCore Percolator.Verify.TypedWinnerPayoutChain
open Percolator.Verify.TypedWinnerPayoutTrace Percolator.Verify.TypedWinnerPayoutFixture
open Percolator.Verify.TypedMarketCreateRules

private theorem wSigOf {k : Pubkey} (hNe : k ≠ concreteTypedWorld.vaultKey := by decide +kernel)
    (hOn : ¬ ConcreteIsOffCurvePda k := by
      unfold ConcreteIsOffCurvePda
      decide +kernel) :
    concreteTypedWorld.allowedSigners k ∧ ¬ concreteTypedWorld.isOffCurve k := ⟨hNe, hOn⟩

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
      WinnerPayoutPost cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal := by
  obtain ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
      hTr, hm4, hfW4, hM4Act, hM4R, hM4F, hM4Tot, hHW4, hLW4S, hLW4P,
      hm6, hfW6, hM6Act, hM6R, hM6Tot, hHW6, hLW6, hd7, hfW7, htok7, hvlt7,
      _, _, hCap7, hTok7, _, hVlt7⟩ :=
    winner_open_close_realise_withdraw_exact_trace
      (isOffCurve := concreteTypedWorld.isOffCurve)
      (isProgPda := fun k => k = concreteTypedWorld.vaultKey)
      (allowedSigners := concreteTypedWorld.allowedSigners)
      (allowedInboundPdas := concreteTypedWorld.allowedInboundPdas) (matcherIxGuard := fun _ => True)
      wKeys wStoryPre wSigOf wSigOf wSigOf wSigOf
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

/-- `AT` corollary of `winner_open_close_realise_withdraw_concrete_exact_witness`. -/
theorem winner_open_close_realise_withdraw_concrete_witness :
    ∃ cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal,
      ConcreteWinnerAT wChain cClose ∧ ConcreteWinnerAT cClose cRealized ∧
      ConcreteWinnerAT cRealized cFinal ∧ ConcreteWinnerAT wChain cFinal ∧
      WinnerPayoutPost cClose cRealized cFinal m4 fW4 m6 fW6 dFinal fWFinal tokWFinal vltFinal := by
  obtain ⟨_, c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7, hTr, rest⟩ :=
    winner_open_close_realise_withdraw_concrete_exact_witness
  exact ⟨c4, c6, c7, m4, fW4, m6, fW6, d7, fW7, tokW7, vlt7,
    hTr.toAT_stageA, hTr.toAT_stageB, hTr.toAT_stageC, hTr.toAT_all, rest⟩

#print axioms winner_open_close_realise_withdraw_concrete_exact_witness
#print axioms winner_open_close_realise_withdraw_concrete_witness

end Percolator.Verify.AbstractWinnerPayoutWitness

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWinnerPayoutWitness."
