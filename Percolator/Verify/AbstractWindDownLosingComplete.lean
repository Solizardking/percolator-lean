import Percolator.Verify.AbstractWindDownLosingCompleteB

namespace Percolator.Verify.AbstractWindDownLosingComplete
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe getClockSlot
open LeanSVM.Verify HandlerAuto ExecAuto SymExec TxBuilderAuto WireAuto WireAuto.CpiBufAuto ChainLiveness
open TxCommitFrame TxForward FrameAuto ConstructiveChainAuto Percolator.TypedAccounts LeanSVM.Verify.DoStep
open LeanSVM.Verify.MathSpecs AbstractWindDownAndLiveness AbstractWindDownTrace TypedOutageExit
open AbstractWindDownComplete AbstractWindDownMulti TypedGeneralLiveness TypedMultiMarketOutageExit
open AbstractLiqForwardHelpers Percolator.Core.Kernels.Specs AbstractWindDownLosingLeg
section ThreeLegWitness
/-- Portfolio: slot 0 = losing target long leg (market 1), slot 1 = bankrupt short sibling (market 2),
    slot 2 = solvent long sibling (market 3), `capital = 2`, locked margins `8 / 3 / 100`. -/
private def w3PflData : ByteArray :=
  w3Sparse 976 (
    w3U32 PortfolioHeader.magicOff.toNat MAGIC_PORTFOLIO ++
    [(PortfolioHeader.legCountOff.toNat, 3)] ++
    w3U64 PortfolioHeader.portfolioIdOff.toNat 1 ++
    w3U64 PortfolioHeader.totalLockedMmOff.toNat 111 ++
    w3Pubkey PortfolioHeader.dexOff.toNat w3DexKey ++
    w3Pubkey PortfolioHeader.ownerOff.toNat w3OwnerKey ++
    w3U64 PortfolioHeader.capitalOff.toNat 2 ++
    w3U64 PortfolioHeader.totalMmOff.toNat 300 ++
    w3U64 PortfolioHeader.totalImOff.toNat 600 ++
    [(144 + Leg.activeOff.toNat, 1), (144 + Leg.sideOff.toNat, SIDE_LONG), (144 + Leg.postOracleOff.toNat, 1)] ++
    w3U64 (144 + Leg.marketIdOff.toNat) 1 ++
    w3Pubkey (144 + Leg.marketOff.toNat) w3MktKey ++
    w3U64 (144 + Leg.rawBasisOff.toNat) POS_SCALE ++
    w3U64 (144 + Leg.entryKOff.toNat) (21 * K_SCALE) ++
    w3U64 (144 + Leg.cachedMmOff.toNat) 100 ++
    w3U64 (144 + Leg.cachedImOff.toNat) 200 ++
    w3U64 (144 + Leg.lastRefreshSlotOff.toNat) w3Slot ++
    w3U64 (144 + Leg.lockedMmOff.toNat) 8 ++
    [(248 + Leg.activeOff.toNat, 1), (248 + Leg.sideOff.toNat, SIDE_SHORT), (248 + Leg.postOracleOff.toNat, 1)] ++
    w3U64 (248 + Leg.marketIdOff.toNat) 2 ++
    w3Pubkey (248 + Leg.marketOff.toNat) w3BKey ++
    w3U64 (248 + Leg.rawBasisOff.toNat) POS_SCALE ++
    w3U64 (248 + Leg.entryKOff.toNat) (101 * K_SCALE) ++
    w3U64 (248 + Leg.cachedMmOff.toNat) 100 ++
    w3U64 (248 + Leg.cachedImOff.toNat) 200 ++
    w3U64 (248 + Leg.lastRefreshSlotOff.toNat) w3Slot ++
    w3U64 (248 + Leg.lockedMmOff.toNat) 3 ++
    [(352 + Leg.activeOff.toNat, 1), (352 + Leg.sideOff.toNat, SIDE_LONG), (352 + Leg.postOracleOff.toNat, 1)] ++
    w3U64 (352 + Leg.marketIdOff.toNat) 3 ++
    w3Pubkey (352 + Leg.marketOff.toNat) w3SKey ++
    w3U64 (352 + Leg.rawBasisOff.toNat) POS_SCALE ++
    w3U64 (352 + Leg.entryKOff.toNat) K_SCALE ++
    w3U64 (352 + Leg.cachedMmOff.toNat) 100 ++
    w3U64 (352 + Leg.cachedImOff.toNat) 200 ++
    w3U64 (352 + Leg.lastRefreshSlotOff.toNat) w3Slot ++
    w3U64 (352 + Leg.lockedMmOff.toNat) 100)

private def w3DexAcct : ChainAcct := { key := w3DexKey, owner := w3Pid, lamports := 1, data := w3DexData }
private def w3MktAcct : ChainAcct := { key := w3MktKey, owner := w3Pid, lamports := 1, data := w3MktData 1 true 4 }
private def w3BAcct : ChainAcct := { key := w3BKey, owner := w3Pid, lamports := 1, data := w3MktData 2 false 0 }
private def w3SAcct : ChainAcct := { key := w3SKey, owner := w3Pid, lamports := 1, data := w3MktData 3 true 0 }
private def w3PflAcct : ChainAcct := { key := w3PflKey, owner := w3Pid, lamports := 1, data := w3PflData }

/-- Concrete witness chain: dex, target market, 3-leg portfolio, bankrupt-sibling market, solvent-sibling market. -/
def w3Chain : Chain :=
  { slot := w3Slot
    accts := fun k =>
      if k = w3DexKey then some w3DexAcct
      else if k = w3MktKey then some w3MktAcct
      else if k = w3PflKey then some w3PflAcct
      else if k = w3BKey then some w3BAcct
      else if k = w3SKey then some w3SAcct
      else none
    keysConsistent := fun k a h => by
      split at h
      · rename_i h0
        rw [Option.some.inj h.symm, h0]
        rfl
      split at h
      · rename_i h1
        rw [Option.some.inj h.symm, h1]
        rfl
      split at h
      · rename_i h2
        rw [Option.some.inj h.symm, h2]
        rfl
      split at h
      · rename_i h3
        rw [Option.some.inj h.symm, h3]
        rfl
      split at h
      · rename_i h4
        rw [Option.some.inj h.symm, h4]
        rfl
      cases h }

private theorem w3_dex : w3Chain.accts w3DexKey = some w3DexAcct := by
  simp [w3Chain]
private theorem w3_mkt : w3Chain.accts w3MktKey = some w3MktAcct := by
  simp [w3Chain, (by decide : w3MktKey ≠ w3DexKey)]
private theorem w3_pfl : w3Chain.accts w3PflKey = some w3PflAcct := by
  simp [w3Chain, (by decide : w3PflKey ≠ w3DexKey), (by decide : w3PflKey ≠ w3MktKey)]
private theorem w3_b : w3Chain.accts w3BKey = some w3BAcct := by
  simp [w3Chain, (by decide : w3BKey ≠ w3DexKey), (by decide : w3BKey ≠ w3MktKey),
    (by decide : w3BKey ≠ w3PflKey)]
private theorem w3_s : w3Chain.accts w3SKey = some w3SAcct := by
  simp [w3Chain, (by decide : w3SKey ≠ w3DexKey), (by decide : w3SKey ≠ w3MktKey),
    (by decide : w3SKey ≠ w3PflKey), (by decide : w3SKey ≠ w3BKey)]

private theorem w3Dex_size : w3DexAcct.data.size = Dex.size.toNat := by
  simp [w3DexAcct, w3DexData, w3Sparse_size, Dex.size]
private theorem w3Mkt_size (mid : UInt64) (long : Bool) (buffer : UInt64) :
    (w3MktData mid long buffer).size = Market.size.toNat := by
  simp [w3MktData, w3Sparse_size, Market.size]
private theorem w3Pfl_size : w3PflAcct.data.size = portfolioLayout.totalSize.toNat := by
  exact w3Sparse_size 976 _

private theorem w3_cdb : ChainDataBounded w3Chain := by
  intro k a h
  have hMax : MAX_PERMITTED_DATA_LENGTH = 10485760 := rfl
  have hDs : Dex.size.toNat = 136 := rfl
  have hMs : Market.size.toNat = 464 := rfl
  simp only [w3Chain] at h
  split at h
  · cases Option.some.inj h
    have := w3Dex_size
    omega
  split at h
  · cases Option.some.inj h
    have := w3Mkt_size 1 true 4
    simp only [w3MktAcct]
    omega
  split at h
  · cases Option.some.inj h
    have := w3Pfl_size
    have hTot : portfolioLayout.totalSize.toNat = 976 := rfl
    omega
  split at h
  · cases Option.some.inj h
    have := w3Mkt_size 2 false 0
    simp only [w3BAcct]
    omega
  split at h
  · cases Option.some.inj h
    have := w3Mkt_size 3 true 0
    simp only [w3SAcct]
    omega
  cases h

/-- Environment of the witness (all `Pr` side conditions are irrelevant to the constructed dispatch steps). -/
def w3E : Pr :=
  { pid := w3Pid, off := fun _ => False, prog := fun _ => True, sig := fun _ => True,
    inb := fun _ => True, guard := fun _ => True }

private def w3J : Jb := ⟨w3PflKey, w3PflAcct, 0⟩
private def w3Pb : Pb := ⟨w3BKey, w3BAcct, 1⟩
private def w3Sol : RefreshSol := ⟨w3SKey, w3SAcct, 2⟩
private def w3Trail : List Pubkey := [w3BKey, w3SKey]

private theorem w3_env : WdEnv w3E.pid w3DexKey w3MktKey w3Chain w3DexAcct w3MktAcct :=
  ⟨w3_cdb, w3_dex, w3_mkt, rfl, rfl, w3Dex_size, w3Mkt_size 1 true 4, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private theorem w3_maccB : MAcc w3E.pid w3DexKey w3BAcct :=
  ⟨rfl, w3Mkt_size 2 false 0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w3_maccS : MAcc w3E.pid w3DexKey w3SAcct :=
  ⟨rfl, w3Mkt_size 3 true 0, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w3_pk : Pk w3BKey (Market.readBytes w3BAcct.data) w3J.hdr (VW w3J.acct) w3Pb.idx :=
  ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel⟩

private theorem w3_solOk : SolOk w3E.pid w3DexKey w3Chain w3J.hdr w3J.acct w3Sol :=
  ⟨w3_s, w3_maccS, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel,
    by
      unfold SyncFits
      decide +kernel⟩

private theorem w3_trail : ∀ k ∈ w3Trail, TrailMktInfo w3E.pid w3Chain k := by
  intro k hk
  simp only [w3Trail, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl
  · exact ⟨w3BAcct, w3_b, rfl, w3Mkt_size 2 false 0, by decide +kernel⟩
  · exact ⟨w3SAcct, w3_s, rfl, w3Mkt_size 3 true 0, by decide +kernel⟩

private theorem w3_slots : ∀ i : Nat, i < 8 → i ≠ 0 → (portfolioLayout.readSlotBytes w3PflData i).active ≠ 0 →
    (i = 1 ∨ i = 2) := by
  decide +kernel

/-- All `probe_and_clear_losing_step` preconditions hold on the concrete 3-leg portfolio: losing target
    (slot 0), bankrupt sibling (slot 1), solvent sibling (slot 2). -/
theorem w3_lpre : LPre w3E w3DexKey w3MktKey w3Chain w3DexAcct w3MktAcct w3J [w3Pb] [w3Sol] w3Trail where
  en := w3_env
  ndTrail := by decide +kernel
  ndRef := by decide +kernel
  hj := w3_pfl
  hidx := by decide +kernel
  hb := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact ⟨w3_b, w3_maccB, w3_pk, by simp [w3Trail, w3Pb]⟩
  hsol := ⟨⟨w3_solOk, trivial⟩, by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    simp [w3Trail, w3Sol]⟩
  own := rfl
  size := w3Pfl_size
  magic := by decide +kernel
  linked := by decide +kernel
  idxLt := by decide
  first := by decide
  target := by decide +kernel
  trLen := by decide
  hTr := w3_trail
  hSibPre := by
    intro i hi hne li h1 h2
    rcases w3_slots i hi (fun h => hne (by simpa [w3J] using h)) h1 with rfl | rfl
    · exact ⟨by decide +kernel, Or.inl ⟨w3Pb, by simp, rfl⟩⟩
    · exact ⟨by decide +kernel, Or.inr (Or.inl ⟨w3Sol, by simp, rfl⟩)⟩
  hBsCap := by
    intro b hb
    obtain rfl := List.mem_singleton.mp hb
    decide +kernel
  hSolFits := by
    intro s hs
    obtain rfl := List.mem_singleton.mp hs
    decide +kernel
  hPostBounds := by
    decide +kernel

private theorem w3_numbers :
    lossOf w3J.leg (Market.readBytes w3MktAcct.data) = 20 ∧
    shortfallOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 10 ∧
    bufChargeOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 4 ∧
    (Market.readBytes w3MktAcct.data).oiLong = 1000000 ∧ (Market.readBytes w3MktAcct.data).oiShort = 0 ∧
    (Market.readBytes w3MktAcct.data).buffer = 4 := by
  decide +kernel

private theorem w3_after :
    let M2 := losingClearedM (Market.readBytes w3MktAcct.data) w3J.leg (foldSolH w3J.acct w3J.hdr [w3Sol])
    M2.oiLong = 0 ∧ M2.oiShort = 0 ∧ M2.rawBasisLong = 0 ∧ M2.rawBasisShort = 0 ∧ M2.activeLegs = 0 ∧
      M2.buffer = 0 ∧ M2.cumBadDebtPaid = 4 := by
  decide +kernel

/-- **Permanent concrete 3-leg mixed-sibling non-vacuity witness.** On a concrete wind-down chain whose portfolio
    holds a losing target leg (`sf > 0`), a bankrupt sibling and a solvent sibling, the compiled
    `(probeBankrupt + solvent RefreshLeg)^2 -> ClearDeadLeg` sequence (`probe_and_clear_losing_step`) exists and
    realises gross loss `20`, shortfall `10`, buffer charge `4`, draining OI from `1_000_000` to `0`. -/
theorem winddown_three_leg_mixed_sibling_witness :
    ∃ c₁ c₂ d₂ m₂, StepsNOp w3E IxOp.refreshLeg 2 w3Chain c₁ ∧ StpOp w3E IxOp.clearDeadLeg c₁ c₂ ∧
      WdEnv w3E.pid w3DexKey w3MktKey c₂ d₂ m₂ ∧
      lossOf w3J.leg (Market.readBytes w3MktAcct.data) = 20 ∧
      shortfallOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 10 ∧
      bufChargeOf w3J.leg (Market.readBytes w3MktAcct.data) (foldSolH w3J.acct w3J.hdr [w3Sol]) = 4 ∧
      (Market.readBytes w3MktAcct.data).oiLong = 1000000 ∧ (Market.readBytes w3MktAcct.data).oiShort = 0 ∧
      (Market.readBytes m₂.data).oiLong = 0 ∧ (Market.readBytes m₂.data).oiShort = 0 ∧
      (Market.readBytes m₂.data).rawBasisLong = 0 ∧ (Market.readBytes m₂.data).activeLegs = 0 ∧
      (Market.readBytes m₂.data).buffer = 0 ∧ (Market.readBytes m₂.data).cumBadDebtPaid = 4 ∧
      (∃ f', c₂.accts w3PflKey = some f' ∧
        portfolioLayout.readSlotBytes f'.data 0 = Core.Kernels.Specs.zeroLeg) := by
  obtain ⟨c₁, c₂, d₂, m₂, h1, h2, hen, -, hmk, ⟨f', hf', -, -, -, hz⟩, -⟩ := w3_lpre.run
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := w3_numbers
  obtain ⟨a1, a2, a3, -, a5, a6, a7⟩ := w3_after
  have hM := hmk
  refine ⟨c₁, c₂, d₂, m₂, h1.1, h2.1, hen, n1, n2, n3, n4, n5, ?_, ?_, ?_, ?_, ?_, ?_, ⟨f', hf', hz⟩⟩
  · rw [hM]
    exact a1
  · rw [hM]
    exact a2
  · rw [hM]
    exact a3
  · rw [hM]
    exact a5
  · rw [hM]
    exact a6
  · rw [hM]
    exact a7

end ThreeLegWitness
end Percolator.Verify.AbstractWindDownLosingComplete
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractWindDownLosingComplete."
