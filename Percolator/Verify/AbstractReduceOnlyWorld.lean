import Percolator.Verify.AbstractCore21TierA
import Percolator.Verify.AbstractCore21ForeignNonSpl
import Percolator.Verify.AbstractReduceOnlyBilatPrims

/-! Two-tier `AbstractWorld` reduce-only refinement, invariants, Op 11/23/trace lifts, and witnesses. -/

namespace Percolator.Verify.AbstractReduceOnlyWorld

open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractSimpleSpecs (zeroMarket zeroHeader)
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeWire3 Percolator.Verify.AbstractCoreHelpers
open Percolator.Verify.AbstractCoreTradeOps Percolator.Verify.AbstractCoreWitness
open Percolator.Verify.AbstractCore21Helpers AbstractCore21MultiDex AbstractCore21ForeignNonSpl
open Percolator.Verify.AbstractCore21CapHelpers AbstractCore21TierASlices AbstractCore21TierA
open Percolator.Verify.AbstractReduceOnlyGuard AbstractReduceOnlyCoreHelpers AbstractReduceOnlyBilatPrims

def OffMarkAdmitted (m : Market) (allowWide : UInt8) (execPrice : UInt64) : Prop :=
  allowWide = 0 → execPrice ≠ 0 → execPrice ≠ m.markPrice → m.mmBps ≤ m.imBps ∧
    absDiffNat execPrice.toNat m.markPrice.toNat ≤ coreMaxSlipNat m.markPrice.toNat m.imBps.toNat m.mmBps.toNat
def PortfolioWorldImOk (slot : Nat) (p : PortfolioState) : Prop :=
  p.hdr.totalIm.toNat ≤ p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat ∧ ∀ j : Fin 8, (p.legs j).active ≠ 0 →
    (p.legs j).side ≠ SIDE_FLAT → (p.legs j).lastRefreshSlot.toNat = slot ∧ (p.legs j).bankruptMark = 0 ∧
      (p.legs j).cachedMm ≤ (p.legs j).lockedMm
/-- Post-trade leg of the compiled reducing close: a full close frees the slot (`zeroLeg`, so `active = 0`),
    matching `AbstractReduceOnlyOffMark.tradeCore_mode1_offMark_exists`. A partial close keeps the debited leg.
    This models settled legs (`posPnl = 0`), which is the `pnlL`/`pnlS` premise of that compiled theorem. -/
def closedLeg (H : PortfolioHeader) (L : Leg) (M M_after : Market) (qty curSlot : UInt64) : Leg :=
  if L.rawBasis = qty then zeroLeg else reducedLeg (settledHdr H L M) (settledLeg H L M curSlot) M_after qty curSlot
def ReduceOnlyCloseStep (dexKey mktKey pLKey pSKey : Pubkey) (slotL slotS : Fin 8)
    (qty execPrice : UInt64) (allowWide : UInt8) (w w' : AbstractWorld) : Prop :=
  ∃ d d' m m' pL pL' pS pS', (w.dex dexKey = some d ∧ w.markets mktKey = some m ∧ w.portfolios pLKey = some pL ∧
      w.portfolios pSKey = some pS ∧ pLKey ≠ pSKey ∧ m.dex = dexKey ∧ pL.hdr.dex = dexKey ∧ pS.hdr.dex = dexKey) ∧
    (OffMarkAdmitted m allowWide execPrice ∧ (pL.legs slotL).active ≠ 0 ∧ (pL.legs slotL).side = SIDE_LONG ∧
      (pS.legs slotS).active ≠ 0 ∧ (pS.legs slotS).side = SIDE_SHORT ∧ 0 < qty.toNat ∧
      qty ≤ (pL.legs slotL).rawBasis ∧ qty ≤ (pS.legs slotS).rawBasis ∧ qty ≤ m.oiLong ∧ qty ≤ m.oiShort ∧
      m.oiLong = m.rawBasisLong ∧ m.oiShort = m.rawBasisShort ∧
      (execPrice ≠ 0 → execPrice > m.markPrice → PortfolioWorldImOk w.slot pS') ∧
      (execPrice ≠ 0 → execPrice < m.markPrice → PortfolioWorldImOk w.slot pL')) ∧
    (DexPres d d' ∧ MktPres m m' ∧ m' = reducedMkt m (pL.legs slotL) (pS.legs slotS) qty ∧
      m'.buffer = m.buffer ∧ m'.cumBadDebtPaid = m.cumBadDebtPaid ∧ pL'.hdr.dex = dexKey ∧ pS'.hdr.dex = dexKey ∧
      pL'.legs slotL = closedLeg pL.hdr (pL.legs slotL) m m' qty (UInt64.ofNat w.slot) ∧
      pS'.legs slotS = closedLeg pS.hdr (pS.legs slotS) m m' qty (UInt64.ofNat w.slot)) ∧
    (pL'.hdr.capital.toNat + pL'.hdr.totalLockedMm.toNat + pS'.hdr.capital.toNat + pS'.hdr.totalLockedMm.toNat +
      d.totalCapital.toNat = pL.hdr.capital.toNat + pL.hdr.totalLockedMm.toNat + pS.hdr.capital.toNat +
      pS.hdr.totalLockedMm.toNat + d'.totalCapital.toNat ∧ w' = { w with
        dex := mapUpdate w.dex dexKey d', markets := mapUpdate w.markets mktKey m',
        portfolios := mapUpdate (mapUpdate w.portfolios pLKey pL') pSKey pS' })
theorem reduceOnlyCloseStep_refines_trade {dexKey mktKey pLKey pSKey : Pubkey} {slotL slotS : Fin 8}
    {qty execPrice : UInt64} {allowWide : UInt8} {w w' : AbstractWorld}
    (h : ReduceOnlyCloseStep dexKey mktKey pLKey pSKey slotL slotS qty execPrice allowWide w w') :
    AbstractTradeStep w w' :=
  let ⟨d, d', m, m', pL, pL', pS, pS', ⟨hD, hM, hPL, hPS, hNe, _, hLD, hSD⟩, _, ⟨hDP, hMP, _, hBuf, hBd, hL'D, hS'D, _⟩,
    ⟨hCap, hw⟩⟩ := h
  .mk (.trade dexKey mktKey pLKey pSKey) ⟨d, d', m, m', pL, pL', pS, pS', hD, hM, hPL, hPS, hNe, hLD, hSD, hDP, hMP,
    hL'D.trans hLD.symm, hS'D.trans hSD.symm, hBuf, hBd, hCap, hw⟩
theorem reduceOnlyCloseStep_preserves_tierA {dexKey targetDex qMint vPda mktKey pLKey pSKey : Pubkey}
    {slotL slotS : Fin 8} {qty execPrice : UInt64} {allowWide : UInt8} {w w' : AbstractWorld} (hI : TierAInv
    targetDex qMint vPda w) (hStep : ReduceOnlyCloseStep dexKey mktKey pLKey pSKey slotL slotS qty execPrice
    allowWide w w') : TierAStepPost targetDex qMint vPda w w' := by
  obtain ⟨d, d', m, m', pL, pL', pS, pS', ⟨hD, hM, hPL, hPS, hNe, _, hLD, hSD⟩, _, ⟨hDP, hMP, _, _, _, hL'D, hS'D, _,
    _⟩, ⟨hCap, hw⟩⟩ := hStep
  subst hw
  obtain ⟨d0, _, hD0, hCon0, hV0, _, _, _, hCap0⟩ := hI.dexBacked
  by_cases hEq : dexKey = targetDex
  · subst hEq
    obtain rfl := Option.some.inj (hD.symm.trans hD0)
    exact stepPost_dexMkt hI hD hM (hDP.2.2.2.2 hCon0) hDP.2.1 hDP.2.2.1 hDP.2.2.2.1 (pflCap_upd2 hCap0 hNe hPL
      hLD (hL'D.trans hLD.symm) hPS hSD (hS'D.trans hSD.symm) rfl hCap) (fun h => hMP.2.2.2.2.2.2.2
      (hI.mktGlobal mktKey m hM (hMP.2.1 ▸ h))) (fun _ => hMP.2.2.2.2.2.2.1) rfl rfl rfl
  · exact stepPost_foreign hI hEq hD0 hV0 rfl hV0 (Nat.le_refl _) (pflCap_foreign_upd2 hCap0 hNe hPL (fun h =>
      hEq (hLD.symm.trans h)) (hL'D.trans hLD.symm) hPS (fun h => hEq (hSD.symm.trans h)) (hS'D.trans hSD.symm)
      rfl) (mktGlobal_upd hI.mktGlobal fun h => hMP.2.2.2.2.2.2.2 (hI.mktGlobal mktKey m hM (hMP.2.1 ▸ h)))
      (mktFrz_upd hM fun _ => hMP.2.2.2.2.2.2.1)
theorem reduceOnlyCloseStep_at_mark_ungated {m : Market} {pL' pS' : PortfolioState}
    {execPrice : UInt64} {allowWide : UInt8} (hMark : execPrice = 0 ∨ execPrice = m.markPrice) :
    OffMarkAdmitted m allowWide execPrice ∧
      ((execPrice ≠ 0 → execPrice > m.markPrice → PortfolioWorldImOk 0 pS') ↔ True) ∧
      ((execPrice ≠ 0 → execPrice < m.markPrice → PortfolioWorldImOk 0 pL') ↔ True) :=
  ⟨fun _ h0 hm => hMark.elim (absurd · h0) (absurd · hm), ⟨fun _ => trivial, fun _ h0 hg => hMark.elim (absurd · h0)
    fun e => absurd (e ▸ hg) (UInt64.lt_irrefl _)⟩, ⟨fun _ => trivial, fun _ h0 hl => hMark.elim (absurd · h0)
    fun e => absurd (e ▸ hl) (UInt64.lt_irrefl _)⟩⟩
theorem reduceOnlyCloseStep_reduces_oi_and_leg {dexKey mktKey pLKey pSKey : Pubkey} {slotL slotS : Fin 8}
    {qty execPrice : UInt64} {allowWide : UInt8} {w w' : AbstractWorld}
    (hS : ReduceOnlyCloseStep dexKey mktKey pLKey pSKey slotL slotS qty execPrice allowWide w w') :
    ∃ m m' pL pL' pS pS', w.markets mktKey = some m ∧ w'.markets mktKey = some m' ∧ w.portfolios pLKey = some pL ∧
      w'.portfolios pLKey = some pL' ∧ w.portfolios pSKey = some pS ∧ w'.portfolios pSKey = some pS' ∧
      m'.oiLong.toNat < m.oiLong.toNat ∧ m'.oiShort.toNat < m.oiShort.toNat ∧
      m'.rawBasisLong.toNat < m.rawBasisLong.toNat ∧ m'.rawBasisShort.toNat < m.rawBasisShort.toNat ∧
      ((pL.legs slotL).rawBasis = qty → pL'.legs slotL = zeroLeg) ∧
      ((pS.legs slotS).rawBasis = qty → pS'.legs slotS = zeroLeg) ∧
      (qty < (pL.legs slotL).rawBasis → (pL'.legs slotL).rawBasis = (pL.legs slotL).rawBasis - qty) ∧
      (qty < (pS.legs slotS).rawBasis → (pS'.legs slotS).rawBasis = (pS.legs slotS).rawBasis - qty) := by
  obtain ⟨_, _, m, m', pL, pL', pS, pS', ⟨_, hM, hPL, hPS, hNe, _⟩, ⟨_, _, _, _, _, hq0, _, _, hoiL, hoiS, heiL,
    heiS, _⟩, ⟨_, _, hmEq, _, _, _, _, hLegL, hLegS⟩, ⟨_, hw⟩⟩ := hS
  have hSub (a : UInt64) (ha : qty ≤ a) : (a - qty).toNat < a.toNat := (MathAuto.toNat_sub_eq
    (UInt64.le_iff_toNat_le.mp ha)).symm ▸ Nat.sub_lt (Nat.lt_of_lt_of_le hq0 (UInt64.le_iff_toNat_le.mp ha)) hq0
  subst hw
  refine ⟨m, m', pL, pL', pS, pS', hM, mapUpdate_self .., hPL, by simp [mapUpdate_ne _ _ hNe, mapUpdate_self], hPS,
    mapUpdate_self .., ?_⟩
  have hPart (H : PortfolioHeader) (L : Leg) (h : qty < L.rawBasis) :
      (closedLeg H L m m' qty (UInt64.ofNat w.slot)).rawBasis = L.rawBasis - qty := by
    simp [closedLeg, reducedLeg, debitedLeg, settledLeg, Ne.symm (UInt64.ne_of_lt h)]
  refine ⟨?_, ?_, ?_, ?_, fun h => hLegL ▸ ite_eq_left h, fun h => hLegS ▸ ite_eq_left h, fun h => hLegL ▸ hPart _ _ h,
    fun h => hLegS ▸ hPart _ _ h⟩
  all_goals rw [hmEq, reducedMkt, baseRedMkt]
  all_goals simp only [debitedMkt]
  all_goals split
  all_goals split
  all_goals first | exact hSub _ hoiL | exact hSub _ hoiS | exact heiL ▸ hSub _ hoiL | exact heiS ▸ hSub _ hoiS
theorem compiled_op11_reduceOnly_tierA {progId dexKey qMint vPda : Pubkey} {hCpi : VerifyCpiHandler}
    {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post :
    SvmState} (hR : AbsRel progId c w) (hI : TierAInv dexKey qMint vPda w) (hB : AgaveTxBounds c metas signers ix)
    (hRun : Core.TradeAndLiqOps.handleTrade ACC_MEM_LO (serializeTxWithCpi c metas signers ix progId hCpi) = .ok ()
    post) : ∃ w', AbsRel progId (commitTx c metas signers post) w' ∧ TierAStepPost dexKey qMint vPda w w' :=
  compiled_core21_step_frozen_and_outflow progId dexKey qMint vPda hCpi hR hI (.trade (.op11 hB hRun)
    (trade_foreignVaultFrame hR (singleDexHasVaultSpl_of_tierA hR hI) hB hRun))
theorem compiled_op23_reduceOnly_tierA {progId dexKey qMint vPda : Pubkey} {hCpi : VerifyCpiHandler}
    {c : AccountDb} {w : AbstractWorld} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {post :
    SvmState} (hR : AbsRel progId c w) (hI : TierAInv dexKey qMint vPda w) (hB : AgaveTxBounds c metas signers ix)
    (hPol : CpiPolicyAgave progId hCpi) (hRun : Core.TradeAndLiqOps.handleTradeWithMatcher ACC_MEM_LO
    (serializeTxWithCpi c metas signers ix progId hCpi) = .ok () post) : ∃ w', AbsRel progId (commitTx c metas
    signers post) w' ∧ TierAStepPost dexKey qMint vPda w w' := compiled_core21_step_frozen_and_outflow progId dexKey
  qMint vPda hCpi hR hI (.trade (.op23 hB hPol hRun)
  (tradeWithMatcher_foreignVaultFrame hR (singleDexHasVaultSpl_of_tierA hR hI) hB hPol hRun))
theorem compiled_reduceOnly_trace_tierA (progId dexKey qMint vPda : Pubkey) (hCpi : VerifyCpiHandler) {c₀ cₙ :
    AccountDb} {w₀ : AbstractWorld} (hR₀ : AbsRel progId c₀ w₀) (hI₀ : TierAInv dexKey qMint vPda w₀) (hTr :
    AbstractTrace (CompiledCore21Step progId dexKey hCpi) c₀ cₙ) : ∃ wₙ, AbsRel progId cₙ wₙ ∧ TierAInv dexKey
    qMint vPda wₙ := compiled_core21_trace_tierA progId dexKey qMint vPda hCpi hR₀ hI₀ hTr
private def roMkt : Market := { zeroMarket with
  magic := MAGIC_MARKET, dex := witnessDexKey, marketId := 1, status := STATUS_ACTIVE, markPrice := POS_SCALE,
  imBps := 1000, mmBps := 500, minMm := 1, oiLong := 100, oiShort := 100, rawBasisLong := 100, rawBasisShort := 100,
  adlLong := ADL_ONE, adlShort := ADL_ONE, activeLegs := 2 }
private def roPfl (sd : UInt8) : PortfolioState := {
  hdr := { zeroHeader with magic := MAGIC_PORTFOLIO, dex := witnessDexKey },
  legs := fun j => if j = 0 then { zeroLeg with active := 1, marketId := 1, side := sd, rawBasis := 50 } else zeroLeg }
private def roPostPfl (sd : UInt8) : PortfolioState := { roPfl sd with legs := fun _ => zeroLeg }
def roWitnessWorld : AbstractWorld := { witnessWorld with
  markets := mapUpdate witnessWorld.markets ⟨10, 0, 0, 0⟩ roMkt,
  portfolios := mapUpdate (mapUpdate witnessWorld.portfolios ⟨11, 0, 0, 0⟩ (roPfl SIDE_LONG)) ⟨12, 0, 0, 0⟩
    (roPfl SIDE_SHORT) }
theorem roWitness_tierA : TierAInv witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda
    roWitnessWorld where
  dexBacked := ⟨dexOf witnessDexAcct, 0, by simp [roWitnessWorld, witnessWorld], witness_dex_ok.2.1,
    by simp [roWitnessWorld, witnessWorld, witness_dex_ok.2.2.1], witness_dex_ok.2.2.2.1 ▸ Nat.zero_le _, rfl, rfl,
    pflCap_of_eq (pflCap_init (pflCap_init (pflCap_empty (dexKey := witnessDexKey) (w := witnessWorld) (fun _ _ hp =>
      nomatch hp) witness_dex_ok.2.2.2.2) (kP := ⟨11, 0, 0, 0⟩) (pNew := roPfl SIDE_LONG) (w' := { witnessWorld with
      portfolios := mapUpdate witnessWorld.portfolios ⟨11, 0, 0, 0⟩ (roPfl SIDE_LONG) }) (by simp [witnessWorld]) rfl
      rfl rfl rfl) (kP := ⟨12, 0, 0, 0⟩) (pNew := roPfl SIDE_SHORT) (w' := { witnessWorld with portfolios :=
      roWitnessWorld.portfolios }) (by simp [witnessWorld, mapUpdate_ne _ _ (by decide : (⟨12, 0, 0, 0⟩ : Pubkey) ≠
      ⟨11, 0, 0, 0⟩)]) rfl rfl rfl rfl) rfl rfl⟩
  mktGlobal := fun k m hm _ => by
    dsimp only [roWitnessWorld] at hm
    by_cases hk : k = ⟨10, 0, 0, 0⟩
    · subst hk
      cases (mapUpdate_self witnessWorld.markets ⟨10, 0, 0, 0⟩ roMkt ▸ hm)
      exact ⟨UInt64.le_refl _, UInt64.le_refl _, by decide, Or.inl rfl, fun _ => rfl, fun h => absurd h (by decide)⟩
    · exact nomatch (mapUpdate_ne _ _ hk ▸ hm)
theorem roWitness_step_nonvacuous :
    let m' := reducedMkt roMkt ((roPfl SIDE_LONG).legs 0) ((roPfl SIDE_SHORT).legs 0) 50
    let w' : AbstractWorld := { roWitnessWorld with
      markets := mapUpdate roWitnessWorld.markets ⟨10, 0, 0, 0⟩ m'
      portfolios := mapUpdate (mapUpdate roWitnessWorld.portfolios ⟨11, 0, 0, 0⟩ (roPostPfl SIDE_LONG))
        ⟨12, 0, 0, 0⟩ (roPostPfl SIDE_SHORT) }
    ReduceOnlyCloseStep witnessDexKey ⟨10, 0, 0, 0⟩ ⟨11, 0, 0, 0⟩ ⟨12, 0, 0, 0⟩ 0 0 50 POS_SCALE 0 roWitnessWorld w' ∧
      TierAStepPost witnessDexKey (dexOf witnessDexAcct).quoteMint (dexOf witnessDexAcct).vaultPda
        roWitnessWorld w' := by
  intro m' w'
  have hStep : ReduceOnlyCloseStep witnessDexKey ⟨10, 0, 0, 0⟩ ⟨11, 0, 0, 0⟩ ⟨12, 0, 0, 0⟩ 0 0 50 POS_SCALE 0
      roWitnessWorld w' := ⟨dexOf witnessDexAcct, dexOf witnessDexAcct, roMkt, m', roPfl SIDE_LONG, roPostPfl SIDE_LONG,
    roPfl SIDE_SHORT, roPostPfl SIDE_SHORT, ⟨by simp [roWitnessWorld, witnessWorld], by simp [roWitnessWorld],
    by simp [roWitnessWorld, mapUpdate_ne _ _ (by decide : (⟨11, 0, 0, 0⟩ : Pubkey) ≠ ⟨12, 0, 0, 0⟩)], by simp
    [roWitnessWorld], by decide, rfl, rfl, rfl⟩, ⟨fun _ _ hm => absurd rfl hm, by decide, rfl, by decide, rfl, by
    decide, by decide, by decide, by decide, by decide, rfl, rfl, fun _ hg => absurd hg (UInt64.lt_irrefl _),
    fun _ hl => absurd hl (UInt64.lt_irrefl _)⟩, ⟨DexPres.refl _, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ =>
    ⟨UInt64.le_refl _, UInt64.le_refl _, by decide, Or.inl rfl, fun _ => rfl, fun h => absurd h (by decide)⟩⟩, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl⟩, ⟨by simp [roPostPfl], congrArg (fun d => { w' with dex := d }) (funext fun k =>
    dite (k = witnessDexKey)
    (fun hk => by simp [hk, roWitnessWorld, witnessWorld]) (fun hk => by simp [roWitnessWorld,
    mapUpdate_ne _ _ hk]))⟩⟩
  exact ⟨hStep, reduceOnlyCloseStep_preserves_tierA roWitness_tierA hStep⟩

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractReduceOnlyWorld."

end Percolator.Verify.AbstractReduceOnlyWorld
