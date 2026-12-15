/-
  Percolator.Verify.AbstractRelyDemo — Pillar 3 (M8) Multi-Program Rely-Guarantee Demo:
  Unifies all 21 refined Core opcodes (`AbstractCore14Step` + `AbstractMaintStep` + `AbstractTradeStep`),
  instantiates `rg_n_compose` over Core + Companion LP + External SPL/Oracle, and lifts via `rg_lifts_compiled`.
-/
import Percolator.Verify.AbstractRelyGuarantee
import Percolator.Verify.AbstractCore14Demo
import Percolator.Verify.AbstractCoreMaintOps
import Percolator.Verify.AbstractCoreTradeDemo
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene
namespace Percolator.Verify.AbstractRelyDemo
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Kernels.Specs.InvMkt
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld Percolator.Verify.AbstractRelyGuarantee
open Percolator.Verify.AbstractCoreStep Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCoreAdminOps Percolator.Verify.AbstractCore14Demo Percolator.Verify.AbstractCoreMaintOps
open Percolator.Verify.AbstractCoreMaintBridge Percolator.Verify.AbstractCoreTradeOps
open Percolator.Verify.AbstractCoreTradeDemo Percolator.Verify.AbstractCoreWitness

/-! ## 1. Unified 21-Opcode Core Step & Layer-1 Forward Simulation -/
/-- Unified 21-opcode Layer-2 Core step (`AbstractCore14Step` + `AbstractMaintStep` + `AbstractTradeStep`). -/
inductive AbstractCore21Step (dexKey : Pubkey) (frozenRules : FrozenRuleMap) :
    AbstractWorld → AbstractWorld → Prop where
  | core14 {w w' : AbstractWorld} : AbstractCore14Step dexKey w w' →
      (∀ k m, w'.markets k = some m → MktGlobalInv m ∧ (∀ r, frozenRules k = some r → mktFrozenFields m = r)) →
      AbstractCore21Step dexKey frozenRules w w'
  | maint {w w' : AbstractWorld} : AbstractMaintStep w w' → AbstractCore21Step dexKey frozenRules w w'
  | trade {w w' : AbstractWorld} : AbstractTradeStep w w' → AbstractCore21Step dexKey frozenRules w w'
/-- Unified 21-opcode compiled concrete Core step over `AccountDb`. -/
inductive CompiledCore21Step (progId dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | core14 {c c' : AccountDb} : CompiledCore14Step progId dexKey hCpi c c' →
      (∀ k a, c'.accts k = some a → IsMktAcct progId a →
        MktGlobalInv (mktOf a) ∧ (∀ r, frozenRules k = some r → mktFrozenFields (mktOf a) = r)) →
      CompiledCore21Step progId dexKey frozenRules hCpi c c'
  | maint {c c' : AccountDb} : CompiledMaintSliceStep progId hCpi c c' →
      CompiledCore21Step progId dexKey frozenRules hCpi c c'
  | trade {c c' : AccountDb} : CompiledTradeSliceStep progId hCpi c c' →
      CompiledCore21Step progId dexKey frozenRules hCpi c c'
/-- Master Layer-1 forward simulation across all 21 refined Core opcodes. -/
theorem compiled_core21_refines (progId dexKey : Pubkey) (frozenRules : FrozenRuleMap) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledCore21Step progId dexKey frozenRules hCpi)
      (AbstractCore21Step dexKey frozenRules) := by
  rintro c c' w hR (⟨hC14, hM⟩ | ⟨hM⟩ | ⟨hT⟩)
  · obtain ⟨w', hR', hA⟩ := compiled_core14_refines progId dexKey hCpi c c' w hR hC14
    exact ⟨w', hR', .core14 hA fun k m hm => let ⟨a, ha, hIs, hEq⟩ := (hR'.mktRel k m).mp hm
                                             hEq ▸ hM k a ha hIs⟩
  · exact let ⟨w', hR', hA⟩ := compiled_maint_slice_refines progId hCpi c c' w hR hM
          ⟨w', hR', .maint hA⟩
  · exact let ⟨w', hR', hA⟩ := compiled_trade_slice_refines progId hCpi c c' w hR hT
          ⟨w', hR', .trade hA⟩

/-! ## 2. Pure Layer-2 21-Opcode Core Preservation -/

private abbrev DexCore (dexKey : Pubkey) (w : AbstractWorld) : Prop :=
  (∀ k d, w.dex k = some d → k = dexKey) ∧ (∃ d vBal, w.dex dexKey = some d ∧
    DexBucketsConserved d ∧ w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal)
private theorem dexCore_step {dexKey kD kV : Pubkey} {w w' : AbstractWorld} {d d' : Dex} {vBal vBal' : Nat}
    (hC : DexCore dexKey w) (hD : w.dex kD = some d) (hV : w.splBalances kV = some vBal) (hDV : d.vaultPda = kV)
    (hCon : DexBucketsConserved d → DexBucketsConserved d') (hVP : d'.vaultPda = d.vaultPda)
    (hDx : w'.dex = mapUpdate w.dex kD d') (hSp : w'.splBalances kV = some vBal')
    (hLe' : d.vaultBalance.toNat ≤ vBal → d'.vaultBalance.toNat ≤ vBal') : DexCore dexKey w' := by
  obtain ⟨hS, d0, v0, hD0, hCon0, hV0, hLe0⟩ := hC
  obtain rfl := hS kD d hD
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
  exact ⟨hDx.symm ▸ singleDex_upd hS, d', vBal', hDx.symm ▸ mapUpdate_self .., hCon hCon0,
    hVP.symm ▸ hDV.symm ▸ hSp, hLe' hLe0⟩
private theorem add_le_of_le {a amt : UInt64} {v : Nat} (hNW : v + amt.toNat < 2 ^ 64) (hLe : a.toNat ≤ v) :
    (a + amt).toNat ≤ v + amt.toNat := by
  rw [u64_add_nat (by omega)]
  omega
private theorem sub_le_of_le {a amt : UInt64} {v : Nat} (hSub : amt.toNat ≤ a.toNat) (hLe : a.toNat ≤ v) :
    (a - amt).toNat ≤ v - amt.toNat := by
  rw [u64_sub_nat hSub]
  omega
private theorem spl_sub_at {f : Pubkey → Option Nat} {kV kT : Pubkey} {v1 v2 : Nat} (hNe : kT ≠ kV) :
    mapUpdate (mapUpdate f kV v1) kT v2 kV = some v1 := (mapUpdate_ne _ _ (Ne.symm hNe)).trans (mapUpdate_self ..)
private theorem core14_preserves_dexCore {dexKey : Pubkey} {w w' : AbstractWorld}
    (hC : DexCore dexKey w) (hStep : AbstractCore14Step dexKey w w') : DexCore dexKey w' := by
  have ⟨hS, d0, v0, hD0, hCon0, hV0, hLe0⟩ := hC
  rcases hStep with (⟨⟨op, hOp⟩⟩ | ⟨⟨hOp⟩⟩) | ⟨⟨hOp⟩, hSingle⟩
  · cases op with
    | depositCollateral _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hD, _, hV, _, _, hDV, _, _, _, _, hNW, hCon, rfl⟩ := hOp
      exact dexCore_step hC hD hV hDV hCon rfl rfl (mapUpdate_self ..) (add_le_of_le hNW)
    | withdrawCollateral _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hD, _, hV, _, _, hDV, hNe, _, _, hVLe, _, _, hCon, rfl⟩ := hOp
      exact dexCore_step hC hD hV hDV hCon rfl rfl (spl_sub_at hNe) (sub_le_of_le hVLe)
    | resolveMarket kD _ =>
      obtain ⟨d, _, d', _, hD, _, _, _, _, _, _, _, _, hDS, rfl⟩ := hOp
      obtain rfl := hS kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      exact ⟨singleDex_upd hS, d', v0, mapUpdate_self .., hDS.2.2.2.2.2.1 hCon0, hDS.2.2.1 ▸ hV0, hDS.2.2.2.1 ▸ hLe0⟩
    | claimResolved kD _ _ _ pay =>
      obtain ⟨d, _, _, d', _, _, hD, _, _, _, _, _, _, _, _, _, hR, _, hN, _, hDS, _, _, _, rfl⟩ := hOp
      obtain rfl := hS kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      have hM : DexBucketsConserved { d with
          totalResidual := d.totalResidual - pay, totalCapital := d.totalCapital + pay } := by
        unfold DexBucketsConserved at hCon0 ⊢
        dsimp only
        rw [u64_sub_nat hR, u64_add_nat hN]
        omega
      exact ⟨singleDex_upd hS, d', v0, mapUpdate_self .., hDS.2.2.2.2.2.1 hM, hDS.2.2.1 ▸ hV0, hDS.2.2.2.1 ▸ hLe0⟩
  · cases ‹AbstractPoolOp› with
    | depositInsurance _ _ _ _ _ | depositBuffer _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hD, _, hV, _, hDV, _, _, _, _, hNW, _, hCon, rfl⟩ := hOp
      exact dexCore_step hC hD hV hDV hCon rfl rfl (mapUpdate_self ..) (add_le_of_le hNW)
    | withdrawInsurance _ _ _ _ _ | withdrawBuffer _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hD, _, hV, _, hDV, hNe, _, _, hVLe, _, _, hCon, rfl⟩ := hOp
      exact dexCore_step hC hD hV hDV hCon rfl rfl (spl_sub_at hNe) (sub_le_of_le hVLe)
    | startWindDown _ => exact let ⟨_, _, _, _, hEq⟩ := hOp
                               hEq ▸ hC
  · cases ‹AbstractAdminOp› with
    | initDex kD _ _ _ _ _ => obtain ⟨hNoD, _, _, rfl⟩ := hOp
                              exact nomatch (hSingle kD _ (mapUpdate_self ..) ▸ hNoD).symm.trans hD0
    | createMarket kD _ _ =>
      obtain ⟨d, hD, _, _, _, _, _, _, _, rfl⟩ := hOp
      obtain rfl := hS kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      exact ⟨hSingle, _, v0, mapUpdate_self .., hCon0, hV0, hLe0⟩
    | createPortfolio _ _ _ => exact let ⟨_, _, _, hEq⟩ := hOp
                                     hEq ▸ hC
    | updateOracle _ _ => exact let ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hEq⟩ := hOp
                                hEq ▸ hC
    | claimReward _ _ _ _ _ =>
      obtain ⟨_, _, _, _, hD, _, hV, _, hDV, hNe, _, _, hVLe, _, _, hCon, rfl⟩ := hOp
      exact dexCore_step hC hD hV hDV hCon rfl rfl (spl_sub_at hNe) (sub_le_of_le hVLe)
/-- All 21 refined Core opcodes preserve `AbstractTradeInv` in pure Layer-2 math. -/
theorem abstractCore21Step_preserves_inv (dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (w w' : AbstractWorld) (hI : AbstractTradeInv dexKey frozenRules w)
    (hStep : AbstractCore21Step dexKey frozenRules w w') : AbstractTradeInv dexKey frozenRules w' := by
  rcases hStep with ⟨hC14, hM⟩ | ⟨op, hOp⟩ | hTr
  · obtain ⟨hS', hB'⟩ := core14_preserves_dexCore ⟨hI.singleDex, hI.dexBacked⟩ hC14
    exact ⟨hS', hB', hM⟩
  · obtain ⟨d0, v0, hD0, hCon0, hV0, hLe0⟩ := hI.dexBacked
    cases op with
    | setPortfolioMatcher _ _ _ => obtain ⟨_, _, _, rfl⟩ := hOp
                                   exact ⟨hI.singleDex, hI.dexBacked, hI.mktInv⟩
    | closePortfolio _ _ => obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hOp
                            exact ⟨hI.singleDex, hI.dexBacked, hI.mktInv⟩
    | closeMarket kM =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := hOp
      refine ⟨hI.singleDex, hI.dexBacked, fun k m hm => ?_⟩
      by_cases hEq : k = kM
      · subst hEq
        exact nomatch (mapRemove_self w.markets k).symm.trans hm
      · exact hI.mktInv k m ((mapRemove_ne w.markets hEq).symm.trans hm)
    | clearDeadLeg kD kM _ =>
      obtain ⟨d, m, _, d', _, _, hD, hM0, _, _, _, _, _, _, _, hK, rfl⟩ := hOp
      obtain rfl := hI.singleDex kD d hD
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain ⟨hMI', hFrz', _, hVP', hVB', hCon'⟩ := hK (hI.mktInv kM m hM0).1 hCon0
      refine ⟨singleDex_upd hI.singleDex, ⟨d', v0, mapUpdate_self .., hCon', hVP' ▸ hV0, hVB' ▸ hLe0⟩,
        fun k mk hmk => ?_⟩
      by_cases hEq : k = kM
      · subst hEq
        cases Option.some.inj ((mapUpdate_self ..).symm.trans hmk)
        exact ⟨hMI', fun r hr => hFrz'.trans ((hI.mktInv k m hM0).2 r hr)⟩
      · exact hI.mktInv k mk ((mapUpdate_ne _ _ hEq).symm.trans hmk)
  · exact abstractTradeStep_preserves_inv dexKey frozenRules w w' hI hTr

/-! ## 3. 3-Program Rely-Guarantee Instantiation (Core + Companion LP + External SPL/Oracle) -/

/-- Environment transition that never mutates Core-owned accounts and never debits the DEX vault PDA. -/
def NoCoreMutNoVaultDebit (dexKey : Pubkey) (w w' : AbstractWorld) : Prop :=
  w'.dex = w.dex ∧ w'.markets = w.markets ∧ w'.portfolios = w.portfolios ∧
  ∀ d vBal, w.dex dexKey = some d → w.splBalances d.vaultPda = some vBal →
    ∃ vBal', w'.splBalances d.vaultPda = some vBal' ∧ vBal ≤ vBal'
/-- Core & Companion rely: either a Core-preserving CPI or a non-mutating, non-debiting step. -/
def CoreRely (dexKey : Pubkey) (frozenRules : FrozenRuleMap) (w w' : AbstractWorld) : Prop :=
  AbstractTradeInv dexKey frozenRules w' ∨ NoCoreMutNoVaultDebit dexKey w w'
private theorem coreInv_of_rely {dexKey : Pubkey} {frozenRules : FrozenRuleMap} {w w' : AbstractWorld}
    (hI : AbstractTradeInv dexKey frozenRules w) (hR : CoreRely dexKey frozenRules w w') :
    AbstractTradeInv dexKey frozenRules w' := by
  rcases hR with hC' | ⟨hD, hM, _, hV⟩
  · exact hC'
  · obtain ⟨hS, ⟨d, v, hDk, hCon, hSpl, hLe⟩, hMk⟩ := hI
    obtain ⟨v', hSpl', hMon⟩ := hV d v hDk hSpl
    exact ⟨fun k x hx => hS k x (hD ▸ hx), ⟨d, v', hD.symm ▸ hDk, hCon, hSpl', Nat.le_trans hLe hMon⟩,
      fun k x hx => hMk k x (hM ▸ hx)⟩
/-- Companion Insurance/Buffer LP step: receipt updates (never debiting vault PDA) or Core CPI. -/
inductive CompanionStep (dexKey : Pubkey) (frozenRules : FrozenRuleMap) :
    AbstractWorld → AbstractWorld → Prop where
  | receiptUpdate {w : AbstractWorld} (k : Pubkey) (bal : Nat) : (∀ d, w.dex dexKey = some d → k ≠ d.vaultPda) →
      CompanionStep dexKey frozenRules w { w with splBalances := mapUpdate w.splBalances k bal }
  | cpiCore {w w' : AbstractWorld} : AbstractCore21Step dexKey frozenRules w w' →
      CompanionStep dexKey frozenRules w w'
/-- External SPL & Oracle step: slot advance, non-vault SPL transfer, or vault SPL donation. -/
inductive ExternalStep (dexKey : Pubkey) : AbstractWorld → AbstractWorld → Prop where
  | slotAdvance {w : AbstractWorld} (s' : Nat) : w.slot ≤ s' → ExternalStep dexKey w { w with slot := s' }
  | splTransfer {w : AbstractWorld} (src dst : Pubkey) (sBal dBal : Nat) :
      (∀ d, w.dex dexKey = some d → src ≠ d.vaultPda ∧ dst ≠ d.vaultPda) →
      ExternalStep dexKey w { w with splBalances := mapUpdate (mapUpdate w.splBalances src sBal) dst dBal }
  | vaultDonation {w : AbstractWorld} (d : Dex) (vBal amt : Nat) : w.dex dexKey = some d →
      w.splBalances d.vaultPda = some vBal →
      ExternalStep dexKey w { w with splBalances := mapUpdate w.splBalances d.vaultPda (vBal + amt) }
private theorem companionStep_guar {dexKey : Pubkey} {frozenRules : FrozenRuleMap} {w w' : AbstractWorld}
    (hI : AbstractTradeInv dexKey frozenRules w) (hStep : CompanionStep dexKey frozenRules w w') :
    CoreRely dexKey frozenRules w w' := by
  rcases hStep with ⟨_, _, hNe⟩ | hC
  · exact Or.inr ⟨rfl, rfl, rfl, fun d v hD hv =>
      ⟨v, (mapUpdate_ne _ _ (Ne.symm (hNe d hD))).trans hv, Nat.le_refl _⟩⟩
  · exact Or.inl (abstractCore21Step_preserves_inv dexKey frozenRules w w' hI hC)
private theorem externalStep_guar {dexKey : Pubkey} {w w' : AbstractWorld}
    (hStep : ExternalStep dexKey w w') : NoCoreMutNoVaultDebit dexKey w w' := by
  rcases hStep with ⟨_, _⟩ | ⟨_, _, _, _, hNe⟩ | ⟨d0, v0, amt, hD0, hV0⟩
  · exact ⟨rfl, rfl, rfl, fun _ v _ hv => ⟨v, hv, Nat.le_refl _⟩⟩
  · exact ⟨rfl, rfl, rfl, fun d v hD hv => ⟨v, ((mapUpdate_ne _ _ (Ne.symm (hNe d hD).2)).trans
      (mapUpdate_ne _ _ (Ne.symm (hNe d hD).1))).trans hv, Nat.le_refl _⟩⟩
  · exact ⟨rfl, rfl, rfl, fun d v hD hv => by
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain rfl := Option.some.inj (hv.symm.trans hV0)
      exact ⟨v + amt, mapUpdate_self .., Nat.le_add_right _ _⟩⟩
/-- 3-program Rely-Guarantee roster: Core 21-op (0), Companion LP (1), External SPL/Oracle (2). -/
def percolatorModules (dexKey : Pubkey) (frozenRules : FrozenRuleMap) : Fin 3 → RGModule AbstractWorld
  | ⟨0, _⟩ => ⟨AbstractCore21Step dexKey frozenRules, CoreRely dexKey frozenRules,
      fun _ w' => AbstractTradeInv dexKey frozenRules w', AbstractTradeInv dexKey frozenRules,
      abstractCore21Step_preserves_inv dexKey frozenRules,
      abstractCore21Step_preserves_inv dexKey frozenRules, fun _ _ => coreInv_of_rely⟩
  | ⟨1, _⟩ => ⟨CompanionStep dexKey frozenRules, CoreRely dexKey frozenRules, CoreRely dexKey frozenRules,
      AbstractTradeInv dexKey frozenRules, fun _ _ => companionStep_guar,
      fun _ _ hI hS => coreInv_of_rely hI (companionStep_guar hI hS), fun _ _ => coreInv_of_rely⟩
  | ⟨2, _⟩ => ⟨ExternalStep dexKey,
      fun w w' => (∃ d v, w.dex dexKey = some d ∧ w.splBalances d.vaultPda = some v) →
        ∃ d' v', w'.dex dexKey = some d' ∧ w'.splBalances d'.vaultPda = some v',
      NoCoreMutNoVaultDebit dexKey, fun w => ∃ d v, w.dex dexKey = some d ∧ w.splBalances d.vaultPda = some v,
      fun _ _ _ => externalStep_guar, fun _ _ ⟨d, v, hD, hv⟩ hS =>
        let ⟨hDx, _, _, hV⟩ := externalStep_guar hS
        let ⟨v', hv', _⟩ := hV d v hD hv
        ⟨d, v', hDx.symm ▸ hD, hv'⟩, fun _ _ hI hR => hR hI⟩
/-- Core's guarantee satisfies Companion's rely, Companion's guarantee satisfies Core's rely (all 3 compatible). -/
theorem percolatorModules_compat (dexKey : Pubkey) (frozenRules : FrozenRuleMap) :
    PairwiseCompatible (percolatorModules dexKey frozenRules) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hNe w w' hG
  have hVC : AbstractTradeInv dexKey frozenRules w' →
      ∃ d' v', w'.dex dexKey = some d' ∧ w'.splBalances d'.vaultPda = some v' :=
    fun h => let ⟨d', v', hD', _, hS', _⟩ := h.dexBacked
             ⟨d', v', hD', hS'⟩
  match i, hi, j, hj with
  | 0, _, 0, _ | 1, _, 1, _ | 2, _, 2, _ => exact absurd rfl hNe
  | 0, _, 1, _ => exact Or.inl hG
  | 0, _, 2, _ => exact fun _ => hVC hG
  | 1, _, 0, _ => exact hG
  | 1, _, 2, _ => rcases hG with hC | ⟨hD, _, _, hV⟩
                  · exact fun _ => hVC hC
                  · exact fun ⟨d, v, hDk, hS⟩ => let ⟨v', hv', _⟩ := hV d v hDk hS
                                                 ⟨d, v', hD.symm ▸ hDk, hv'⟩
  | 2, _, 0, _ | 2, _, 1, _ => exact Or.inr hG

/-! ## 4. Compiled Multi-Program Trace Lift (`rg_lifts_compiled`) & Non-Vacuity Witness -/
/-- Interleaved compiled concrete step over `AccountDb` for Core (21 ops) + Companion LP + External. -/
inductive CompiledPercolatorStep (progId dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | core {c c' : AccountDb} : CompiledCore21Step progId dexKey frozenRules hCpi c c' →
      CompiledPercolatorStep progId dexKey frozenRules hCpi c c'
  | companion {c c' : AccountDb} : CompanionStep dexKey frozenRules (abstractOf progId c) (abstractOf progId c') →
      CompiledPercolatorStep progId dexKey frozenRules hCpi c c'
  | external {c c' : AccountDb} : ExternalStep dexKey (abstractOf progId c) (abstractOf progId c') →
      CompiledPercolatorStep progId dexKey frozenRules hCpi c c'
/-- Layer-1 forward simulation for the 3-program interleaved system. -/
theorem compiled_percolator_refines (progId dexKey : Pubkey) (frozenRules : FrozenRuleMap) (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel progId) (CompiledPercolatorStep progId dexKey frozenRules hCpi)
      (MultiModuleStep (percolatorModules dexKey frozenRules)) := by
  rintro c c' w hR (hC | hComp | hExt)
  · exact let ⟨w', hR', hA⟩ := compiled_core21_refines progId dexKey frozenRules hCpi c c' w hR hC
          ⟨w', hR', .step ⟨0, by decide⟩ hA⟩
  · exact AbsRel.unique hR (absRel_abstractOf progId c) ▸
      ⟨abstractOf progId c', absRel_abstractOf progId c', .step ⟨1, by decide⟩ hComp⟩
  · exact AbsRel.unique hR (absRel_abstractOf progId c) ▸
      ⟨abstractOf progId c', absRel_abstractOf progId c', .step ⟨2, by decide⟩ hExt⟩
/-- **Compiled Multi-Program Rely-Guarantee Trace Theorem**: lifted via `rg_lifts_compiled`! -/
theorem compiled_percolator_rg_trace (progId dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hInv₀ : ∀ i, (percolatorModules dexKey frozenRules i).inv w₀)
    (hTr : AbstractRelyGuarantee.Star (CompiledPercolatorStep progId dexKey frozenRules hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ ∀ i, (percolatorModules dexKey frozenRules i).inv wₙ :=
  rg_lifts_compiled (percolatorModules dexKey frozenRules)
    (compiled_percolator_refines progId dexKey frozenRules hCpi)
    (percolatorModules_compat dexKey frozenRules) hR₀ hInv₀ hTr
/-- Concrete non-vacuity witness on `witnessWorld` (paired with `witness_absRel`). -/
theorem rely_demo_witness_inv : ∀ i, (percolatorModules witnessDexKey (fun _ => none) i).inv witnessWorld := by
  intro ⟨i, hi⟩
  match i, hi with
  | 0, _ | 1, _ => exact trade_demo_witness_inv
  | 2, _ => exact ⟨dexOf witnessDexAcct, 0, by simp [witnessWorld], by simp [witnessWorld, witness_dex_ok.2.2.1]⟩
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractRelyDemo."
end Percolator.Verify.AbstractRelyDemo
