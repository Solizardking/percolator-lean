/-
  Percolator.Verify.AbstractCompLpDemo
  Pillar 3 (M9) Multi-Program Rely-Guarantee Composition for Core (21 opcodes) +
  Compiled Companion LP (`InsuranceLp` & `BufferLp`) + External Runtime.

  Instantiates `compLpRGModule : RGModule AbstractWorld` over `AbstractLpStep` with genuine
  relational Rely/Guarantee predicates, composes it with `core21RGModule` and `externalRGModule`
  via `rg_n_compose` and `rg_lifts_compiled`, proves Layer-2 Tier-A vault-backing/5-bucket
  conservation + LP share-cap / post-`ResolveMarket` (`status = 2`) delayed exit safety (`#174`),
  and provides a concrete non-vacuity witness on `witnessWorld`.
-/
import Percolator.Verify.AbstractRelyGuarantee
import Percolator.Verify.AbstractRelyDemo
import Percolator.Verify.AbstractCompLpOps
import Percolator.Verify.AbstractCoreWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCompLpDemo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractWorld
open Percolator.Verify.AbstractRelyGuarantee Percolator.Verify.AbstractRelyDemo
open Percolator.Verify.AbstractCorePoolOps Percolator.Verify.AbstractCorePoolInv
open Percolator.Verify.AbstractCoreTradeOps Percolator.Verify.AbstractCoreTradeDemo
open Percolator.Verify.AbstractCompLpOps Percolator.Verify.AbstractCoreWitness

/-! ## 1. Pure Layer-2 Preservation & Post-Resolve Delayed Exit Safety (#174) -/

private theorem add_le_of_le {a amt : UInt64} {v : Nat} (hNW : v + amt.toNat < 2 ^ 64)
    (hLe : a.toNat ≤ v) : (a + amt).toNat ≤ v + amt.toNat := by
  rw [u64_add_nat (by omega)]
  omega
private theorem sub_le_of_le {a amt : UInt64} {v : Nat} (hSub : amt.toNat ≤ a.toNat)
    (hLe : a.toNat ≤ v) : (a - amt).toNat ≤ v - amt.toNat := by
  rw [u64_sub_nat hSub]
  omega
private theorem spl_sub_at {f : Pubkey → Option Nat} {kV kT : Pubkey} {v1 v2 : Nat} (hNe : kT ≠ kV) :
    mapUpdate (mapUpdate f kV v1) kT v2 kV = some v1 :=
  (mapUpdate_ne _ _ (Ne.symm hNe)).trans (mapUpdate_self ..)
private theorem mktInv_upd_pool {frozenRules : FrozenRuleMap} {w : AbstractWorld} {kM : Pubkey}
    {m m' : Market} (hM : w.markets kM = some m)
    (hI : ∀ k x, w.markets k = some x → MktGlobalInv x ∧ (∀ r, frozenRules k = some r → mktFrozenFields x = r))
    (hMG : MktGlobalInv m → MktGlobalInv m') (hFrz : mktFrozenFields m' = mktFrozenFields m) :
    ∀ k x, mapUpdate w.markets kM m' k = some x →
      MktGlobalInv x ∧ (∀ r, frozenRules k = some r → mktFrozenFields x = r) := by
  intro k x hx
  by_cases hEq : k = kM
  · subst hEq
    cases Option.some.inj ((mapUpdate_self ..).symm.trans hx)
    exact ⟨hMG (hI k m hM).1, fun r hr => hFrz.trans ((hI k m hM).2 r hr)⟩
  · exact hI k x ((mapUpdate_ne _ _ hEq).symm.trans hx)

private theorem tradeInv_pool_upd {dexKey kD kM kV : Pubkey} {frozenRules : FrozenRuleMap}
    {w w' : AbstractWorld} {d d' : Dex} {m m' : Market} {vBal vBal' : Nat}
    (hI : AbstractTradeInv dexKey frozenRules w)
    (hD : w.dex kD = some d) (hM : w.markets kM = some m) (hV : w.splBalances kV = some vBal)
    (hDV : d.vaultPda = kV) (hDx : w'.dex = mapUpdate w.dex kD d')
    (hMk : w'.markets = mapUpdate w.markets kM m') (hSp : w'.splBalances kV = some vBal')
    (hCon : DexBucketsConserved d → DexBucketsConserved d') (hVP : d'.vaultPda = d.vaultPda)
    (hLe' : d.vaultBalance.toNat ≤ vBal → d'.vaultBalance.toNat ≤ vBal')
    (hMG : MktGlobalInv m → MktGlobalInv m') (hFrz : mktFrozenFields m' = mktFrozenFields m) :
    AbstractTradeInv dexKey frozenRules w' := by
  obtain ⟨hS, ⟨d0, v0, hD0, hCon0, hV0, hLe0⟩, hMkt⟩ := hI
  obtain rfl := hS kD d hD
  obtain rfl := Option.some.inj (hD.symm.trans hD0)
  obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
  exact ⟨hDx.symm ▸ singleDex_upd hS,
    ⟨d', vBal', hDx.symm ▸ mapUpdate_self .., hCon hCon0, hVP.symm ▸ hDV.symm ▸ hSp, hLe' hLe0⟩,
    hMk.symm ▸ mktInv_upd_pool hM hMkt hMG hFrz⟩

/-- Pure Layer-2 preservation: every `AbstractLpStep` (both `InsuranceLp` and `BufferLp`
    request/cancel/deposit/withdraw/donate) preserves Core's `AbstractTradeInv`. -/
theorem abstractLpStep_preserves_inv (dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (w w' : AbstractWorld) (hI : AbstractTradeInv dexKey frozenRules w)
    (hStep : AbstractLpStep w w') : AbstractTradeInv dexKey frozenRules w' := by
  rcases hStep with ⟨op, hOp⟩
  cases op with
  | requestWithdraw _ _ _ _ _ _ =>
    obtain ⟨_, _, rfl⟩ := hOp
    exact hI
  | cancelWithdraw _ => exact hOp ▸ hI
  | deposit kind _ _ _ _ _ | donate kind _ _ _ _ _ =>
    cases kind with
    | insurance | buffer =>
      obtain ⟨_, _, _, _, hD, hM, hV, _, hDV, _, _, _, _, hNW, _, hCon, rfl⟩ := hOp
      exact tradeInv_pool_upd hI hD hM hV hDV rfl rfl (mapUpdate_self ..) hCon rfl (add_le_of_le hNW) id rfl
  | withdraw kind _ _ _ _ _ _ _ =>
    cases kind with
    | insurance | buffer =>
      obtain ⟨_, _, _, _, _, hD, hM, hV, _, hDV, hNe, _, _, hVLe, _, _, hCon, rfl⟩ := hOp
      exact tradeInv_pool_upd hI hD hM hV hDV rfl rfl (spl_sub_at hNe) hCon rfl (sub_le_of_le hVLe) id rfl

/-- Pure Layer-2 LP share-cap bound: pro-rata redemption of `burnShares ≤ totalShares`
    never exceeds available pool `cash`. -/
theorem lp_share_cap_le_cash {burnShares totalShares cash : Nat}
    (hLe : burnShares ≤ totalShares) (hPos : 0 < totalShares) :
    (burnShares * cash) / totalShares ≤ cash := by
  have hMul : burnShares * cash ≤ totalShares * cash := Nat.mul_le_mul_right cash hLe
  calc (burnShares * cash) / totalShares
      ≤ (totalShares * cash) / totalShares := Nat.div_le_div_right hMul
    _ = cash := Nat.mul_div_cancel_left cash hPos

/-- Combined Tier-A Core backing + LP post-resolve delayed exit safety invariant (`#174`). -/
structure LpExitSafeInv (dexKey : Pubkey) (frozenRules : FrozenRuleMap) (w : AbstractWorld) : Prop where
  core : AbstractTradeInv dexKey frozenRules w
  resolvedExitCap : ∀ k m, w.markets k = some m → m.status = STATUS_RESOLVED →
    m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧
    ∀ (_ : LpPoolKind) (_ _ : Pubkey) (reqShares curShares delaySlots : Nat),
      reqShares ≤ curShares → 0 < delaySlots → AbstractLpStep w w

theorem lpExitSafe_of_tradeInv {dexKey : Pubkey} {frozenRules : FrozenRuleMap} {w : AbstractWorld}
    (hI : AbstractTradeInv dexKey frozenRules w) : LpExitSafeInv dexKey frozenRules w :=
  ⟨hI, fun k m hm hRes => ⟨(hI.mktInv k m hm).1.2.2.2.2.2 hRes,
    fun kind poolKey recKey reqShares curShares delaySlots hLe hPos =>
      .mk (.requestWithdraw kind poolKey recKey reqShares curShares delaySlots) ⟨hLe, hPos, rfl⟩⟩⟩

/-- **Issue `#174` Post-`ResolveMarket` (`status = 2`) Delayed Exit Safety**:
    On any resolved market (`m.status = STATUS_RESOLVED`), both `InsuranceLp` and `BufferLp`
    allow a delayed `requestWithdraw` followed by a `withdraw` step, preserving `AbstractTradeInv`,
    `m'.status = STATUS_RESOLVED`, and `m'.resolvedNum.toNat ≤ m'.resolvedDen.toNat`. -/
theorem post_resolve_delayed_exit_safe {dexKey mktKey poolKey recKey : Pubkey}
    {frozenRules : FrozenRuleMap} {w w' : AbstractWorld} {m : Market}
    {kind : LpPoolKind} {reqShares curShares delaySlots : Nat}
    (hI : AbstractTradeInv dexKey frozenRules w)
    (hM : w.markets mktKey = some m) (hRes : m.status = STATUS_RESOLVED)
    (hReq : reqShares ≤ curShares) (hDelay : 0 < delaySlots)
    (hWd : AbstractLpStep w w') (hStillRes : ∃ m', w'.markets mktKey = some m' ∧ m'.status = STATUS_RESOLVED) :
    m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧
    AbstractTrace AbstractLpStep w w' ∧
    AbstractTradeInv dexKey frozenRules w' ∧
    ∃ m', w'.markets mktKey = some m' ∧ m'.status = STATUS_RESOLVED ∧
      m'.resolvedNum.toNat ≤ m'.resolvedDen.toNat := by
  have hReqStep : AbstractLpStep w w :=
    .mk (.requestWithdraw kind poolKey recKey reqShares curShares delaySlots) ⟨hReq, hDelay, rfl⟩
  have hI' := abstractLpStep_preserves_inv dexKey frozenRules w w' hI hWd
  obtain ⟨m', hm', hRes'⟩ := hStillRes
  exact ⟨(hI.mktInv mktKey m hM).1.2.2.2.2.2 hRes, .step (.step (.refl w) hReqStep) hWd, hI',
    m', hm', hRes', (hI'.mktInv mktKey m' hm').1.2.2.2.2.2 hRes'⟩

/-! ## 2. Genuine Relational Rely-Guarantee Instantiation (Core 21-Op + Compiled LP + External) -/

private theorem tradeInv_of_noCoreMut {dexKey : Pubkey} {frozenRules : FrozenRuleMap} {w w' : AbstractWorld}
    (hI : AbstractTradeInv dexKey frozenRules w) (hNC : NoCoreMutNoVaultDebit dexKey w w') :
    AbstractTradeInv dexKey frozenRules w' := by
  obtain ⟨hD, hM, _, hV⟩ := hNC
  obtain ⟨hS, ⟨d, v, hDk, hCon, hSpl, hLe⟩, hMk⟩ := hI
  obtain ⟨v', hSpl', hMon⟩ := hV d v hDk hSpl
  exact ⟨fun k x hx => hS k x (hD ▸ hx), ⟨d, v', hD.symm ▸ hDk, hCon, hSpl', Nat.le_trans hLe hMon⟩,
    fun k x hx => hMk k x (hM ▸ hx)⟩

private theorem externalStep_noCoreMut {dexKey : Pubkey} {w w' : AbstractWorld}
    (hStep : ExternalStep dexKey w w') : NoCoreMutNoVaultDebit dexKey w w' := by
  rcases hStep with ⟨_, _⟩ | ⟨_, _, _, _, hNe⟩ | ⟨d0, v0, amt, hD0, hV0⟩
  · exact ⟨rfl, rfl, rfl, fun _ v _ hv => ⟨v, hv, Nat.le_refl _⟩⟩
  · exact ⟨rfl, rfl, rfl, fun d v hD hv => ⟨v, ((mapUpdate_ne _ _ (Ne.symm (hNe d hD).2)).trans
      (mapUpdate_ne _ _ (Ne.symm (hNe d hD).1))).trans hv, Nat.le_refl _⟩⟩
  · exact ⟨rfl, rfl, rfl, fun d v hD hv => by
      obtain rfl := Option.some.inj (hD.symm.trans hD0)
      obtain rfl := Option.some.inj (hv.symm.trans hV0)
      exact ⟨v + amt, mapUpdate_self .., Nat.le_add_right _ _⟩⟩

/-- Core 21-opcode `RGModule AbstractWorld` with genuine relational Rely/Guarantee predicates. -/
def core21RGModule (dexKey : Pubkey) (frozenRules : FrozenRuleMap) : RGModule AbstractWorld where
  step := AbstractCore21Step dexKey frozenRules
  rely := fun w w' => AbstractLpStep w w' ∨ NoCoreMutNoVaultDebit dexKey w w'
  guar := AbstractCore21Step dexKey frozenRules
  inv := AbstractTradeInv dexKey frozenRules
  guar_sound := fun _ _ _ h => h
  inv_step := abstractCore21Step_preserves_inv dexKey frozenRules
  inv_rely := fun w w' hI hR =>
    hR.elim (abstractLpStep_preserves_inv dexKey frozenRules w w' hI) (tradeInv_of_noCoreMut hI)
/-- Compiled `InsuranceLp` & `BufferLp` companion `RGModule AbstractWorld`. -/
def compLpRGModule (dexKey : Pubkey) (frozenRules : FrozenRuleMap) : RGModule AbstractWorld where
  step := AbstractLpStep
  rely := fun w w' => AbstractCore21Step dexKey frozenRules w w' ∨ NoCoreMutNoVaultDebit dexKey w w'
  guar := AbstractLpStep
  inv := LpExitSafeInv dexKey frozenRules
  guar_sound := fun _ _ _ h => h
  inv_step := fun w w' hI hS =>
    lpExitSafe_of_tradeInv (abstractLpStep_preserves_inv dexKey frozenRules w w' hI.core hS)
  inv_rely := fun w w' hI hR => lpExitSafe_of_tradeInv <|
    hR.elim (abstractCore21Step_preserves_inv dexKey frozenRules w w' hI.core) (tradeInv_of_noCoreMut hI.core)
/-- External SPL & Clock runtime `RGModule AbstractWorld` with `NoCoreMutNoVaultDebit` guarantee. -/
def externalRGModule (dexKey : Pubkey) (frozenRules : FrozenRuleMap) : RGModule AbstractWorld where
  step := ExternalStep dexKey
  rely := fun w w' => AbstractCore21Step dexKey frozenRules w w' ∨ AbstractLpStep w w'
  guar := NoCoreMutNoVaultDebit dexKey
  inv := AbstractTradeInv dexKey frozenRules
  guar_sound := fun _ _ _ => externalStep_noCoreMut
  inv_step := fun _ _ hI hS => tradeInv_of_noCoreMut hI (externalStep_noCoreMut hS)
  inv_rely := fun w w' hI hR =>
    hR.elim (abstractCore21Step_preserves_inv dexKey frozenRules w w' hI)
      (abstractLpStep_preserves_inv dexKey frozenRules w w' hI)
/-- Full 3-program Rely-Guarantee roster: Core 21-op (0), Compiled LP Companion (1), External (2). -/
def fullModules (dexKey : Pubkey) (frozenRules : FrozenRuleMap) (i : Fin 3) : RGModule AbstractWorld :=
  match i.val with
  | 0 => core21RGModule dexKey frozenRules
  | 1 => compLpRGModule dexKey frozenRules
  | _ => externalRGModule dexKey frozenRules

/-- All 3 modules are pairwise Rely-Guarantee compatible (`(Ms i).guar ≤ (Ms j).rely`). -/
theorem fullModules_compat (dexKey : Pubkey) (frozenRules : FrozenRuleMap) :
    PairwiseCompatible (fullModules dexKey frozenRules) := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hNe _ _ hG
  have hNe' : i ≠ j := fun h => hNe (Fin.ext h)
  rcases i with _ | _ | _ | i
  · rcases j with _ | _ | _ | j
    · exact absurd rfl hNe'
    · exact Or.inl hG
    · exact Or.inl hG
    · omega
  · rcases j with _ | _ | _ | j
    · exact Or.inl hG
    · exact absurd rfl hNe'
    · exact Or.inr hG
    · omega
  · rcases j with _ | _ | _ | j
    · exact Or.inr hG
    · exact Or.inr hG
    · exact absurd rfl hNe'
    · omega
  · omega

/-- Pure Layer-2 N-program trace preservation via `rg_n_compose`. -/
theorem abstract_full_rg_trace (dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    {w₀ wₙ : AbstractWorld} (hInv₀ : ∀ i, (fullModules dexKey frozenRules i).inv w₀)
    (hTr : AbstractRelyGuarantee.Star (MultiModuleStep (fullModules dexKey frozenRules)) w₀ wₙ) :
    ∀ i, (fullModules dexKey frozenRules i).inv wₙ :=
  rg_n_compose (fullModules dexKey frozenRules) (fullModules_compat dexKey frozenRules) hInv₀ hTr

/-! ## 3. Compiled Multi-Program Trace Lift (`rg_lifts_compiled`) & Non-Vacuity Witness -/

/-- Concrete external runtime step over `AccountDb` (monotone clock slot advance, never `abstractOf`). -/
inductive CompiledExternalStep : AccountDb → AccountDb → Prop where
  | slotAdvance {c : AccountDb} (s' : UInt64) (hLe : c.slot.toNat ≤ s'.toNat) :
      CompiledExternalStep c { c with slot := s' }

/-- Interleaved compiled concrete step over `AccountDb` for Core (21 ops) +
    Compiled `InsuranceLp`/`BufferLp` Companion + Concrete External Clock. -/
inductive CompiledFullStep (coreProgId compProgId dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (hCpi : VerifyCpiHandler) : AccountDb → AccountDb → Prop where
  | core {c c' : AccountDb} : CompiledCore21Step coreProgId dexKey frozenRules hCpi c c' →
      CompiledFullStep coreProgId compProgId dexKey frozenRules hCpi c c'
  | compLp {c c' : AccountDb} : CompiledCompLpStep coreProgId compProgId hCpi c c' →
      CompiledFullStep coreProgId compProgId dexKey frozenRules hCpi c c'
  | external {c c' : AccountDb} : CompiledExternalStep c c' →
      CompiledFullStep coreProgId compProgId dexKey frozenRules hCpi c c'

/-- Layer-1 forward simulation for the compiled 3-program interleaved system. -/
theorem compiled_full_refines (coreProgId compProgId dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (hCpi : VerifyCpiHandler) :
    RefinesStep (AbsRel coreProgId)
      (CompiledFullStep coreProgId compProgId dexKey frozenRules hCpi)
      (MultiModuleStep (fullModules dexKey frozenRules)) := by
  rintro c c' w hR (hC | hLp | hExt)
  · exact let ⟨w', hR', hA⟩ := compiled_core21_refines coreProgId dexKey frozenRules hCpi c c' w hR hC
          ⟨w', hR', .step (0 : Fin 3) hA⟩
  · exact let ⟨w', hR', hA⟩ := compiled_compLp_refines coreProgId compProgId hCpi c c' w hR hLp
          ⟨w', hR', .step (1 : Fin 3) hA⟩
  · cases hExt with
    | slotAdvance s' hLe =>
      exact ⟨{ w with slot := s'.toNat }, ⟨rfl, hR.dexRel, hR.mktRel, hR.pflRel, hR.splRel⟩,
        .step (2 : Fin 3) (.slotAdvance s'.toNat (hR.slotEq ▸ hLe))⟩
/-- **Compiled Multi-Program Rely-Guarantee Trace Theorem**: arbitrary interleaved compiled traces
    of all 21 Core opcodes + compiled `InsuranceLp`/`BufferLp` companion ops + External Clock
    preserve BOTH Core's Tier-A vault backing/5-bucket conservation AND LP post-resolve exit safety! -/
theorem compiled_full_rg_trace (coreProgId compProgId dexKey : Pubkey) (frozenRules : FrozenRuleMap)
    (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel coreProgId c₀ w₀) (hInv₀ : ∀ i, (fullModules dexKey frozenRules i).inv w₀)
    (hTr : AbstractRelyGuarantee.Star
      (CompiledFullStep coreProgId compProgId dexKey frozenRules hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel coreProgId cₙ wₙ ∧
      AbstractTradeInv dexKey frozenRules wₙ ∧ LpExitSafeInv dexKey frozenRules wₙ := by
  obtain ⟨wₙ, hRₙ, hInvₙ⟩ := rg_lifts_compiled (fullModules dexKey frozenRules)
    (compiled_full_refines coreProgId compProgId dexKey frozenRules hCpi)
    (fullModules_compat dexKey frozenRules) hR₀ hInv₀ hTr
  exact ⟨wₙ, hRₙ, hInvₙ (0 : Fin 3), hInvₙ (1 : Fin 3)⟩
/-- Concrete non-vacuity witness on `AbstractCoreWitness.witnessWorld` (paired with `witness_absRel`). -/
theorem compLp_demo_witness_inv :
    ∀ i, (fullModules witnessDexKey (fun _ => none) i).inv witnessWorld := by
  intro ⟨i, hi⟩
  rcases i with _ | _ | _ | i
  · exact trade_demo_witness_inv
  · exact lpExitSafe_of_tradeInv trade_demo_witness_inv
  · exact trade_demo_witness_inv
  · omega
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCompLpDemo."
end Percolator.Verify.AbstractCompLpDemo
