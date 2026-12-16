/-
  Percolator.Verify.AbstractCoreProofDemo
  Demonstrates the 10x compression payoff of Two-Tier Refinement (`Compiled ⊑ AbstractSpec`):
  1. Layer 2: `AbstractSolventInv` (DEX 5-bucket conservation + vault SPL backing +
     portfolio capital conservation + resolved-market pro-rata backing & non-overdraft)
     proved purely over `AbstractCoreStep` with ZERO `SvmState`, ZERO `ByteArray`, ZERO pointers.
  2. 3-line lift to arbitrary compiled `AccountDb` traces via `sim_lifts_inv`.
  3. Concrete non-vacuity witness inhabiting both `AbsRel` and `AbstractSolventInv`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractCoreStep
import Percolator.Verify.AbstractCoreWitness
import Percolator.Verify.AbstractCoreExecWitness
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.AbstractCoreProofDemo

open LeanSVM LeanSVM.Verify Percolator
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractTradeAndLiqSpecs
open Percolator.Verify.AbstractWorld Percolator.Verify.AbstractCoreStep
open Percolator.Verify.AbstractCoreWitness Percolator.Verify.AbstractCoreExecWitness

/-! ## 1. Layer-2 Pure Economic Invariant (Zero SVM / Zero Pointers / Zero Bytes) -/

/-- Sum of `capital + totalLockedMm` across a list of tracked portfolio keys. -/
def portfolioCreditSum (w : AbstractWorld) (ks : List Pubkey) : Nat :=
  (ks.map fun k => (w.portfolios k).elim 0
    (fun p => p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat)).sum

/-- Pure Layer-2 solvency invariant for a DEX `dexKey` with tracked portfolios `pflKeys`. -/
structure AbstractSolventInv (dexKey : Pubkey) (pflKeys : List Pubkey)
    (w : AbstractWorld) : Prop where
  singleDex : ∀ k d, w.dex k = some d → k = dexKey
  nodupKeys : pflKeys.Nodup
  trackedPfls : ∀ k p, w.portfolios k = some p → p.hdr.dex = dexKey → k ∈ pflKeys
  dexState : ∃ d vBal,
    w.dex dexKey = some d ∧ DexBucketsConserved d ∧
    w.splBalances d.vaultPda = some vBal ∧ d.vaultBalance.toNat ≤ vBal ∧
    portfolioCreditSum w pflKeys = d.totalCapital.toNat
  resolvedBacked : ∀ k m, w.markets k = some m → m.dex = dexKey →
    m.status = STATUS_RESOLVED →
    m.resolvedNum.toNat ≤ m.resolvedDen.toNat ∧
    m.totalPosPnl.toNat * m.resolvedNum.toNat ≤ m.realizedPool.toNat * m.resolvedDen.toNat

private theorem list_sum_mapUpdate {α : Type} {f : Pubkey → Option α} {g : α → Nat}
    {ks : List Pubkey} {k : Pubkey} {v v' : α} (hNd : ks.Nodup) (hMem : k ∈ ks) (hOld : f k = some v) :
    (ks.map fun x => (mapUpdate f k v' x).elim 0 g).sum + g v =
    (ks.map fun x => (f x).elim 0 g).sum + g v' := by
  induction ks with
  | nil => cases hMem
  | cons hd tl ih =>
    obtain ⟨hNotMem, hNdTl⟩ := List.nodup_cons.mp hNd
    simp only [List.map_cons, List.sum_cons]
    by_cases hEq : hd = k
    · subst hEq
      have hRest := List.map_congr_left (l := tl) (f := fun x => (mapUpdate f hd v' x).elim 0 g)
        (g := fun x => (f x).elim 0 g) fun x hx => by
          rw [mapUpdate_ne _ _ (fun (eq : x = hd) => hNotMem (eq ▸ hx))]
      rw [mapUpdate_self, hOld, hRest]
      dsimp only [Option.elim]
      omega
    · rw [mapUpdate_ne _ _ hEq]
      have hSub := ih hNdTl ((List.mem_cons.mp hMem).resolve_left (Ne.symm hEq))
      omega

private theorem creditSum_upd {w : AbstractWorld} {ks : List Pubkey} {k : Pubkey}
    {p p' : PortfolioState} (hNd : ks.Nodup) (hMem : k ∈ ks) (hOld : w.portfolios k = some p) :
    portfolioCreditSum { w with portfolios := mapUpdate w.portfolios k p' } ks +
      (p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat) =
    portfolioCreditSum w ks + (p'.hdr.capital.toNat + p'.hdr.totalLockedMm.toNat) :=
  list_sum_mapUpdate (g := fun q : PortfolioState => q.hdr.capital.toNat + q.hdr.totalLockedMm.toNat)
    (v' := p') hNd hMem hOld

private theorem credit_le_sum {w : AbstractWorld} {ks : List Pubkey} {k : Pubkey}
    {p : PortfolioState} (hMem : k ∈ ks) (hLk : w.portfolios k = some p) :
    p.hdr.capital.toNat + p.hdr.totalLockedMm.toNat ≤ portfolioCreditSum w ks := by
  unfold portfolioCreditSum
  induction ks with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hMem with rfl | hTl
    · exact hLk ▸ Nat.le_add_right _ _
    · have := ih hTl
      omega

private theorem proRata_claim_preserves_backing {T R N D p pay : Nat}
    (hBack : T * N ≤ R * D) (hpLe : p ≤ T) (hPay : pay = p * N / D) (hPayLe : pay ≤ R) :
    (T - p) * N ≤ (R - pay) * D := by
  have hDiv : pay * D ≤ p * N := hPay ▸ Nat.div_mul_le_self (p * N) D
  have h1 : (T - p) * N + p * N = T * N := by rw [← Nat.add_mul, Nat.sub_add_cancel hpLe]
  have h2 : (R - pay) * D + pay * D = R * D := by rw [← Nat.add_mul, Nat.sub_add_cancel hPayLe]
  omega

private theorem singleDex_upd {dexKey : Pubkey} {w : AbstractWorld} {d' : Dex}
    (hS : ∀ k d, w.dex k = some d → k = dexKey) :
    ∀ k d, mapUpdate w.dex dexKey d' k = some d → k = dexKey := fun k d hk =>
  if hEq : k = dexKey then hEq else hS k d ((mapUpdate_ne w.dex d' hEq).symm.trans hk)

private theorem tracked_upd {dexKey : Pubkey} {pflKeys : List Pubkey}
    {w : AbstractWorld} {kP : Pubkey} {p p' : PortfolioState}
    (hTr : ∀ k q, w.portfolios k = some q → q.hdr.dex = dexKey → k ∈ pflKeys)
    (hOld : w.portfolios kP = some p) (hDexEq : p'.hdr.dex = p.hdr.dex) :
    ∀ k q, mapUpdate w.portfolios kP p' k = some q → q.hdr.dex = dexKey → k ∈ pflKeys := by
  intro k q hq hqD
  by_cases hk : k = kP
  · subst hk
    cases Option.some.inj ((mapUpdate_self ..).symm.trans hq)
    exact hTr k p hOld (hDexEq ▸ hqD)
  · exact hTr k q ((mapUpdate_ne w.portfolios p' hk).symm.trans hq) hqD

/-! ## 2. Layer-2 Preservation Proof (Pure Typed Math, ZERO SVM!) -/

/-- `AbstractSolventInv` is preserved by every step of `AbstractCoreStep` (Op 6, 7, 16, 17). -/
theorem abstractCoreStep_preserves_solventInv (dexKey : Pubkey) (pflKeys : List Pubkey)
    (w w' : AbstractWorld) (hI : AbstractSolventInv dexKey pflKeys w)
    (hStep : AbstractCoreStep w w') : AbstractSolventInv dexKey pflKeys w' := by
  obtain ⟨op, hOp⟩ := hStep
  obtain ⟨d0, vBal0, hD0, hCon0, hV0, hVLe0, hSum0⟩ := hI.dexState
  cases op with
  | depositCollateral kD kP kS kV amt =>
    obtain ⟨d, p, vBal, _, hD, hP, hV, _, hPD, hDV, _, _, _, hCapNW, hVNW, hConStep, rfl⟩ := hOp
    obtain rfl := hI.singleDex kD d hD
    obtain rfl := Option.some.inj (hD.symm.trans hD0)
    obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
    have hDLt : d.vaultBalance.toNat + amt.toNat < 2 ^ 64 := by omega
    have hCLt : d.totalCapital.toNat + amt.toNat < 2 ^ 64 := by
      unfold DexBucketsConserved at hCon0
      omega
    have hSum := creditSum_upd (p' := { p with hdr := { p.hdr with capital := p.hdr.capital + amt } })
      hI.nodupKeys (hI.trackedPfls kP p hP hPD) hP
    have hCapAdd := (UInt64.toNat_add p.hdr.capital amt).trans (Nat.mod_eq_of_lt hCapNW)
    have hVAdd := (UInt64.toNat_add d.vaultBalance amt).trans (Nat.mod_eq_of_lt hDLt)
    have hCAdd := (UInt64.toNat_add d.totalCapital amt).trans (Nat.mod_eq_of_lt hCLt)
    refine ⟨singleDex_upd hI.singleDex, hI.nodupKeys, tracked_upd hI.trackedPfls hP rfl,
      ⟨_, vBal + amt.toNat, mapUpdate_self .., hConStep hCon0, by simp only [hDV, mapUpdate_self],
        by dsimp only
           omega,
        by change portfolioCreditSum { w with portfolios := mapUpdate w.portfolios kP _ } pflKeys = _
           dsimp only at hSum ⊢
           omega⟩, hI.resolvedBacked⟩
  | withdrawCollateral kD kP kT kV amt =>
    obtain ⟨d, p, vBal, _, hD, hP, hV, _, hPD, hDV, hNe, _, hCapLe, hVLe, _, _, hConStep, rfl⟩ := hOp
    obtain rfl := hI.singleDex kD d hD
    obtain rfl := Option.some.inj (hD.symm.trans hD0)
    obtain rfl := Option.some.inj ((hDV ▸ hV).symm.trans hV0)
    have hMemP := hI.trackedPfls kP p hP hPD
    have hCapLeTot : amt.toNat ≤ d.totalCapital.toNat := by
      have hLe := credit_le_sum hMemP hP
      omega
    have hSum := creditSum_upd (p' := { p with hdr := { p.hdr with capital := p.hdr.capital - amt } })
      hI.nodupKeys hMemP hP
    have hCapSub : (p.hdr.capital - amt).toNat = p.hdr.capital.toNat - amt.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hCapLe)
    have hVSub : (d.vaultBalance - amt).toNat = d.vaultBalance.toNat - amt.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hVLe)
    have hCSub : (d.totalCapital - amt).toNat = d.totalCapital.toNat - amt.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hCapLeTot)
    refine ⟨singleDex_upd hI.singleDex, hI.nodupKeys, tracked_upd hI.trackedPfls hP rfl,
      ⟨_, vBal - amt.toNat, mapUpdate_self .., hConStep hCon0,
        by dsimp only
           rw [hDV, mapUpdate_ne _ _ (Ne.symm hNe), mapUpdate_self],
        by dsimp only
           omega,
        by change portfolioCreditSum { w with portfolios := mapUpdate w.portfolios kP _ } pflKeys = _
           dsimp only at hSum ⊢
           omega⟩, hI.resolvedBacked⟩
  | resolveMarket kD kM =>
    obtain ⟨d, m, d', m', hD, hM, _, _, _, _, _, _, _, hDust, rfl⟩ := hOp
    obtain rfl := hI.singleDex kD d hD
    obtain rfl := Option.some.inj (hD.symm.trans hD0)
    obtain ⟨_, _, hVP, hVB, hTC, hConD, _, _, _, _, hPnl, hRN, hRD, _, hNoSweep, _, _, _, _, _⟩ := hDust
    refine ⟨singleDex_upd hI.singleDex, hI.nodupKeys, hI.trackedPfls,
      ⟨d', vBal0, mapUpdate_self .., hConD hCon0, hVP ▸ hV0, hVB ▸ hVLe0, hTC ▸ hSum0⟩, ?_⟩
    intro k mk hmk hmkD hmkSt
    dsimp only at hmk
    by_cases hkM : k = kM
    · subst hkM
      rw [mapUpdate_self] at hmk
      cases hmk
      dsimp only at hPnl hRN hRD hNoSweep
      rw [hRN, hRD, hPnl, UInt64ArithAuto.toNat_min]
      refine ⟨Nat.min_le_right _ _, ?_⟩
      by_cases hT0 : m.totalPosPnl = 0
      · rw [hT0]
        simp
      · rw [(hNoSweep hT0).2]
        dsimp only
        rw [Nat.mul_comm m.totalPosPnl.toNat]
        exact Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
    · rw [mapUpdate_ne _ _ hkM] at hmk
      exact hI.resolvedBacked k mk hmk hmkD hmkSt
  | claimResolved kD kM kP idx pay =>
    obtain ⟨d, m, p, d', m', p', hD, hM, hP, hMD, hPD, hSt, _, _, hPay, hLeR, hLeRes,
      hCapNW, hTotNW, hPnlLe, hDust, hHdr', _, _, rfl⟩ := hOp
    obtain rfl := hI.singleDex kD d hD
    obtain rfl := Option.some.inj (hD.symm.trans hD0)
    obtain ⟨_, _, hVP, hVB, hTC, hConD, _, _, _, _, hPnl', hRN', hRD', _, hNoSweep, _, _, _, _, _⟩ := hDust
    have hConMid : DexBucketsConserved
        { d with totalResidual := d.totalResidual - pay, totalCapital := d.totalCapital + pay } := by
      unfold DexBucketsConserved at hCon0 ⊢
      dsimp only
      have hSubR := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLeRes)
      have hAddC : (d.totalCapital + pay).toNat = d.totalCapital.toNat + pay.toNat := by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt hTotNW]
      omega
    have hSum := creditSum_upd (p' := p') hI.nodupKeys (hI.trackedPfls kP p hP hPD) hP
    have hCapAdd : (p.hdr.capital + pay).toNat = p.hdr.capital.toNat + pay.toNat :=
      (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt hCapNW)
    have hTotAdd : (d.totalCapital + pay).toNat = d.totalCapital.toNat + pay.toNat :=
      (UInt64.toNat_add _ _).trans (Nat.mod_eq_of_lt hTotNW)
    refine ⟨singleDex_upd hI.singleDex, hI.nodupKeys, tracked_upd hI.trackedPfls hP (by rw [hHdr']),
      ⟨d', vBal0, mapUpdate_self .., hConD hConMid, hVP ▸ hV0, hVB ▸ hVLe0, by
        change portfolioCreditSum { w with portfolios := mapUpdate w.portfolios kP p' } pflKeys = _
        dsimp only at hTC ⊢
        rw [hTC, hTotAdd]
        rw [hHdr'] at hSum
        dsimp only at hSum
        omega⟩, ?_⟩
    intro k mk hmk hmkD hmkSt
    dsimp only at hmk
    by_cases hkM : k = kM
    · subst hkM
      rw [mapUpdate_self] at hmk
      cases hmk
      obtain ⟨hRatio, hBack⟩ := hI.resolvedBacked k m hM hMD hSt
      dsimp only at hPnl' hRN' hRD' hNoSweep
      refine ⟨hRN' ▸ hRD' ▸ hRatio, ?_⟩
      by_cases hZ : m.totalPosPnl - (p.legs idx).posPnl = 0
      · rw [hPnl', hZ]
        simp
      · rw [(hNoSweep hZ).2]
        dsimp only
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hPnlLe),
            UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hLeR)]
        exact proRata_claim_preserves_backing hBack hPnlLe hPay hLeR
    · rw [mapUpdate_ne _ _ hkM] at hmk
      exact hI.resolvedBacked k mk hmk hmkD hmkSt

/-! ## 3. Three-Line Lift to Arbitrary Compiled `AccountDb` Traces -/

/-- **Compiled Trace Solvency Theorem**: `AbstractSolventInv` holds across arbitrary
    compiled `AccountDb` traces of Op 6, Op 7, Op 16, and Op 17 — lifted in 3 lines! -/
theorem compiled_core_trace_solventInv (progId dexKey : Pubkey) (pflKeys : List Pubkey)
    (hCpi : VerifyCpiHandler) {c₀ cₙ : AccountDb} {w₀ : AbstractWorld}
    (hR₀ : AbsRel progId c₀ w₀) (hI₀ : AbstractSolventInv dexKey pflKeys w₀)
    (hTr : AbstractTrace (CompiledCoreSliceStep progId hCpi) c₀ cₙ) :
    ∃ wₙ, AbsRel progId cₙ wₙ ∧ AbstractSolventInv dexKey pflKeys wₙ :=
  sim_lifts_inv (compiled_core_slice_refines progId hCpi)
    (abstractCoreStep_preserves_solventInv dexKey pflKeys) hR₀ hI₀ hTr

/-! ## 4. Concrete Non-Vacuity Witness (`AbsRel` & `AbstractSolventInv` Inhabited) -/

/-- Non-vacuity: `AbsRel` is inhabited on the concrete `witnessDb` state. -/
theorem demo_witness_absRel : AbsRel witnessProg witnessDb witnessWorld := witness_absRel

/-- Non-vacuity: `AbstractSolventInv` holds on `witnessWorld`. -/
theorem demo_witness_solventInv : AbstractSolventInv witnessDexKey [] witnessWorld where
  singleDex := fun k d hd => if h : k = witnessDexKey then h else by simp [witnessWorld, h] at hd
  nodupKeys := List.nodup_nil
  trackedPfls := fun _ _ hp => nomatch hp
  dexState := ⟨dexOf witnessDexAcct, 0, by simp [witnessWorld], witness_dex_ok.2.1,
    by simp [witnessWorld, witness_dex_ok.2.2.1], witness_dex_ok.2.2.2.1.symm ▸ Nat.zero_le _,
    witness_dex_ok.2.2.2.2.symm ▸ rfl⟩
  resolvedBacked := fun _ _ hm => nomatch hm

/-- Funded executable transition witness: `execDb` satisfies `AbstractSolventInv`, executes real
    compiled Op 16 → Op 17 (`capital: 100 → 120`), and preserves `AbstractSolventInv` end-to-end
    via `compiled_core_trace_solventInv`. -/
theorem demo_exec_trace_solventInv :
    ∃ c2 w2 f2,
      AbstractTrace (CompiledCoreSliceStep execPid defaultCpiHandler) execDb c2 ∧
      AbsRel execPid c2 w2 ∧ AbstractSolventInv execDexKey [execPflKey] w2 ∧
      c2.accts execPflKey = some f2 ∧ (pflOf f2).capital = 120 := by
  obtain ⟨hS, hTrP, hD, hV, hP, hM⟩ := execDb_abstract_init
  have hI0 : AbstractSolventInv execDexKey [execPflKey] (abstractOf execPid execDb) :=
    ⟨hS, by decide, hTrP,
      ⟨dexOf execDexAcct, 120, hD, execDex_facts.2.2.2.2.2.2.2.2.2, hV,
        execDex_facts.2.2.2.1.symm ▸ Nat.le_refl _,
        by simp only [portfolioCreditSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
             hP, Option.elim, Nat.add_zero]
           have hC : (pflOf execPflAcct).capital = 100 := execPfl_facts.2.2.2.1
           have hM0 : (pflOf execPflAcct).totalLockedMm = 0 := execPfl_facts.2.2.2.2.1
           have hT : (dexOf execDexAcct).totalCapital = 100 := execDex_facts.2.2.2.2.1
           rw [hC, hM0, hT]
           rfl⟩,
      fun k m hm _ hSt => absurd hSt (hM k m hm)⟩
  obtain ⟨_, c2, _, f2, _, _, hTr, _, _, _, _, hf2, hCap2⟩ := execDb_op16_op17_trace
  obtain ⟨w2, hR2, hI2⟩ := compiled_core_trace_solventInv execPid execDexKey [execPflKey]
    defaultCpiHandler (absRel_abstractOf execPid execDb) hI0 hTr
  exact ⟨c2, w2, f2, hTr, hR2, hI2, hf2, hCap2⟩

end Percolator.Verify.AbstractCoreProofDemo

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreProofDemo."
