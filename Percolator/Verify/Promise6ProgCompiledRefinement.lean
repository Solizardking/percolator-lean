/-
  Percolator.Verify.Promise6ProgCompiledRefinement — 6-program compiled refinement via `OpContractAuto` (#176/#206 G2).
  PROVED (`[propext, Classical.choice, Quot.sound]`, 0 `WaveHandlers` premise): `coreOpContract` (Core 21/21),
  `core_invalid_op_fails`, `core_txTrace_inv`, `core_txTrace_refines_stutter`, `Percolator6ChainRel`,
  `core_compiled_refines_stutter`, `noncore_compiled_refines_stutter`, `percolator6_compiled_trace_safe`,
  `compiled_6prog_refinement_witness` (Op 7 `WithdrawCollateral 40`, `100 → 60`, + `LimitMatcher`).
  BOUNDARIES: the 5 CPI companions assume `CoreRely w c c'` (lamport-only on Core, no vault SPL debits or Core-mutating
  CPIs). `s.iReserved = 0` mirrors `InsuranceModule` queuing shares without reserving Core cash.
-/
import LeanSVM.Verify.OpContractAuto
import Percolator.Verify.PromiseCrossProgram6
import Percolator.Verify.Promise6ProgRg
import Percolator.Verify.PromiseCoreWaveHandlersLiq
import Percolator.Verify.PromiseCoreMktInsLaw
import Percolator.Verify.PromiseCoreFlatWithdrawFwd

set_option autoImplicit false

namespace Percolator.Verify.Promise6ProgCompiledRefinement

open LeanSVM LeanSVM.Verify Percolator.Verify.TypedChainComposition Percolator.Verify.TypedToken2022Guard
open LeanSVM.Verify.OpContractAuto (OpContract TxPred TxStep Committed)
open Percolator.Verify.AbstractWorld (AbstractTrace RefinesStutterStep)
open Percolator.Verify.PromiseCrossProgram6 Percolator.Verify.Promise6ProgRg
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (wChain withdrawMetas wReady op7_flat_withdraw_exists)

/-! ## 1. `OpContract` instantiation for all 21 Core opcodes -/

/-- Admissibility predicate for `OpContractAuto.TxStep` on `Core.dispatch` (top-level txs, `linked = []`). -/
def CoreAdm (w : TypedWorld) : TxPred := fun c ms sg ix hCpi linked =>
  CpiPolicyAgave w.progId hCpi ∧ Token2022NoOwnerEscalation w.progId hCpi ∧
  ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg ∧ w.TxVaultScope c ms sg ix hCpi ∧ linked = []

/-- Post-state spec of committed `Core.dispatch` runs (`StepFacts`, unchanged slot, and `MktInsStepLaw`). -/
def CoreOpSpec (w : TypedWorld) (op : UInt8) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (c' : Chain) : Prop :=
  linked = [] → CpiPolicyAgave w.progId hCpi → Token2022NoOwnerEscalation w.progId hCpi →
  ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg → w.TxVaultScope c ms sg ix hCpi →
  w.Inv c → ∃ o : LiveOp, o.code = op ∧ StepFacts w (.live o) c c' ∧ c'.slot = c.slot ∧
    ∀ k a a', c.accts k = some a → c'.accts k = some a' → AbstractInsuranceSpecs.MktInsStepLaw w.progId sg a a'

/-- **`OpContract` for `Percolator.Core.dispatch` across all 21 live opcodes** (0 `WaveHandlers` premise). -/
def coreOpContract (w : TypedWorld) (op : UInt8) : OpContract w.progId Percolator.Core.dispatch op where
  Enabled := fun c ms sg ix hCpi linked => CoreAdm w c ms sg ix hCpi linked ∧ w.Inv c
  Spec := CoreOpSpec w op
  Foot := fun ms k => metaIsWritable ms k = true
  sound {c ms sg ix hCpi linked t} hB hOp hRun hLnk hPol h22 hSig hScope hInv := by
    subst hLnk
    rw [LinkedCpiAuto.serializeTxWithLinkedCpi_nil] at hRun
    obtain ⟨o, hCode, hH⟩ := routeOK hB hRun
    exact ⟨o, hCode.symm.trans hOp, (PromiseCoreWaveHandlersLiq.core_wave_handlers w).get o c ms sg ix hCpi t hB
      hInv hPol h22 hSig hH (hScope o t hCode hRun), rfl, fun _ _ _ ha ha' =>
      PromiseCoreMktInsLaw.core_dispatch_mktInsStepLaw w hB hInv hPol h22 hSig hScope hRun ha ha'⟩
  frame {c ms sg ix hCpi linked t} _ _ _ k hClean := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq c ms sg t ((Bool.not_eq_true _).mp hClean)]

/-- Invalid / dead Core opcodes fail to commit (so `coreOpContract` holds vacuously for them). -/
theorem core_invalid_op_fails {pid : Pubkey} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hBad : ∀ o : LiveOp, o.code ≠ byteArrayRead ix 0) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) ≠ .ok () t :=
  fun hRun => let ⟨o, hCode, _⟩ := routeOK hB hRun
    hBad o hCode.symm

/-- Whole-trace `w.Inv` preservation across `TxStep` traces of `Core.dispatch` via `OpContract.dispatch_inv`. -/
theorem core_txTrace_inv (w : TypedWorld) {c c' : Chain}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hInv : w.Inv c) : w.Inv c' :=
  OpContract.dispatch_inv (coreOpContract w) (fun _ _ hCom hI => by
    obtain ⟨_, _, _, _, _, ⟨hP, h22, hS, hSc, hL⟩, hSp, -⟩ := hCom
    obtain ⟨_, -, ⟨hI', -⟩, -⟩ := hSp hL hP h22 hS hSc hI
    exact hI') tr hInv

/-! ## 2. Relational abstraction and stuttering refinement -/

/-- Maps the eight compiled programs of `Promise6ProgRg` to the six slots of `PromiseCrossProgram6`. -/
def progIdx : Prog → Fin 6
  | .core => ⟨0, by decide⟩ | .vault => ⟨1, by decide⟩ | .insurance => ⟨2, by decide⟩
  | .reward => ⟨3, by decide⟩ | .governance => ⟨4, by decide⟩ | _ => ⟨5, by decide⟩

/-- Indexed compiled step relation matching `MultiCompiledStep` over `Fin 6`. -/
def compiledStepOf (w : TypedWorld) (i : Fin 6) (c c' : AccountDb) : Prop :=
  ∃ p : Prog, progIdx p = i ∧ CompiledPercolator6Step w p c c'

/-- Relational abstraction pinning `w.Inv c`, chain slot, all six committed Core DEX money fields read
    from `dexOf (c.acctOrEmpty w.dexKey)` to `Percolator6World`, and `s.iReserved = 0`. -/
structure Percolator6ChainRel (w : TypedWorld) (c : AccountDb) (s : W) : Prop where
  inv : w.Inv c
  slotEq : s.slot = c.slot.toNat
  coreVaultEq : s.coreVault = (dexOf (c.acctOrEmpty w.dexKey)).vaultBalance.toNat
  userCashEq : s.userCash = (dexOf (c.acctOrEmpty w.dexKey)).totalCapital.toNat
  insuranceEq : s.insurance = (dexOf (c.acctOrEmpty w.dexKey)).totalInsurance.toNat
  bufferEq : s.buffer = (dexOf (c.acctOrEmpty w.dexKey)).totalBuffer.toNat
  payoutEq : s.payout = (dexOf (c.acctOrEmpty w.dexKey)).totalResidual.toNat
  feeEq : s.fee = (dexOf (c.acctOrEmpty w.dexKey)).totalRewards.toNat
  reservedZero : s.iReserved = 0

/-- Under `Percolator6ChainRel`, `s.coreVault` is backed by the SPL vault token balance. -/
theorem Percolator6ChainRel.coreVault_le_splBal {w : TypedWorld} {c : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) : s.coreVault ≤ w.splBal c :=
  hR.coreVaultEq ▸ (TypedWorld.inv_ledger hR.inv).2

private theorem core_committed_sim (w : TypedWorld) (cap : Nat) (x y : Chain) (s : W)
    (hCom : Committed (coreOpContract w) (CoreAdm w) x y) (hR : Percolator6ChainRel w x s) :
    ∃ s', Percolator6ChainRel w y s' ∧ OpContractAuto.Stutter (stepOf cap ⟨0, by decide⟩) s s' := by
  obtain ⟨_, _, _, _, _, ⟨hPol, h22, hSig, hScope, hLnk⟩, hSpec, -⟩ := hCom
  obtain ⟨_, -, ⟨hInv', -⟩, hSlot', -⟩ := hSpec hLnk hPol h22 hSig hScope hR.inv
  let d' := dexOf (y.acctOrEmpty w.dexKey)
  have hSl : s.slot = y.slot.toNat := hR.slotEq.trans (congrArg UInt64.toNat hSlot'.symm)
  by_cases hSame : d'.vaultBalance.toNat = s.coreVault ∧ d'.totalCapital.toNat = s.userCash ∧
      d'.totalInsurance.toNat = s.insurance ∧ d'.totalBuffer.toNat = s.buffer ∧
      d'.totalResidual.toNat = s.payout ∧ d'.totalRewards.toNat = s.fee
  · exact ⟨s, ⟨hInv', hSl, hSame.1.symm, hSame.2.1.symm, hSame.2.2.1.symm,
      hSame.2.2.2.1.symm, hSame.2.2.2.2.1.symm, hSame.2.2.2.2.2.symm, hR.reservedZero⟩, Or.inl rfl⟩
  · have hL : d'.totalCapital.toNat + d'.totalInsurance.toNat + d'.totalResidual.toNat +
        d'.totalRewards.toNat + d'.totalBuffer.toNat = d'.vaultBalance.toNat := (TypedWorld.inv_ledger hInv').1
    let s' : W := { s with
      coreVault := d'.vaultBalance.toNat, userCash := d'.totalCapital.toNat,
      insurance := d'.totalInsurance.toNat, buffer := d'.totalBuffer.toNat,
      payout := d'.totalResidual.toNat, fee := d'.totalRewards.toNat, vNav := min s.vNav d'.totalCapital.toNat }
    exact ⟨s', ⟨hInv', hSl, rfl, rfl, rfl, rfl, rfl, rfl, hR.reservedZero⟩, Or.inr (CoreStep.coreRebalance _ _ _ _
      _ _ _ (by omega) (Nat.min_le_right _ _) (hR.reservedZero ▸ Nat.zero_le _) (by omega))⟩

/-- Multi-step Core `TxStep` traces refine `Stutter (stepOf cap 0)` via `OpContract.refines_stutter`. -/
theorem core_txTrace_refines_stutter (w : TypedWorld) (cap : Nat) {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hR : Percolator6ChainRel w c s) :
    ∃ s', Percolator6ChainRel w c' s' ∧
      LeanSVM.Verify.Star (OpContractAuto.Stutter (stepOf cap ⟨0, by decide⟩)) s s' :=
  OpContract.refines_stutter (coreOpContract w) (core_committed_sim w cap) tr hR

/-- **Core compiled stuttering refinement (21/21 opcodes + reverted txs, 0 `WaveHandlers` premise).** -/
theorem core_compiled_refines_stutter (w : TypedWorld) (cap : Nat) :
    RefinesStutterStep (Percolator6ChainRel w) (CompiledPercolator6Step w .core)
      (stepOf cap ⟨0, by decide⟩) := by
  intro c c' s hR hStep
  match hStep with
  | .core _ metas signers ix hCpi hB hPol h22 hSign hScope =>
    have hTx : TxStep w.progId Percolator.Core.dispatch (CoreAdm w) c
        (executeChainTxnWithCpi c w.progId Prog.core.dispatch metas signers ix hCpi) :=
      .tx c metas signers ix hCpi [] hB ⟨hPol, h22, hSign, hScope, rfl⟩
    rcases hTx.committed (coreOpContract w) with hEq | hCom
    · rw [hEq]
      exact ⟨s, hR, Or.inl rfl⟩
    · obtain ⟨s', hR', hMv⟩ := core_committed_sim w cap c _ s hCom hR
      exact ⟨s', hR', hMv.elim Or.inl Or.inr⟩

private theorem rely_preserves_rel {w : TypedWorld} {c c' : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) (hSlot : c'.slot = c.slot) (hRely : CoreRely w c c') :
    Percolator6ChainRel w c' s := by
  obtain ⟨hInv', -⟩ := stepFacts_of_rely hRely hR.inv
  obtain ⟨dA, -, hD, hDl, -⟩ := hR.inv
  obtain ⟨lam', hD'⟩ := hRely.1 w.dexKey dA hD hDl.1
  have hEq : dexOf (c.acctOrEmpty w.dexKey) = dexOf (c'.acctOrEmpty w.dexKey) := by
    rw [AgaveAuto.acctOrEmpty_eq_of_lookup hD, AgaveAuto.acctOrEmpty_eq_of_lookup hD']
    rfl
  exact ⟨hInv', hSlot ▸ hR.slotEq, hEq ▸ hR.coreVaultEq, hEq ▸ hR.userCashEq, hEq ▸ hR.insuranceEq,
    hEq ▸ hR.bufferEq, hEq ▸ hR.payoutEq, hEq ▸ hR.feeEq, hR.reservedZero⟩

/-- **Non-Core compiled stuttering refinement** (`LimitMatcher`/`OracleAmmMatcher` unconditional, five CPI
    companions under `Promise6ProgRg.CoreRely`). -/
theorem noncore_compiled_refines_stutter (w : TypedWorld) (cap : Nat) {p : Prog} (hp : p ≠ .core) :
    RefinesStutterStep (Percolator6ChainRel w) (CompiledPercolator6Step w p) (stepOf cap (progIdx p)) := by
  intro c c' s hR hStep
  cases hStep with
  | core => exact absurd rfl hp
  | limitMatcher _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact ⟨s, rely_preserves_rel hR (executeChainTxnWithCpi_slot ..)
      (coreRely_of_external hNe (limitMatcher_external hSys hSpl hB _ _ _)), Or.inl rfl⟩
  | oracleAmm _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact ⟨s, rely_preserves_rel hR (executeChainTxnWithCpi_slot ..)
      (coreRely_of_external hNe (oracleAmm_external hSys hSpl hB _ _ _)), Or.inl rfl⟩
  | companion _ _ _ _ _ _ _ _ rely =>
    exact ⟨s, rely_preserves_rel hR (executeChainTxnWithCpi_slot ..) rely, Or.inl rfl⟩

/-! ## 3. Global compiled trace safety via `percolator6_compiled_safety` -/

/-- **Compiled 6-program trace safety (0 `WaveHandlers` premise, 0 undischarged `RefinesStutterStep`).** -/
theorem percolator6_compiled_trace_safe {w : TypedWorld} {rules₀ auth₀ cap : Nat}
    {c₀ cₙ : AccountDb} {s₀ : W} (hR₀ : Percolator6ChainRel w c₀ s₀)
    (hSafe₀ : GlobalSafe rules₀ auth₀ cap s₀)
    (hTr : AbstractTrace (fun c c' => ∃ p, CompiledPercolator6Step w p c c') c₀ cₙ) :
    ∃ sₙ, Percolator6ChainRel w cₙ sₙ ∧ GlobalSafe rules₀ auth₀ cap sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault ≤ w.splBal cₙ := by
  have hRef : ∀ i, RefinesStutterStep (Percolator6ChainRel w) (compiledStepOf w i)
      (percolator6 rules₀ auth₀ cap i).step := by
    intro i c c' s hR ⟨p, hp, hStep⟩
    subst hp
    cases p
    case core => exact core_compiled_refines_stutter w cap c c' s hR hStep
    all_goals exact noncore_compiled_refines_stutter w cap (by decide) c c' s hR hStep
  have hMulti : AbstractTrace (AbstractRelyGuarantee.MultiCompiledStep (compiledStepOf w)) c₀ cₙ := by
    induction hTr with
    | refl => exact .refl _
    | step _ h ih =>
      obtain ⟨p, hp⟩ := h
      exact .step ih (.step (progIdx p) ⟨p, rfl, hp⟩)
  obtain ⟨sₙ, hRₙ, hSafeₙ⟩ := percolator6_compiled_safety hRef hR₀ hSafe₀ hMulti
  exact ⟨sₙ, hRₙ, hSafeₙ, hSafeₙ.bucketsConserved, hRₙ.coreVault_le_splBal⟩

/-! ## 4. Non-vacuity witness: real non-stutter Core step + LimitMatcher stutter step -/

private abbrev wDex : Pubkey := concreteTypedWorld.dexKey
private abbrev wVault : Pubkey := concreteTypedWorld.vaultKey
private def witMetas := withdrawMetas wDex ⟨9, 9, 9, 9⟩ ⟨7, 7, 7, 7⟩ ⟨8, 8, 8, 8⟩ ⟨6, 6, 6, 6⟩ wVault
private def witIx : ByteArray := ⟨#[7, 40, 0, 0, 0, 0, 0, 0, 0]⟩
private def witS₀ : W :=
  ⟨100, 100, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 1000, 500, 0, 10, 0, 1000⟩
private def witC₁ := executeChainTxnWithCpi wChain concreteTypedWorld.progId Prog.core.dispatch
  witMetas [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler
private def witC₂ :=
  executeChainTxnWithCpi witC₁ ⟨1, 0, 0, 0⟩ Prog.limitMatcher.dispatch [] [] ByteArray.empty defaultCpiHandler

private theorem witChain_inv : concreteTypedWorld.Inv wChain := by
  have hAccts : ∀ {k a}, wChain.accts k = some a →
      a.data.size ≠ Market.size.toNat ∧ (a.data.size = portfolioLayout.totalSize.toNat → PflMmExact a) := by
    intro k a h
    unfold wChain WitnessAuto.mkChain at h
    have hm := List.mem_of_find?_eq_some h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨by decide +kernel, fun hsz => absurd hsz (by decide +kernel)⟩
      | exact ⟨by decide +kernel, fun _ => (by decide +kernel : (pflOf _).totalLockedMm.toNat = legSum Leg.lockedMm _)⟩
  exact ⟨wChain.acctOrEmpty wDex, wChain.acctOrEmpty wVault, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, (by decide +kernel : (dexOf (wChain.acctOrEmpty wDex)).totalCapital.toNat +
      (dexOf (wChain.acctOrEmpty wDex)).totalInsurance.toNat + (dexOf (wChain.acctOrEmpty wDex)).totalResidual.toNat +
      (dexOf (wChain.acctOrEmpty wDex)).totalRewards.toNat + (dexOf (wChain.acctOrEmpty wDex)).totalBuffer.toNat =
      (dexOf (wChain.acctOrEmpty wDex)).vaultBalance.toNat), rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun _ _ h hm _ => absurd hm.2.1 (hAccts h).1, fun _ _ h hp _ => (hAccts h).2 hp.2.1⟩

/-- **Non-vacuity witness.** Real compiled `Core.dispatch` Op 7 (`WithdrawCollateral 40`) on `wChain`
    (`coreVault` and `userCash` drop `100 → 60`, strict non-stutter `CoreStep`) followed by a compiled
    `LimitMatcher.dispatch` stutter step, discharging `percolator6_compiled_trace_safe`. -/
theorem compiled_6prog_refinement_witness :
    ∃ s₁ sₙ : W, CoreStep witS₀ s₁ ∧ s₁ ≠ witS₀ ∧ s₁.coreVault = 60 ∧ s₁.userCash = 60 ∧
      Percolator6ChainRel concreteTypedWorld witC₂ sₙ ∧ GlobalSafe 7 9 2000 sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault = 60 ∧ sₙ.userCash = 60 ∧
      sₙ.coreVault ≤ concreteTypedWorld.splBal witC₂ := by
  let S : ConstructiveChainAuto.LocalTxSetup wChain witMetas [⟨7, 7, 7, 7⟩] witIx
      concreteTypedWorld.progId := ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hR₀ : Percolator6ChainRel concreteTypedWorld wChain witS₀ := ⟨witChain_inv, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩
  have hNe : (⟨7, 7, 7, 7⟩ : Pubkey) ≠ wVault := by decide
  have hStep₁ : CompiledPercolator6Step concreteTypedWorld .core wChain witC₁ :=
    .core wChain witMetas [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler S.bounds
      (defaultCpiHandler_satisfies_cpiPolicyAgave _) (defaultCpiHandler_token2022NoOwnerEscalation _)
      (fun k hk => (List.mem_singleton.mp hk) ▸ (Classical.em _).elim (fun hO => Or.inr ⟨hNe, hO⟩)
        (fun hO => Or.inl ⟨hNe, hO⟩)) (fun _ _ _ _ => concreteTypedWorld_vaultSeedScope rfl)
  have hStep₂ : CompiledPercolator6Step concreteTypedWorld .limitMatcher witC₁ witC₂ := .limitMatcher ⟨1, 0, 0, 0⟩
    witC₁ [] [] ByteArray.empty defaultCpiHandler (by decide) (by decide) (by decide) (nil_bounds witC₁)
  obtain ⟨t, p, -, tc, vb, -, -, -⟩ := op7_flat_withdraw_exists (P := PromiseCoreWindDownCranksFwd.witPolicy) S
    (fun _ _ => ⟨trivial, id⟩) wReady (by decide) (by decide) (by decide +kernel)
  have hRun : Core.dispatch ACC_MEM_LO
      (serializeTx wChain witMetas [⟨7, 7, 7, 7⟩] witIx concreteTypedWorld.progId) = .ok () t := p.run
  have hExec : witC₁ = commitTx wChain witMetas [⟨7, 7, 7, 7⟩] t := by
    unfold witC₁ executeChainTxnWithCpi
    dsimp only [Prog.dispatch]
    rw [serializeTxWithCpi_default, hRun]
  have hVb1 : (dexOf (witC₁.acctOrEmpty wDex)).vaultBalance.toNat = 60 :=
    hExec ▸ congrArg UInt64.toNat (vb.trans (show _ = (60 : UInt64) by decide +kernel))
  have hTc1 : (dexOf (witC₁.acctOrEmpty wDex)).totalCapital.toNat = 60 :=
    hExec ▸ congrArg UInt64.toNat (tc.trans (show _ = (60 : UInt64) by decide +kernel))
  obtain ⟨s₁, hR₁, hSt₁⟩ := core_compiled_refines_stutter concreteTypedWorld 2000 wChain witC₁ witS₀ hR₀ hStep₁
  have hCore₁ : CoreStep witS₀ s₁ :=
    hSt₁.elim (fun hEq => absurd ((hEq ▸ hR₁.coreVaultEq).trans hVb1) (by decide)) id
  obtain ⟨sₙ, hRₙ, hSafeₙ, hSumₙ, hSplₙ⟩ := percolator6_compiled_trace_safe hR₀
    (⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ : GlobalSafe 7 9 2000 witS₀)
    (.step (.step (.refl wChain) ⟨.core, hStep₁⟩) ⟨.limitMatcher, hStep₂⟩)
  have hR₂ : Percolator6ChainRel concreteTypedWorld witC₂ s₁ := rely_preserves_rel hR₁ (executeChainTxnWithCpi_slot ..)
    (coreRely_of_external (by decide) (limitMatcher_external (by decide) (by decide) (nil_bounds witC₁) _ _ _))
  exact ⟨s₁, sₙ, hCore₁, @percolator6_no_identity_step 2000 0 witS₀ s₁ hCore₁, hR₁.coreVaultEq.trans hVb1,
    hR₁.userCashEq.trans hTc1, hRₙ, hSafeₙ, hSumₙ,
    hRₙ.coreVaultEq.trans (hR₂.coreVaultEq.symm.trans (hR₁.coreVaultEq.trans hVb1)),
    hRₙ.userCashEq.trans (hR₂.userCashEq.symm.trans (hR₁.userCashEq.trans hTc1)), hSplₙ⟩

end Percolator.Verify.Promise6ProgCompiledRefinement
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompiledRefinement."
