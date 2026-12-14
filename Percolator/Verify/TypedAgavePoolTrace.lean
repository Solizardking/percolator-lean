import Percolator.Verify.TypedCoreForeignPoolFrame

/-!
Explicit `Type`-valued Agave pool step/trace types (`AgavePoolStep`, `AgavePoolTrace`,
`AgaveGeneralPoolStep`, `AgaveGeneralPoolTrace`) and `ModuleEnv` deployment separation
consistent with `concreteTypedWorld` (`insPool ≠ bufPool ≠ w.vaultKey`).
Because the traces live in `Type` rather than `Prop`, proof irrelevance cannot collapse
distinct traces with identical endpoints.
-/
namespace Percolator.Verify.TypedAgavePoolTrace
open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedCoreMatcherHelpers

/-- Static deployment separation for a tracked market and its distinct off-curve module PDAs.
Genuinely consistent with `concreteTypedWorld` (`insPool ≠ bufPool ≠ w.vaultKey`). -/
structure ModuleEnv (w : TypedWorld) (t : Tracking w) : Prop where
  modNeCore : t.moduleId ≠ w.progId
  modNeSpl : t.moduleId ≠ splTokenProgId
  modNe22 : t.moduleId ≠ splToken2022ProgId
  modNeSys : t.moduleId ≠ systemProgId
  insOffCurve : w.isOffCurve t.insPool
  insInbound : w.allowedInboundPdas t.insPool
  insNeVault : t.insPool ≠ w.vaultKey
  bufOffCurve : w.isOffCurve t.bufPool
  bufInbound : w.allowedInboundPdas t.bufPool
  bufNeVault : t.bufPool ≠ w.vaultKey
  dexSeedScope : ∀ bump : UInt8, w.vaultSeedDomain (pda3SeedsBytes TAG_DEX_VAULT w.dexKey bump)

theorem ModuleEnv.modSep {w : TypedWorld} {t : Tracking w} (env : ModuleEnv w t) :
    t.moduleId ≠ w.progId ∧ t.moduleId ≠ splTokenProgId ∧ t.moduleId ≠ splToken2022ProgId :=
  ⟨env.modNeCore, env.modNeSpl, env.modNe22⟩

theorem not_mem_directSigners {w : TypedWorld} {sg : List Pubkey}
    (hSig : ∀ k ∈ sg, w.allowedSigners k ∧ ¬ w.isOffCurve k)
    {k : Pubkey} (hOff : w.isOffCurve k) : k ∉ sg :=
  fun hMem => (hSig k hMem).2 hOff

theorem not_mem_extSigners {w : TypedWorld} {sg : List Pubkey}
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    {k : Pubkey} (hOff : w.isOffCurve k) (hNot : ¬ w.allowedInboundPdas k) : k ∉ sg :=
  fun hMem => (hSig k hMem).elim (fun h => h.2 hOff) (fun h => hNot h.1)

/-- Explicit `Type`-valued Agave step (exact-account external steps) carrying concrete tx data. -/
inductive AgavePoolStep (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | tick {c1 c2 : AccountDb} (hSlot : c1.slot.toNat ≤ c2.slot.toNat) (hAccts : c2.accts = c1.accts) :
      AgavePoolStep w t c1 c2
  | external {c1 c2 : AccountDb} (ext : Pubkey) (hNe : ext ≠ w.progId)
      (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c1 c2)
      (hMkt : c2.accts t.key = c1.accts t.key) (hIns : c2.accts t.insPool = c1.accts t.insPool)
      (hBuf : c2.accts t.bufPool = c1.accts t.bufPool) : AgavePoolStep w t c1 c2
  | targetTx {c1 c2 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c1 metas sg ix)
      (hSign : ∀ k ∈ sg, w.allowedSigners k ∧ ¬ w.isOffCurve k)
      (hScope : w.TxVaultScope c1 metas sg ix defaultCpiHandler)
      (hExec : c2 = executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix defaultCpiHandler)
      (hNotRet : ∀ a, c2.accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgavePoolStep w t c1 c2
  | inboundCpi {c1 c2 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hB : AgaveTxBounds c1 metas sg ix)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hInsU : t.insPool ∉ sg) (hBufU : t.bufPool ∉ sg)
      (hScope : w.TxVaultScope c1 metas sg ix defaultCpiHandler)
      (hExec : c2 = executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix defaultCpiHandler)
      (hNotRet : ∀ a, c2.accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgavePoolStep w t c1 c2
  | matcherTx {c1 c2 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (hPol : CpiPolicyAgave w.progId hCpi)
      (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
      (hB : AgaveTxBounds c1 metas sg ix)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hInsU : t.insPool ∉ sg) (hBufU : t.bufPool ∉ sg) (hScope : w.TxVaultScope c1 metas sg ix hCpi)
      (hMatcher : MatcherPreservesModule t.moduleId hCpi)
      (hExec : c2 = executeChainTxnWithCpi c1 w.progId Core.dispatch metas sg ix hCpi)
      (hNotRet : ∀ a, c2.accts t.key = some a → ¬ IsRetiredAcct w.progId a) :
      AgavePoolStep w t c1 c2

/-- Explicit `Type`-valued Agave step allowing lamport-increasing external txs (`ext ≠ t.moduleId`). -/
inductive AgaveGeneralPoolStep (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | exact {c1 c2 : AccountDb} (step : AgavePoolStep w t c1 c2) : AgaveGeneralPoolStep w t c1 c2
  | externalLam {c1 c2 : AccountDb} (ext : Pubkey) (hNe : ext ≠ w.progId)
      (hExt : AgaveExternalIxStep ext w.isOffCurve (fun k => k = w.vaultKey) w.allowedSigners c1 c2)
      (hExtNeMod : ext ≠ t.moduleId) : AgaveGeneralPoolStep w t c1 c2

/-- Explicit `Type`-valued Agave trace carrying every concrete step and intermediate `AccountDb`. -/
inductive AgavePoolTrace (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : AgavePoolTrace w t c c
  | snoc {c0 c1 c2 : AccountDb} (pre : AgavePoolTrace w t c0 c1) (step : AgavePoolStep w t c1 c2) :
      AgavePoolTrace w t c0 c2

/-- Explicit `Type`-valued general Agave trace allowing lamport-increasing external txs. -/
inductive AgaveGeneralPoolTrace (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : AgaveGeneralPoolTrace w t c c
  | snoc {c0 c1 c2 : AccountDb} (pre : AgaveGeneralPoolTrace w t c0 c1)
      (step : AgaveGeneralPoolStep w t c1 c2) : AgaveGeneralPoolTrace w t c0 c2

def AgavePoolTrace.length {w : TypedWorld} {t : Tracking w} :
    {c0 cN : AccountDb} → AgavePoolTrace w t c0 cN → Nat
  | _, _, .refl _ => 0
  | _, _, .snoc pre _ => pre.length + 1

def AgavePoolTrace.chains {w : TypedWorld} {t : Tracking w} :
    {c0 cN : AccountDb} → AgavePoolTrace w t c0 cN → List (AccountDb × AccountDb)
  | _, _, .refl _ => []
  | _, c2, .snoc (c1 := c1) pre _ => pre.chains ++ [(c1, c2)]

def AgaveGeneralPoolTrace.length {w : TypedWorld} {t : Tracking w} :
    {c0 cN : AccountDb} → AgaveGeneralPoolTrace w t c0 cN → Nat
  | _, _, .refl _ => 0
  | _, _, .snoc pre _ => pre.length + 1

def AgaveGeneralPoolTrace.chains {w : TypedWorld} {t : Tracking w} :
    {c0 cN : AccountDb} → AgaveGeneralPoolTrace w t c0 cN → List (AccountDb × AccountDb)
  | _, _, .refl _ => []
  | _, c2, .snoc (c1 := c1) pre _ => pre.chains ++ [(c1, c2)]

theorem AgavePoolStep.toVaultScoped {w : TypedWorld} {t : Tracking w} {c1 c2 : AccountDb}
    (step : AgavePoolStep w t c1 c2) : ∃ sg, ∃ h : w.Step c1 c2 sg, VaultScopedStep w h := by
  cases step with
  | tick hSlot hAccts => exact ⟨[], _, .tick hSlot hAccts⟩
  | external ext hNe hExt _ _ _ => exact ⟨[], _, .external ext hNe hExt⟩
  | targetTx metas sg ix hB hSign hScope hExec _ =>
    subst hExec
    exact ⟨sg, _, .targetTx hB hSign hScope⟩
  | inboundCpi metas sg ix hB hSign _ _ hScope hExec _ =>
    subst hExec
    exact ⟨sg, _, .inboundCpi hB hSign hScope⟩
  | matcherTx metas sg ix hCpi hPol h22 hB hSign _ _ hScope _ hExec _ =>
    subst hExec
    exact ⟨sg, _, .matcherTx hPol h22 trivial hB hSign hScope⟩

/-- Every explicit `AgavePoolTrace` forgets to a `VaultScopedTrace` over `w.AgaveTrace`. -/
theorem AgavePoolTrace.toAgaveTrace {w : TypedWorld} {t : Tracking w} {c0 cN : AccountDb}
    (tr : AgavePoolTrace w t c0 cN) : ∃ a : w.AgaveTrace c0 cN, VaultScopedTrace w a := by
  induction tr with
  | refl => exact ⟨.refl _, .refl _⟩
  | snoc _ step ih =>
    obtain ⟨a, sc⟩ := ih
    obtain ⟨_, h, sh⟩ := step.toVaultScoped
    exact ⟨.step a h, .step sc sh⟩

/-- Every explicit `AgaveGeneralPoolTrace` forgets to a `VaultScopedTrace` over `w.AgaveTrace`. -/
theorem AgaveGeneralPoolTrace.toAgaveTrace {w : TypedWorld} {t : Tracking w} {c0 cN : AccountDb}
    (tr : AgaveGeneralPoolTrace w t c0 cN) : ∃ a : w.AgaveTrace c0 cN, VaultScopedTrace w a := by
  induction tr with
  | refl => exact ⟨.refl _, .refl _⟩
  | snoc _ step ih =>
    obtain ⟨a, sc⟩ := ih
    cases step with
    | exact s =>
      obtain ⟨_, h, sh⟩ := s.toVaultScoped
      exact ⟨.step a h, .step sc sh⟩
    | externalLam ext hNe hExt _ =>
      exact ⟨.step a (.externalTx ext hNe hExt), .step sc (.external ext hNe hExt)⟩

#print axioms AgavePoolStep.toVaultScoped
#print axioms AgavePoolTrace.toAgaveTrace
#print axioms AgaveGeneralPoolTrace.toAgaveTrace
end Percolator.Verify.TypedAgavePoolTrace
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedAgavePoolTrace."
