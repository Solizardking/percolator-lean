import Percolator.Verify.TypedAuthenticInterleavedPoolHistory
import Percolator.Verify.TypedInsNoDilutionNonLiq

/-!
Full interleaved Agave/Core + ALL 6 compiled `InsuranceModule.dispatch` opcodes (Op 0 `InitPool`,
Op 1 `Deposit` for insurance/buffer, Op 2 `Withdraw` for insurance/buffer, Op 3 `CloseReceipt`,
Op 4 `RequestWithdraw`, Op 5 `CancelWithdraw`) executed in `.committed` CPI mode under
`AuthenticCpi`, plus single-step `LpHolding` receipt preservation and `PoolNavEdgeFacts` lifting.
-/
namespace Percolator.Verify.TypedInsNoDilutionStep

open LeanSVM LeanSVM.Verify LeanSVM.Input LeanSVM.Verify.AgaveAuto
open Percolator Percolator.Core Percolator.InsuranceModule
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedInsuranceSpecs
open Percolator.Verify.TypedCorePoolNavComplete Percolator.Verify.TypedCorePoolHistoryProjection
open Percolator.Verify.TypedCoreMatcherHelpers Percolator.Verify.TypedCoreForeignPoolFrame
open Percolator.Verify.TypedAgavePoolTrace Percolator.Verify.TypedAgavePoolHistoryProjection
open Percolator.Verify.TypedAuthenticCoreReplayPrims Percolator.Verify.TypedAuthenticModuleExec
open Percolator.Verify.TypedAuthenticInterleavedPoolHistory
open Percolator.Verify.TypedInsNoDilutionReplay Percolator.Verify.TypedInsNoDilutionInit
open Percolator.Verify.TypedInsNoDilutionNonLiq

/-- One concrete step in the full interleaved Agave/Core + ALL 6 `InsuranceModule.dispatch` ops. -/
inductive FullInterleavedPoolStep (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | agave {c1 c2 : AccountDb} (step : AgavePoolStep w t c1 c2) : FullInterleavedPoolStep w t c1 c2
  | insDeposit {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | bufDeposit {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 1)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool)
      (hSign : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | insWithdraw {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.insPool)
      (hRetain : ∀ p, c1.accts t.insPool = some p →
        (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | bufWithdraw {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 2)
      (hPool0 : metas.head?.map TxAccMeta.key = some t.bufPool)
      (hRetain : ∀ p, c1.accts t.bufPool = some p →
        (byteArrayReadU64 ix 1).toNat < (byteArrayReadU64 p.data InsPoolOff.totalShares.toNat).toNat)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | initPool {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 0)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | closeReceipt {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 3)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | requestWithdraw {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 4)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)
  | cancelWithdraw {c1 : AccountDb} (metas : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
      (hCpi : VerifyCpiHandler) (post : SvmState)
      (bounds : AgaveTxBounds c1 metas sg ix) (hAuth : AuthenticCpi w hCpi)
      (hLen : 1 ≤ ix.size) (hOp : byteArrayRead ix 0 = 5)
      (hDisp : InsuranceModule.dispatch ACC_MEM_LO
        (serializeLinkedCoreTx w.progId c1 metas sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 metas sg post)

/-- Explicit `Type`-valued full interleaved trace over Agave/Core + all 6 `InsuranceModule` ops. -/
inductive FullInterleavedPoolTrace (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : FullInterleavedPoolTrace w t c c
  | snoc {c0 c1 c2 : AccountDb}
      (pre : FullInterleavedPoolTrace w t c0 c1) (step : FullInterleavedPoolStep w t c1 c2) :
      FullInterleavedPoolTrace w t c0 c2

def FullInterleavedPoolTrace.length {w : TypedWorld} {t : Tracking w} {c0 cN : AccountDb} :
    FullInterleavedPoolTrace w t c0 cN → Nat
  | .refl _ => 0
  | .snoc pre _ => pre.length + 1

def FullInterleavedPoolTrace.chains {w : TypedWorld} {t : Tracking w} {c0 cN : AccountDb} :
    FullInterleavedPoolTrace w t c0 cN → List (AccountDb × AccountDb)
  | .refl _ => []
  | .snoc (c1 := c1) (c2 := c2) pre _ => pre.chains ++ [(c1, c2)]

/-- Embed any `#133` `InterleavedPoolStep` into `FullInterleavedPoolStep`. -/
def InterleavedPoolStep.toFull {w : TypedWorld} {t : Tracking w} {c1 c2 : AccountDb} :
    InterleavedPoolStep w t c1 c2 → FullInterleavedPoolStep w t c1 c2
  | .agave s => .agave s
  | .insDeposit m sg ix hC post b hA hL hO hP hS hD => .insDeposit m sg ix hC post b hA hL hO hP hS hD
  | .bufDeposit m sg ix hC post b hA hL hO hP hS hD => .bufDeposit m sg ix hC post b hA hL hO hP hS hD
  | .insWithdraw m sg ix hC post b hA hL hO hP hR hD => .insWithdraw m sg ix hC post b hA hL hO hP hR hD
  | .bufWithdraw m sg ix hC post b hA hL hO hP hR hD => .bufWithdraw m sg ix hC post b hA hL hO hP hR hD

/-- Embed any `#133` `InterleavedPoolTrace` into `FullInterleavedPoolTrace`. -/
def InterleavedPoolTrace.toFull {w : TypedWorld} {t : Tracking w} :
    {c0 cN : AccountDb} → InterleavedPoolTrace w t c0 cN → FullInterleavedPoolTrace w t c0 cN
  | _, _, .refl c => .refl c
  | _, _, .snoc pre s => .snoc (InterleavedPoolTrace.toFull pre) (InterleavedPoolStep.toFull s)

/-- On-chain LP A share receipt holding on `c : AccountDb`. -/
def LpHolding (c : AccountDb) (modId pool recKey owner : Pubkey) (shares : Nat) : Prop :=
  ∃ acct : ChainAcct,
    c.accts recKey = some acct ∧ acct.owner = modId ∧
    acct.data.size = InsRecOff.size.toNat ∧
    byteArrayReadU32 acct.data 0 = MAGIC_INS_RECPT ∧
    byteArrayReadPubkey acct.data InsRecOff.pool.toNat = pool ∧
    byteArrayReadPubkey acct.data InsRecOff.owner.toNat = owner ∧
    (byteArrayReadU64 acct.data InsRecOff.shares.toNat).toNat = shares

/-- Minimal step-level protection for LP A's receipt `recKey`:
    automatic (`True`) on Core ticks, Core `targetTx`/`inboundCpi`/`matcherTx`, AND Op 0 `initPool`,
    read-only meta (`metaIsWritable metas recKey = false`) on LP B's Ops 1/2/3/4/5,
    unchanged image on external non-Core txs. -/
def StepProtectsLpRec {w : TypedWorld} {t : Tracking w} (recKey : Pubkey) :
    {c1 c2 : AccountDb} → FullInterleavedPoolStep w t c1 c2 → Prop
  | c1, c2, .agave (.external _ _ _ _ _ _) => c2.accts recKey = c1.accts recKey
  | _, _, .agave (.tick _ _) => True
  | _, _, .agave (.targetTx _ _ _ _ _ _ _ _) => True
  | _, _, .agave (.inboundCpi _ _ _ _ _ _ _ _ _ _) => True
  | _, _, .agave (.matcherTx _ _ _ _ _ _ _ _ _ _ _ _ _ _) => True
  | _, _, .initPool _ _ _ _ _ _ _ _ _ _ => True
  | _, _, .insDeposit metas _ _ _ _ _ _ _ _ _ _ _ => metaIsWritable metas recKey = false
  | _, _, .bufDeposit metas _ _ _ _ _ _ _ _ _ _ _ => metaIsWritable metas recKey = false
  | _, _, .insWithdraw metas _ _ _ _ _ _ _ _ _ _ _ => metaIsWritable metas recKey = false
  | _, _, .bufWithdraw metas _ _ _ _ _ _ _ _ _ _ _ => metaIsWritable metas recKey = false
  | _, _, .closeReceipt metas _ _ _ _ _ _ _ _ _ => metaIsWritable metas recKey = false
  | _, _, .requestWithdraw metas _ _ _ _ _ _ _ _ _ => metaIsWritable metas recKey = false
  | _, _, .cancelWithdraw metas _ _ _ _ _ _ _ _ _ => metaIsWritable metas recKey = false

/-- Protection across an entire `FullInterleavedPoolTrace`. -/
def TraceProtectsLpRec {w : TypedWorld} {t : Tracking w} (recKey : Pubkey) :
    {c0 cN : AccountDb} → FullInterleavedPoolTrace w t c0 cN → Prop
  | _, _, .refl _ => True
  | _, _, .snoc pre s => TraceProtectsLpRec recKey pre ∧ StepProtectsLpRec recKey s

private theorem exec_core_preserves_lp {w : TypedWorld} {t : Tracking w} {c : AccountDb}
    {metas : List TxAccMeta} {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {pool recKey owner : Pubkey} {shares : Nat}
    (env : ModuleEnv w t) (hB : AgaveTxBounds c metas sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi)
    (hMatch : MatcherPreservesModule t.moduleId hCpi)
    (hLp : LpHolding c t.moduleId pool recKey owner shares) :
    LpHolding (executeChainTxnWithCpi c w.progId Core.dispatch metas sg ix hCpi)
      t.moduleId pool recKey owner shares := by
  cases hR : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c metas sg ix w.progId hCpi) with
  | err _ _ =>
    unfold executeChainTxnWithCpi
    simp only [hR]
    exact hLp
  | ok u post =>
    cases u
    have hEq : executeChainTxnWithCpi c w.progId Core.dispatch metas sg ix hCpi =
        commitTx c metas sg post := by
      unfold executeChainTxnWithCpi
      simp only [hR]
    rw [hEq]
    obtain ⟨op, _, _, _, _, _, _, _, _, hH⟩ := dispatch_ok_exists_op hR
    obtain ⟨a, ha, hO, hS, hM, hP, hOw, hSh⟩ := hLp
    have hPos : 0 < a.data.size := hS ▸ (by decide : 0 < InsRecOff.size.toNat)
    have hMagNz : byteArrayReadU32 a.data 0 ≠ 0 := hM ▸ (by decide : MAGIC_INS_RECPT ≠ 0)
    obtain ⟨a', ha', hO', hD'⟩ := core_liveOp_preserves_foreign_acct w op hB hPol h22 hH ha
      (hO ▸ env.modNeCore) (hO ▸ env.modNeSpl) (hO ▸ env.modNe22) hPos hMagNz
      (fun _ => Or.inl (hO ▸ hMatch))
    exact ⟨a', ha', hO'.trans hO, hD' ▸ hS, hD' ▸ hM, hD' ▸ hP, hD' ▸ hOw, hD' ▸ hSh⟩

/-- Every protected `FullInterleavedPoolStep` preserves LP A's on-chain receipt holding verbatim. -/
theorem full_step_preserves_lp_holding {w : TypedWorld} {t : Tracking w} {c1 c2 : AccountDb}
    {pool recKey owner : Pubkey} {shares : Nat}
    (step : FullInterleavedPoolStep w t c1 c2) (env : ModuleEnv w t)
    (hCoreNeSys : w.progId ≠ systemProgId) (hProt : StepProtectsLpRec recKey step)
    (hLp : LpHolding c1 t.moduleId pool recKey owner shares) :
    LpHolding c2 t.moduleId pool recKey owner shares := by
  cases step with
  | agave st =>
    cases st with
    | tick _ hAccts =>
      obtain ⟨a, ha, hRest⟩ := hLp
      exact ⟨a, (congrFun hAccts recKey).trans ha, hRest⟩
    | external _ _ _ _ _ _ =>
      obtain ⟨a, ha, hRest⟩ := hLp
      exact ⟨a, hProt.trans ha, hRest⟩
    | targetTx metas sg ix hB _ _ hExec _ =>
      rw [hExec]
      exact exec_core_preserves_lp env hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
        (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
        (matcherPreservesModule_default env.modNeSpl env.modNeSys) hLp
    | inboundCpi metas sg ix hB _ _ _ _ hExec _ =>
      rw [hExec]
      exact exec_core_preserves_lp env hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
        (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _)
        (matcherPreservesModule_default env.modNeSpl env.modNeSys) hLp
    | matcherTx metas sg ix hCpi hPol h22 hB _ _ _ _ hMatch hExec _ =>
      rw [hExec]
      exact exec_core_preserves_lp env hB hPol h22 hMatch hLp
  | initPool metas sg ix hCpi post bounds hAuth hLen hOp hDisp =>
    obtain ⟨fresh, hEmpty, -, frame⟩ :=
      ins_init_linked_commit_effect bounds hAuth hCoreNeSys
        ((dispatch_linked_nonliq_run bounds hLen hOp hDisp).1 rfl)
    obtain ⟨a, ha, hO, hS, hM, hP, hOw, hSh⟩ := hLp
    have hNe : recKey ≠ fresh := by
      intro hEq
      subst hEq
      have hOr : c1.acctOrEmpty recKey = a := by
        unfold Chain.acctOrEmpty
        rw [ha]
      rw [hOr, hS] at hEmpty
      exact absurd hEmpty (by decide)
    obtain ⟨a', ha', hO', hD', -⟩ := frame.present recKey a hNe ha
    exact ⟨a', ha', hO'.trans hO, hD' ▸ hS, hD' ▸ hM, hD' ▸ hP, hD' ▸ hOw, hD' ▸ hSh⟩
  | insDeposit metas sg _ _ post _ _ _ _ _ _ _
  | bufDeposit metas sg _ _ post _ _ _ _ _ _ _
  | insWithdraw metas sg _ _ post _ _ _ _ _ _ _
  | bufWithdraw metas sg _ _ post _ _ _ _ _ _ _
  | closeReceipt metas sg _ _ post _ _ _ _ _
  | requestWithdraw metas sg _ _ post _ _ _ _ _
  | cancelWithdraw metas sg _ _ post _ _ _ _ _ =>
    obtain ⟨a, ha, hRest⟩ := hLp
    exact ⟨a, (commitTx_readOnly_eq c1 metas sg post hProt).trans ha, hRest⟩

/-- Lift one concrete `FullInterleavedPoolStep` (Core/Agave OR any of the 6 `InsuranceModule` ops)
    to its post-snapshot, `w.Inv`, `Good`, and `PoolNavEdgeFacts`. -/
theorem full_interleaved_step_next {w : TypedWorld} {t : Tracking w} {s1 : Snapshot t} {c2 : AccountDb}
    (step : FullInterleavedPoolStep w t s1.chain c2) (env : ModuleEnv w t)
    (hCoreNeSys : w.progId ≠ systemProgId)
    (hInv : w.Inv s1.chain) (hDex : (mktOf s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) :
    ∃ s2 : Snapshot t, s2.chain = c2 ∧ w.Inv c2 ∧ (mktOf s2.nav.market).dex = w.dexKey ∧
      s2.nav.Good ∧ (PoolNavEdgeFacts t.cap s1.nav s2.nav ∨ s2.nav = s1.nav) := by
  cases step with
  | agave st =>
    obtain ⟨s2, hCh2, hInv2, hDex2, hCps⟩ := agave_step_exact_next st env hInv hDex
    rcases pool_projection_step_or_stutter hCps hGood with ⟨_, hGood2, hFacts⟩ | hEq
    · exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
    · exact ⟨s2, hCh2, hInv2, hDex2, hEq ▸ hGood, Or.inr hEq⟩
  | insDeposit _ _ _ _ _ hB hAuth hLen hOp hPool0 hSign hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_insDeposit_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hSign hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | bufDeposit _ _ _ _ _ hB hAuth hLen hOp hPool0 hSign hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_bufDeposit_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hSign hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | insWithdraw _ _ _ _ _ hB hAuth hLen hOp hPool0 hRet hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_insWithdraw_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hRet hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | bufWithdraw _ _ _ _ _ hB hAuth hLen hOp hPool0 hRet hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts⟩ :=
      authentic_linked_bufWithdraw_step s1 env hInv hDex hGood hB hAuth hLen hOp hPool0 hRet hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | initPool _ _ _ _ _ hB hAuth hLen hOp hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts, -, -, -⟩ :=
      authentic_linked_initPool_step s1 hInv hDex hGood hB hAuth hCoreNeSys hLen hOp hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | closeReceipt _ _ _ _ _ hB _ hLen hOp hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts, -, -, -⟩ :=
      authentic_linked_closeReceipt_step s1 env hInv hDex hGood hB hLen hOp hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | requestWithdraw _ _ _ _ _ hB _ hLen hOp hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts, -, -, -⟩ :=
      authentic_linked_requestWithdraw_step s1 env hInv hDex hGood hB hLen hOp hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩
  | cancelWithdraw _ _ _ _ _ hB _ hLen hOp hDisp =>
    obtain ⟨hInv2, -, s2, hCh2, hDex2, hGood2, hFacts, -, -, -⟩ :=
      authentic_linked_cancelWithdraw_step s1 env hInv hDex hGood hB hLen hOp hDisp
    exact ⟨s2, hCh2, hInv2, hDex2, hGood2, Or.inl hFacts⟩

#print axioms full_step_preserves_lp_holding
#print axioms full_interleaved_step_next
end Percolator.Verify.TypedInsNoDilutionStep
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsNoDilutionStep."
