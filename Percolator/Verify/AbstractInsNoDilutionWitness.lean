import Percolator.Verify.AbstractInsNoDilutionStep
import Percolator.Verify.TypedAuthenticInterleavedPoolHistory
import Percolator.Verify.TypedQueueNiMath
import Percolator.Verify.AbstractAuthenticPoolInv

/-! Full trace, LP preservation, `lp_no_dilution`, and witness steps 1–6. -/
namespace Percolator.Verify.AbstractInsNoDilutionWitness
open LeanSVM LeanSVM.Verify LeanSVM.Input AgaveAuto WitnessAuto Percolator Percolator.Core InsuranceModule
open TypedChainComposition TypedInsuranceSpecs TypedBufferNavAndBounty TypedBufferExitLiveness AbstractCoreLiveInsBuf
open AbstractCoreLiveClaim AbstractCoreLiveTradeCore TypedCorePoolNavComplete TypedCorePoolHistoryProjection
open TypedCoreMatcherHelpers TypedCoreForeignPoolFrame TypedAgavePoolTrace TypedAuthenticCoreReplayPrims
open TypedQueueNiMath TypedAuthenticInterleavedPoolHistory AbstractAuthenticPoolSetup AbstractAuthenticPoolInv
open AbstractInsNoDilutionSwap AbstractInsNoDilutionStep
deriving instance DecidableEq for ChainAcct
section
variable {w : TypedWorld} {t : Tracking w}
inductive FullInterleavedPoolStep (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | base {c1 c2} (step : InterleavedPoolStep w t c1 c2) : FullInterleavedPoolStep w t c1 c2
  | initPool {c1} (ms sg ix hCpi post) (b : AgaveTxBounds c1 ms sg ix) (hA : AuthenticCpi w hCpi) (hL : 1 ≤ ix.size)
      (hO : byteArrayRead ix 0 = 0) (hD : InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx w.progId c1 ms sg
        ix t.moduleId hCpi) = .ok () post) : FullInterleavedPoolStep w t c1 (commitTx c1 ms sg post)
  | queueOp {c1} (ms sg ix hCpi post) (op : UInt8) (b : AgaveTxBounds c1 ms sg ix) (hL : 1 ≤ ix.size) (hO :
      byteArrayRead ix 0 = op) (hOV : op = 3 ∨ op = 4 ∨ op = 5) (hD : InsuranceModule.dispatch ACC_MEM_LO
      (serializeLinkedCoreTx w.progId c1 ms sg ix t.moduleId hCpi) = .ok () post) :
      FullInterleavedPoolStep w t c1 (commitTx c1 ms sg post)
inductive FullInterleavedPoolTrace (w : TypedWorld) (t : Tracking w) : AccountDb → AccountDb → Type where
  | refl (c : AccountDb) : FullInterleavedPoolTrace w t c c
  | snoc {c0 c1 c2} (pre : FullInterleavedPoolTrace w t c0 c1) (step : FullInterleavedPoolStep w t c1 c2) :
      FullInterleavedPoolTrace w t c0 c2
def FullInterleavedPoolTrace.length {c0 cN : AccountDb} : FullInterleavedPoolTrace w t c0 cN → Nat
  | .refl _ => 0 | .snoc p _ => p.length + 1
def FullInterleavedPoolTrace.chains {c0 cN : AccountDb} : FullInterleavedPoolTrace w t c0 cN → List (AccountDb ×
    AccountDb) | .refl _ => [] | .snoc (c1 := c1) (c2 := c2) p _ => p.chains ++ [(c1, c2)]
def InterleavedPoolStep.toFull {c1 c2 : AccountDb} (st : InterleavedPoolStep w t c1 c2) : FullInterleavedPoolStep w t
    c1 c2 := .base st
def InterleavedPoolTrace.toFull : {c0 cN : AccountDb} → InterleavedPoolTrace w t c0 cN →
    FullInterleavedPoolTrace w t c0 cN
  | _, _, .refl c => .refl c | _, _, .snoc p st => .snoc (InterleavedPoolTrace.toFull p) (InterleavedPoolStep.toFull st)
theorem full_interleaved_step_next {s1 : Snapshot t} {c2 : AccountDb} (step : FullInterleavedPoolStep w t s1.chain c2)
    (env : ModuleEnv w t) (hCoreNeSys : w.progId ≠ systemProgId) (hInv : w.Inv s1.chain) (hDex : (mktOf
    s1.nav.market).dex = w.dexKey) (hGood : s1.nav.Good) : ∃ s2 : Snapshot t, s2.chain = c2 ∧ w.Inv c2 ∧ (mktOf
    s2.nav.market).dex = w.dexKey ∧ s2.nav.Good ∧ (PoolNavEdgeFacts t.cap s1.nav s2.nav ∨ s2.nav = s1.nav) :=
  match step with
  | .base st => interleaved_step_next st env hInv hDex hGood
  | .initPool _ _ _ _ _ hB hA hL hO hD =>
    let ⟨hI, _, s2, hC, hDx, hG, hF, _⟩ := authentic_linked_initPool_step s1 hInv hDex hGood hB hA hCoreNeSys hL hO hD
    ⟨s2, hC, hI, hDx, hG, Or.inl hF⟩
  | .queueOp _ _ _ _ _ _ hB hL hO hOV hD =>
    let ⟨hI, _, s2, hC, hDx, hG, hF, _⟩ := authentic_linked_queueOp_step s1 env hInv hDex hGood hB hL hO hOV hD
    ⟨s2, hC, hI, hDx, hG, Or.inl hF⟩
def LpHolding (c : AccountDb) (modId pool recKey owner : Pubkey) (shares : Nat) : Prop := ∃ a, c.accts recKey =
  some a ∧ a.owner = modId ∧ a.data.size = InsRecOff.size.toNat ∧ byteArrayReadU32 a.data 0 = MAGIC_INS_RECPT ∧
  byteArrayReadPubkey a.data InsRecOff.pool.toNat = pool ∧ byteArrayReadPubkey a.data InsRecOff.owner.toNat = owner ∧
  (byteArrayReadU64 a.data InsRecOff.shares.toNat).toNat = shares
def StepProtectsLpRec (recKey : Pubkey) : {c1 c2 : AccountDb} → FullInterleavedPoolStep w t c1 c2 → Prop
  | c1, c2, .base (.agave (.external ..)) => c2.accts recKey = c1.accts recKey
  | _, _, .base (.agave (.tick ..)) | _, _, .base (.agave (.targetTx ..)) | _, _, .base (.agave (.inboundCpi ..))
  | _, _, .base (.agave (.matcherTx ..)) | _, _, .initPool .. => True
  | _, _, .base (.insDeposit ms ..) | _, _, .base (.bufDeposit ms ..) | _, _, .base (.insWithdraw ms ..)
  | _, _, .base (.bufWithdraw ms ..) | _, _, .queueOp ms .. => metaIsWritable ms recKey = false
def TraceProtectsLpRec (recKey : Pubkey) : {c0 cN : AccountDb} → FullInterleavedPoolTrace w t c0 cN → Prop
  | _, _, .refl _ => True | _, _, .snoc p s => TraceProtectsLpRec recKey p ∧ StepProtectsLpRec recKey s
private theorem exec_core_lp {c ms sg ix hCpi pool recKey owner shares} (env : ModuleEnv w t)
    (hB : AgaveTxBounds c ms sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation w.progId hCpi) (hMatch : MatcherPreservesModule t.moduleId
      hCpi) (hLp : LpHolding c t.moduleId pool recKey owner shares) : LpHolding (executeChainTxnWithCpi c w.progId
    Core.dispatch ms sg ix hCpi) t.moduleId pool recKey owner shares := by
  dsimp only [executeChainTxnWithCpi]
  cases hR : Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) with
  | err _ _ => exact hLp
  | ok u post =>
    cases u
    let ⟨op, _, _, _, _, _, _, _, _, hH⟩ := dispatch_ok_exists_op hR
    let ⟨a, ha, hO, hS, hM, hP, hOw, hSh⟩ := hLp
    let ⟨a', ha', hO', hD'⟩ := core_liveOp_preserves_foreign_acct w op hB hPol h22 hH ha (hO ▸ env.modNeCore) (hO ▸
      env.modNeSpl) (hO ▸ env.modNe22) (hS ▸ (by decide : 0 < 136)) (hM ▸ (by decide : MAGIC_INS_RECPT ≠ 0)) (fun _ =>
      Or.inl (hO ▸ hMatch))
    exact ⟨a', ha', hO'.trans hO, hD' ▸ hS, hD' ▸ hM, hD' ▸ hP, hD' ▸ hOw, hD' ▸ hSh⟩
private theorem ro_lp {c ms sg post m p r o sh} (h : metaIsWritable ms r = false) (hLp : LpHolding c m p r o sh) :
    LpHolding (commitTx c ms sg post) m p r o sh :=
  hLp.elim fun a ⟨ha, hR⟩ => ⟨a, (commitTx_readOnly_eq c ms sg post h).trans ha, hR⟩
theorem full_step_preserves_lp_holding {c1 c2 : AccountDb} {pool recKey owner : Pubkey} {shares : Nat}
    (step : FullInterleavedPoolStep w t c1 c2) (env : ModuleEnv w t) (hCoreNeSys : w.progId ≠ systemProgId)
    (hProt : StepProtectsLpRec recKey step) (hLp : LpHolding c1 t.moduleId pool recKey owner shares) :
    LpHolding c2 t.moduleId pool recKey owner shares := match step with
  | .base (.agave (.tick _ hA)) => hLp.elim fun a ⟨ha, hR⟩ => ⟨a, (congrFun hA recKey).trans ha, hR⟩
  | .base (.agave (.external ..)) => hLp.elim fun a ⟨ha, hR⟩ => ⟨a, hProt.trans ha, hR⟩
  | .base (.agave (.targetTx _ _ _ hB _ _ hExec _)) | .base (.agave (.inboundCpi _ _ _ hB _ _ _ _ hExec _)) => hExec ▸
      exec_core_lp env hB (defaultCpiHandler_satisfies_cpiPolicyAgave _)
      (TypedToken2022Guard.defaultCpiHandler_token2022NoOwnerEscalation _) (matcherPreservesModule_default env.modNeSpl
      env.modNeSys) hLp
  | .base (.agave (.matcherTx _ _ _ hCpi hPol h22 hB _ _ _ _ hMatch hExec _)) =>
      hExec ▸ exec_core_lp env hB hPol h22 hMatch hLp
  | .base (.insDeposit ..) | .base (.bufDeposit ..) | .base (.insWithdraw ..) | .base (.bufWithdraw ..)
  | .queueOp .. => ro_lp hProt hLp
  | .initPool _ _ _ _ _ b hA hL hO hD =>
    let ⟨_, hEmpty, _, frame⟩ := ins_init_linked_commit_effect b hA hCoreNeSys
      ((dispatch_linked_nonliq_run b hL hO hD).1 rfl)
    let ⟨a, ha, hO, hS, hM, hP, hOw, hSh⟩ := hLp
    let ⟨a', ha', hO', hD', _⟩ := frame.present recKey a (fun hEq => absurd ((acctOrEmpty_eq_of_lookup (hEq ▸ ha) ▸
      hS).symm.trans hEmpty) (by decide)) ha
    ⟨a', ha', hO'.trans hO, hD' ▸ hS, hD' ▸ hM, hD' ▸ hP, hD' ▸ hOw, hD' ▸ hSh⟩
private theorem div_mono_of_ratio {shares a0 s0 a1 s1 : Nat} (hS0 : 0 < s0) (hS1 : 0 < s1) (hR : a0 * s1 ≤ a1 * s0) :
    shares * a0 / s0 ≤ shares * a1 / s1 := Nat.le_trans (Nat.le_of_eq (Nat.min_self _).symm)
  (Nat.le_trans (claimPayout_mono_of_ratio hS0 hS1 hR) (Nat.min_le_left _ _))
theorem full_interleaved_pool_projects_history {c0 cN : AccountDb} (tr : FullInterleavedPoolTrace w t c0 cN)
    (env : ModuleEnv w t) (hCoreNeSys : w.progId ≠ systemProgId) (hInv0 : w.Inv c0) (s0 : Snapshot t)
    (hCh0 : s0.chain = c0) (hDex0 : (mktOf s0.nav.market).dex = w.dexKey) (hGood0 : s0.nav.Good) :
    ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t), sN.chain = cN ∧ w.Inv cN ∧ (mktOf
      sN.nav.market).dex = w.dexKey ∧ log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧ BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧ (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨ edge.2.nav =
        edge.1.nav)) ∧ (sN.nav.buffer.cumCharged = s0.nav.buffer.cumCharged → s0.nav.buffer.cash *
        sN.nav.buffer.totalShares ≤ sN.nav.buffer.cash * s0.nav.buffer.totalShares) := by
  induction tr with
  | refl => exact ⟨[], s0, hCh0, hCh0 ▸ hInv0, hDex0, rfl, rfl, .refl _, .refl _, hGood0, fun _ h => False.elim
      (List.not_mem_nil h), fun _ => Nat.le_refl _⟩
  | @snoc c1 c2 pre step ih =>
    obtain ⟨log, s1, hCh1, hInv1, hDex1, hLen, hChs, hIns1, hBuf1, hGood1, hEdges1, hBufR1⟩ := ih
    cases hCh1
    obtain ⟨s2, hCh2, hInv2, hDex2, hGood2, hEdge⟩ := full_interleaved_step_next step env hCoreNeSys hInv1 hDex1 hGood1
    refine ⟨log ++ [(s1, s2)], s2, hCh2, hInv2, hDex2, by simp [FullInterleavedPoolTrace.length, hLen], by simp
      [FullInterleavedPoolTrace.chains, hChs, hCh2], hEdge.elim (fun hF => hIns1.trans hF.1) (· ▸ hIns1), hEdge.elim
      (fun hF => bufferTrace_trans hBuf1 hF.2.1) (· ▸ hBuf1), hGood2, fun e hm => (List.mem_append.mp hm).elim
      (hEdges1 e) (fun hn => (List.mem_singleton.mp hn) ▸ ⟨hGood1, hGood2, hEdge⟩), fun hChg => hEdge.elim (fun hF =>
      ratio_trans hGood1.2.2.2 (hBufR1 (Nat.le_antisymm (Nat.le_trans (bufferTrace_cum_mono hF.2.1).2.2 (hChg ▸
      Nat.le_refl _)) (bufferTrace_cum_mono hBuf1).2.2)) (hF.2.2.1 (Nat.le_antisymm (hChg ▸ (bufferTrace_cum_mono
      hBuf1).2.2) (bufferTrace_cum_mono hF.2.1).2.2))) (fun hE => hE ▸ hBufR1 (hE ▸ hChg))⟩
theorem lp_no_dilution_over_full_interleaved_trace {c0 cN : AccountDb} {pool recKey owner : Pubkey} {sharesA : Nat}
    (tr : FullInterleavedPoolTrace w t c0 cN) (env : ModuleEnv w t) (hCoreNeSys : w.progId ≠ systemProgId)
    (hProt : TraceProtectsLpRec recKey tr) (hLp0 : LpHolding c0 t.moduleId pool recKey owner sharesA)
    (hInv0 : w.Inv c0) (s0 : Snapshot t) (hCh0 : s0.chain = c0) (hDex0 : (mktOf s0.nav.market).dex = w.dexKey)
    (zero : ResolvedFrontedZero s0.nav.market) (positive : 0 < s0.nav.insuranceShares)
    (bufPositive : 0 < s0.nav.buffer.totalShares) :
    LpHolding cN t.moduleId pool recKey owner sharesA ∧ ∃ (log : List (Snapshot t × Snapshot t)) (sN : Snapshot t),
      sN.chain = cN ∧ w.Inv cN ∧ log.length = tr.length ∧ log.map (fun e => (e.1.chain, e.2.chain)) = tr.chains ∧
      InsPoolTrace t.cap s0.nav.insurance sN.nav.insurance ∧ BufferTrace s0.nav.buffer sN.nav.buffer ∧ sN.nav.Good ∧
      (∀ edge ∈ log, edge.1.nav.Good ∧ edge.2.nav.Good ∧ (PoolNavEdgeFacts t.cap edge.1.nav edge.2.nav ∨
        edge.2.nav = edge.1.nav)) ∧ (acctMktStatus s0.nav.market ≠ STATUS_RESOLVED → acctMktStatus sN.nav.market ≠
        STATUS_RESOLVED → let I0 := (acctMktInsurance s0.nav.market).toNat
        let F0 := (acctMktInsFronted s0.nav.market).toNat
        let IN := (acctMktInsurance sN.nav.market).toNat
        let FN := (acctMktInsFronted sN.nav.market).toNat
        (I0 + F0) * sN.nav.insuranceShares ≤ (IN + FN) * s0.nav.insuranceShares ∧ sharesA * (I0 + F0) /
          s0.nav.insuranceShares ≤ sharesA * (IN + FN) / sN.nav.insuranceShares ∧ (FN = 0 → I0 *
          sN.nav.insuranceShares ≤ IN * s0.nav.insuranceShares ∧ sharesA * I0 / s0.nav.insuranceShares ≤ sharesA * IN /
          sN.nav.insuranceShares) ∧ (t.cap ≤ 10000 → FN * 10000 ≤ (IN + FN) * t.cap → sharesA * ((10000 - t.cap) * (I0 +
          F0)) / (10000 * s0.nav.insuranceShares) ≤ sharesA * IN / sN.nav.insuranceShares)) ∧ (sN.nav.buffer.cumCharged
        = s0.nav.buffer.cumCharged → s0.nav.buffer.cash * sN.nav.buffer.totalShares ≤ sN.nav.buffer.cash *
        s0.nav.buffer.totalShares ∧ sharesA * s0.nav.buffer.cash / s0.nav.buffer.totalShares ≤ sharesA *
        sN.nav.buffer.cash / sN.nav.buffer.totalShares) ∧ s0.nav.buffer.cash + (sN.nav.buffer.cumIn -
        s0.nav.buffer.cumIn) = sN.nav.buffer.cash + (sN.nav.buffer.cumOut - s0.nav.buffer.cumOut) +
        (sN.nav.buffer.cumCharged - s0.nav.buffer.cumCharged) := by
  have hLpN : LpHolding cN t.moduleId pool recKey owner sharesA := by
    revert hProt
    induction tr with
    | refl => exact fun _ => hLp0
    | snoc _ st ih =>
      intro hP
      simp only [TraceProtectsLpRec] at hP
      exact full_step_preserves_lp_holding st env hCoreNeSys hP.2 (ih hP.1)
  obtain ⟨log, sN, hChN, hInvN, -, hLen, hChs, hIns, hBuf, hGoodN, hEdges, hBufR⟩ :=
    full_interleaved_pool_projects_history tr env hCoreNeSys hInv0 s0 hCh0 hDex0 ⟨zero, s0.bound.cash, positive,
      bufPositive⟩
  refine ⟨hLpN, log, sN, hChN, hInvN, hLen, hChs, hIns, hBuf, hGoodN, hEdges, fun hNe0 hNeN => ?_, fun hC => ⟨hBufR hC,
    div_mono_of_ratio bufPositive hGoodN.2.2.2 (hBufR hC)⟩, bufferTrace_cash_conservation hBuf⟩
  have hIns' : InsPoolTrace t.cap ((acctMktInsurance s0.nav.market).toNat, (acctMktInsFronted s0.nav.market).toNat,
      s0.nav.insuranceShares, false) ((acctMktInsurance sN.nav.market).toNat, (acctMktInsFronted sN.nav.market).toNat,
      sN.nav.insuranceShares, false) := by
    simpa only [PoolNavState.insurance, decide_eq_false hNe0, decide_eq_false hNeN] using hIns
  have hComb := (insPoolTrace_nav_nondecreasing positive hIns').2 rfl
  have hZero : (acctMktInsFronted sN.nav.market).toNat = 0 → (acctMktInsurance s0.nav.market).toNat *
      sN.nav.insuranceShares ≤ (acctMktInsurance sN.nav.market).toNat * s0.nav.insuranceShares := fun hFN0 =>
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (by rwa [hFN0, Nat.add_zero] at hComb)
  exact ⟨hComb, div_mono_of_ratio positive hGoodN.2.2.1 hComb, fun hFN0 => ⟨hZero hFN0, div_mono_of_ratio positive
    hGoodN.2.2.1 (hZero hFN0)⟩, fun hCap hFC => Nat.le_trans (Nat.le_of_eq (Nat.min_self _).symm) (Nat.le_trans
    (insPoolTrace_fronting_floor_payout positive hCap hFC hIns') (Nat.min_le_left _ _))⟩
end
def ndOwnerA : Pubkey := ⟨0xB001, 0, 0, 0⟩
def ndInsRecA : Pubkey := ⟨0xB002, 0, 0, 0⟩
def ndBufRecA : Pubkey := ⟨0xB003, 0, 0, 0⟩
def ndBufRecB : Pubkey := ⟨0xB004, 0, 0, 0⟩
def ndOwnerC : Pubkey := ⟨0xB005, 0, 0, 0⟩
def ndRecC : Pubkey := ⟨0xB006, 0, 0, 0⟩
private def ndBPData (tot : UInt64) : ByteArray := wU32 MAGIC_INS_POOL ++ ByteArray.mk #[255, 1] ++ wZeros 10 ++
  wWord tot ++ wPub concreteTypedWorld.progId ++ wPub concreteTypedWorld.dexKey ++ wPub witMktKey ++ wPub witMintKey ++
  wWord 10 ++ wWord 1
private def ndRcData (pool owner : Pubkey) (sh pend unlk : UInt64) : ByteArray := wU32 MAGIC_INS_RECPT ++ wZeros 4 ++
  wWord sh ++ wPub pool ++ wPub owner ++ wZeros 8 ++ wWord pend ++ wWord unlk ++ wZeros 32
private def ndAcct (k o : Pubkey) (d : ByteArray) : ChainAcct := ⟨k, o, 1000, d, false⟩
def ndBufPoolAcct0 : ChainAcct := ndAcct witBufPool witModId (ndBPData 1000)
def ndBufPoolAcct1 : ChainAcct := ndAcct witBufPool witModId (ndBPData 999)
def ndInsRecAAcct : ChainAcct := ndAcct ndInsRecA witModId (ndRcData witInsPool ndOwnerA 200 0 0)
def ndBufRecAAcct : ChainAcct := ndAcct ndBufRecA witModId (ndRcData witBufPool ndOwnerA 200 0 0)
def ndBufRecBAcct0 : ChainAcct := ndAcct ndBufRecB witModId (ndRcData witBufPool witUserKey 50 0 0)
def ndBufRecBAcctQ : ChainAcct := ndAcct ndBufRecB witModId (ndRcData witBufPool witUserKey 50 1 10)
private def ndRecCAcctClosed : ChainAcct := ⟨ndRecC, witModId, 0, wU32 MAGIC_CLOSED ++ wZeros 132, false⟩
private def chainUpd (c : AccountDb) (slot : UInt64) (upds : List ChainAcct) : AccountDb :=
  { c with accts := fun k => (upds.find? (·.key == k)).or (c.accts k), slot := slot, keysConsistent := fun k a h =>
    match hF : upds.find? (·.key == k) with
    | none => c.keysConsistent k a (by simpa only [hF, Option.none_or] using h) | some v => (Option.some.inj
      (by simpa only [hF, Option.some_or] using h)) ▸ beq_iff_eq.mp (List.find?_some (a := v) hF) }
private def ndUpds0 : List ChainAcct := [ndBufPoolAcct0, ndInsRecAAcct, ndBufRecAAcct, ndBufRecBAcct0,
  ndAcct ndOwnerC systemProgId .empty, ndAcct ndRecC witModId (ndRcData witInsPool ndOwnerC 0 0 0)]
def ndChain0 : AccountDb := chainUpd witChain0 0 ndUpds0
def ndChain1 : AccountDb := chainUpd ndChain0 0 [ndBufRecBAcctQ]
def ndChain2 : AccountDb := chainUpd ndChain1 0 [ndBufRecBAcct0]
def ndChain3 : AccountDb := chainUpd ndChain2 0 [ndBufRecBAcctQ]
def ndChain4 : AccountDb := { ndChain3 with slot := 10 }
def ndChain5 : AccountDb := chainUpd ndChain4 10 [ndBufPoolAcct1, ndAcct ndBufRecB witModId (ndRcData witBufPool
  witUserKey 49 0 0)]
def ndChain6 : AccountDb := chainUpd ndChain5 10 [ndRecCAcctClosed, ⟨ndOwnerC, systemProgId, 2000, .empty, false⟩]
private theorem ndAccts0_eq_wit {k : Pubkey} (h : ndUpds0.find? (·.key == k) = none) :
    ndChain0.accts k = witChain0.accts k := by simp only [ndChain0, chainUpd, h, Option.none_or]
theorem ndChain0_inv : concreteTypedWorld.Inv ndChain0 := by
  have hA := List.all_eq_true.mp (by decide : ndUpds0.all (·.owner != concreteTypedWorld.progId) = true)
  have hC k a (ha : ndChain0.accts k = some a) (hO : a.owner = concreteTypedWorld.progId) : witChain0.accts k =
      some a := match hF : ndUpds0.find? (·.key == k) with
    | none => by simpa only [ndChain0, chainUpd, hF, Option.none_or] using ha
    | some x => absurd hO (bne_iff_ne.mp (Eq.subst (motive := fun z : ChainAcct => (z.owner !=
        concreteTypedWorld.progId) = true) (Option.some.inj (by simpa only [ndChain0, chainUpd, hF, Option.some_or]
        using ha)) (hA x (List.mem_of_find?_eq_some hF))))
  obtain ⟨dex, vlt, hD, hDL, hDV, hDB, hV, hVL, hVM, hVO, hVDel, hSol, hMkt, hPort⟩ := witChain0_inv
  exact ⟨dex, vlt, (ndAccts0_eq_wit (by decide)).trans hD, hDL, hDV, hDB, (ndAccts0_eq_wit (by decide)).trans hV, hVL,
    hVM, hVO, hVDel, hSol, fun k a ha hM hNR => hMkt k a (hC k a ha hM.1) hM hNR, fun k a ha hP hNR => hPort k a (hC k a
    ha hP.1) hP hNR⟩
def ndSnap0 : Snapshot witTracking := ⟨ndChain0, ⟨witMktAcct, 500, ⟨500, 1000, 0, 0, 0⟩⟩, ⟨rfl, witSnap0.bound.live,
  witSnap0.bound.marketId, witSnap0.bound.insuranceAuthority, witSnap0.bound.bufferAuthority, witSnap0.bound.cap, let
  ⟨p, hp, hR⟩ := witSnap0.bound.insurancePool
  ⟨p, (ndAccts0_eq_wit (by decide)).trans hp, hR⟩, ⟨ndBufPoolAcct0, rfl, rfl, by decide +kernel, by decide +kernel, by
  decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, witSnap0.bound.cash⟩⟩
theorem ndLpIns0 : LpHolding ndChain0 witTracking.moduleId witInsPool ndInsRecA ndOwnerA 200 := ⟨ndInsRecAAcct,
  rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem ndLpBuf0 : LpHolding ndChain0 witTracking.moduleId witBufPool ndBufRecA ndOwnerA 200 := ⟨ndBufRecAAcct,
  rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
def ndMetasReq : List TxAccMeta := [⟨witBufPool, false⟩, ⟨ndBufRecB, true⟩, ⟨witUserKey, false⟩, ⟨witMktKey, false⟩]
def ndIxReq : ByteArray := ByteArray.mk #[4, 1, 0, 0, 0, 0, 0, 0, 0]
def ndMetasCan : List TxAccMeta := [⟨ndBufRecB, true⟩, ⟨witUserKey, false⟩]
def ndIxCan : ByteArray := ByteArray.mk #[5]
def ndMetasBufWd : List TxAccMeta := [⟨witBufPool, true⟩, ⟨ndBufRecB, true⟩, ⟨witUserKey, false⟩,
  ⟨concreteTypedWorld.dexKey, false⟩, ⟨witMktKey, false⟩, ⟨witUserTokKey, false⟩, ⟨witMintKey, false⟩,
  ⟨concreteTypedWorld.vaultKey, false⟩, ⟨splTokenProgId, false⟩, ⟨concreteTypedWorld.progId, false⟩]
def ndIxBufWd : ByteArray := ByteArray.mk #[2, 1, 0, 0, 0, 0, 0, 0, 0]
def ndMetasClose : List TxAccMeta := [⟨ndRecC, true⟩, ⟨ndOwnerC, true⟩]
def ndIxClose : ByteArray := ByteArray.mk #[3]
private def checkNdStep (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray)
    (exps : List ChainAcct) : Bool := decide (ms.length ≤ 255) && ms.all (fun m => decide ((c.acctOrEmpty
  m.key).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64)) && decide (ACC_MEM_LO.toNat + 8 + totalAccsBytes
  (txAccSpecs c ms sg) + 8 + ix.size + 32 < 2 ^ 64) && ms.all (fun m => !m.isWritable || exps.any (·.key == m.key)) &&
  match InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx concreteTypedWorld.progId c ms sg ix witModId
  witCpi) with | .ok () post => exps.all fun a => decide ((commitTx c ms sg post).accts a.key = some a) | _ => false
abbrev NdStepStmt (c c' : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) : Prop := ∃ post,
  InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx concreteTypedWorld.progId c ms sg ix witModId witCpi) =
  .ok () post ∧ AgaveTxBounds c ms sg ix ∧ commitTx c ms sg post = c'
private theorem ndStep_ok {c ms sg ix exps} (hChk : checkNdStep c ms sg ix exps = true) : NdStepStmt c (chainUpd c
    c.slot exps) ms sg ix := by
  obtain ⟨⟨⟨⟨hL, hM⟩, hTot⟩, hWr⟩, hRest⟩ := by
    simpa only [checkNdStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] using hChk
  cases hD : InsuranceModule.dispatch ACC_MEM_LO (serializeLinkedCoreTx concreteTypedWorld.progId c ms sg ix witModId
      witCpi) with
  | err _ _ => simp only [hD, Bool.false_eq_true] at hRest
  | ok u post =>
    cases u
    simp only [hD, List.all_eq_true, decide_eq_true_eq] at hRest
    refine ⟨post, hD, ⟨hL, hM, hTot⟩, ?_⟩
    dsimp only [commitTx, chainUpd]
    congr 1
    funext k
    change (commitTx c ms sg post).accts k = (exps.find? (·.key == k)).or (c.accts k)
    cases hF : exps.find? (·.key == k) with
    | some a => simpa only [Option.some_or, beq_iff_eq.mp (List.find?_some (p := fun x : ChainAcct => x.key == k)
        (a := a) hF)] using hRest a (List.mem_of_find?_eq_some hF)
    | none => exact commitTx_readOnly_eq c ms sg post (Bool.eq_false_iff.mpr fun hA =>
        let ⟨m, hm, hmk⟩ := List.any_eq_true.mp hA
        let ⟨hK, hW⟩ := Bool.and_eq_true _ _ |>.mp hmk
        let ⟨a, ha, hak⟩ := List.any_eq_true.mp ((Bool.or_eq_true _ _ |>.mp (hWr m hm)).resolve_left (by simp [hW]))
        absurd (beq_iff_eq.mpr ((beq_iff_eq.mp hak).trans (beq_iff_eq.mp hK))) (List.find?_eq_none.mp hF a ha))
theorem ndStep1_ok : NdStepStmt ndChain0 ndChain1 ndMetasReq [witUserKey] ndIxReq := ndStep_ok (by decide +kernel)
theorem ndStep2_ok : NdStepStmt ndChain1 ndChain2 ndMetasCan [witUserKey] ndIxCan := ndStep_ok (by decide +kernel)
theorem ndStep3_ok : NdStepStmt ndChain2 ndChain3 ndMetasReq [witUserKey] ndIxReq := ndStep_ok (by decide +kernel)
theorem ndStep5_ok : NdStepStmt ndChain4 ndChain5 ndMetasBufWd [witUserKey] ndIxBufWd := ndStep_ok (by decide +kernel)
theorem ndStep6_ok : NdStepStmt ndChain5 ndChain6 ndMetasClose [ndOwnerC] ndIxClose := ndStep_ok (by decide +kernel)
theorem ndChain6_accts_witMetas (m : TxAccMeta) (hm : m ∈ witMetas) : ndChain6.accts m.key = witChain0.accts m.key := by
  simp only [witMetas, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl
theorem ndChain6_recC_closed : ∃ a, ndChain6.accts ndRecC = some a ∧ byteArrayReadU32 a.data 0 = MAGIC_CLOSED :=
  ⟨ndRecCAcctClosed, rfl, by decide +kernel⟩
theorem nd_core_ne_sys : concreteTypedWorld.progId ≠ systemProgId := by decide
end Percolator.Verify.AbstractInsNoDilutionWitness
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractInsNoDilutionWitness."