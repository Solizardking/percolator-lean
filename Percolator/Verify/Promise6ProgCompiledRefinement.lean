/-
  Percolator.Verify.Promise6ProgCompiledRefinement — 6-program compiled refinement via `OpContractAuto`
  (#176 / #206 G2 / #220 Stage 1). Proves (`[propext, Classical.choice, Quot.sound]`, 0 `WaveHandlers`, ZERO
  `coreRebalance`, ZERO `lowerVNav`): `CoreOpSpec`, `coreOpContract` (21/21 opcodes), `CoreOpStep`,
  `core_committed_opStep`, `core_compiled_refines_opStep`, `core_txTrace_refines_star`, `core_compiled_refines_star`,
  `percolator6_compiled_trace_safe`, `percolator6_multiProg_*`, and `compiled_6prog_refinement_witness`.
  Boundary (`#220` Stage 2): CPI companions assume `CoreRely`, `s.vNav = 0`, `s.iReserved = 0`.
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
open LeanSVM.Verify.OpContractAuto (OpContract TxPred TxStep MultiProgTxStep)
open Percolator.Core.Kernels.Specs (DexOp DexStep DexBucketsEq DexBucketsRel DexTrace)
open Percolator.Verify.AbstractWorld (AbstractTrace RefinesStep)
open Percolator.Verify PromiseCoreWaveHandlers PromiseCoreWaveHandlersSimple PromiseCoreWaveHandlersVault
open Percolator.Verify PromiseCoreWaveHandlersTrade PromiseCoreWaveHandlersTradeCore
open Percolator.Verify PromiseCoreWaveHandlersTradeMatcher PromiseCoreWaveHandlersLiq
open Percolator.Verify PromiseCrossProgram6 Promise6ProgRg PromiseCoreMktInsLaw
open Percolator.Verify.PromiseCoreFlatWithdrawFwd (wChain withdrawMetas wReady op7_flat_withdraw_exists)

/-! ## 1. Per-opcode `OpContract` across all 21 Core opcodes (no catch-all) -/
/-- Admissibility for `OpContractAuto.TxStep` on `Core.dispatch` (top-level txs, `linked = []`). -/
def CoreAdm (w : TypedWorld) : TxPred := fun c ms sg ix hCpi linked =>
  CpiPolicyAgave w.progId hCpi ∧ Token2022NoOwnerEscalation w.progId hCpi ∧
  ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg ∧
  w.TxVaultScope c ms sg ix hCpi ∧ linked = []
private abbrev mktKeyAuth (w : TypedWorld) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (f : Market → Pubkey) :=
  ∃ m, c.accts (slotKey ms 1) = some m ∧ IsMktAcct w.progId m ∧ f (mktOf m) ≠ Pubkey.zero ∧
    f (mktOf m) = slotKey ms 2 ∧ slotKey ms 2 ∈ sg
/-- Explicit per-opcode authorization across all 21 live Core opcodes (zero catch-all). -/
def opAuth (w : TypedWorld) (o : LiveOp) (c : AccountDb) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) : Prop :=
  let amt := byteArrayReadU64 ix 1
  match o with
  | .initDex | .createMarket | .updateOracle | .initPortfolio | .startWindDown | .resolveMarket
  | .closeAccount | .setPortfolioMatcher => SimpleAuth w o c ms sg
  | .depositCollateral | .depositInsurance | .depositBuffer => slotKey ms 2 ∈ sg ∧ 0 < amt.toNat
  | .withdrawCollateral => (∃ p, c.accts (slotKey ms 1) = some p ∧ IsPflAcct w.progId p ∧
        (pflOf p).owner = slotKey ms 2 ∧ slotKey ms 2 ∈ sg) ∧ 0 < amt.toNat
  | .withdrawInsurance => mktKeyAuth w c ms sg Market.insuranceAuth ∧ 0 < amt.toNat
  | .withdrawBuffer => mktKeyAuth w c ms sg Market.bufferAuth ∧ 0 < amt.toNat
  | .claimReward => ∃ ca : UInt64, 0 < ca.toNat ∧ ∃ m, c.accts (slotKey ms 1) = some m ∧
      IsMktAcct w.progId m ∧ (mktOf m).rewardRecipient ≠ Pubkey.zero ∧
      (mktOf m).rewardRecipient = slotKey ms 2 ∧ slotKey ms 2 ∈ sg ∧
      ca = if amt == 0 then (mktOf m).rewardAccrued else amt
  | .trade => TradeAuth w c ms sg
  | .tradeWithMatcher => MatcherAuth w.progId c ms sg
  | .liquidate => DmpAuth w c ms (· ≠ STATUS_RESOLVED) ∧ (byteArrayRead ix 1 = 1 → LiqMode1Auth w c ms sg)
  | .refreshLeg | .clearDeadLeg => DmpAuth w c ms (· ≠ STATUS_RESOLVED)
  | .claimResolved => DmpAuth w c ms (· = STATUS_RESOLVED)
/-- Exact per-opcode DEX bucket relation and authorizing signer across all 21 live Core opcodes. -/
def CoreBodySpec (w : TypedWorld) (o : LiveOp) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (c' : Chain) : Prop :=
  if o.code ∈ tokenOpCodes then VaultOpSpec w o c ms sg ix c'
  else opAuth w o c ms sg ix ∧
    DexsRel (if isSimpleOp o then DexBucketsEq else if o = .claimResolved then ClaimResolvedDexRel
      else DexBucketsRel (opDexOk ix o)) w.progId w.dexKey c c'
/-- Per-opcode post-state spec of committed `Core.dispatch` runs. -/
def CoreOpSpec (w : TypedWorld) (op : UInt8) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (c' : Chain) : Prop :=
  CoreAdm w c ms sg ix hCpi linked → w.Inv c →
  ∃ o : LiveOp, o.code = op ∧ CoreBodySpec w o c ms sg ix c' ∧ StepFacts w (.live o) c c' ∧ c'.slot = c.slot ∧
    ∀ k a a', c.accts k = some a → c'.accts k = some a' →
      AbstractInsuranceSpecs.MktInsStepLaw w.progId sg a a' ∧ AbstractInsuranceSpecs.MktBufStepLaw w.progId sg a a'
private theorem dexBucketsEq_of_false {ok : DexOp → Prop} (hf : ∀ k, ¬ ok k) {D D' : Dex}
    (h : DexBucketsRel ok D D') : DexBucketsEq D D' :=
  let ⟨_, eq, tr⟩ := h
  (by induction tr with | refl => rfl | snoc _ s _ => exact absurd s.choose_spec.1 (hf _) : D' = _) ▸ eq
private theorem liq_dmp_auth {w : TypedWorld} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix) (hInv : w.Inv c)
    (hRun : Core.TradeAndLiqOps.handleLiquidate ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () t) :
    DmpAuth w c ms (· ≠ STATUS_RESOLVED) := by
  obtain ⟨b, nd, En, out⟩ := liq_body hB hInv hRun
  obtain ⟨d, hd, isD⟩ := En.dex
  obtain ⟨m, hm, isM⟩ := En.mkt
  obtain ⟨p, hp, isP⟩ := En.pfl
  have mR : mktOf m = Market.read b.sPre (b.dataPtr 1) := AbstractSimpleSpecs.accountEq b hm ▸
    Market.readBytes_eq_read_pre b (nd 1) (AbstractSimpleSpecs.acctFit b hm isM.2.1)
  have hLive : (Market.read b.sPre (b.dataPtr 1)).status ≠ STATUS_RESOLVED := by
    rcases out with ⟨_, _, _, _, _, _, R⟩ | ⟨_, _, _, _, _, _, _, _, _, _, R⟩
    · exact R.livePre
    · exact R.preActive ▸ by decide
  exact ⟨⟨d, slotKey_eq b (i := 0) ▸ hd, isD⟩, ⟨m, slotKey_eq b (i := 1) ▸ hm, isM, mR ▸ hLive⟩,
    ⟨p, slotKey_eq b (i := 2) ▸ hp, isP⟩⟩
private theorem coreBodySpec_of_run (w : TypedWorld) (o : LiveOp) {c : AccountDb} {ms : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState}
    (hB : AgaveTxBounds c ms sg ix) (hInv : w.Inv c) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hRun : o.handler ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) = .ok () t)
    (hScope : w.VaultSeedScope o ms) : CoreBodySpec w o c ms sg ix (commitTx c ms sg t) := by
  by_cases ho : o.code ∈ tokenOpCodes
  · simpa only [CoreBodySpec, ho, ↓reduceIte] using
      vaultOps_spec w o ho c ms sg ix hCpi t hB hInv hPol h22 hSig hRun hScope
  simp only [CoreBodySpec, ho, ↓reduceIte]
  have hb := (nonVault_handlerBoth w o ho c ms sg ix hCpi t hB hInv hPol h22 hSig hRun hScope).2.2.2
  have hAuth : opAuth w o c ms sg ix := by
    cases o
    case trade => exact trade_auth_spec w hB hInv hRun
    case liquidate =>
      exact ⟨liq_dmp_auth hB hInv hRun, fun eq => liq_mode1_auth_spec w hB hInv hPol h22 hSig hScope eq hRun⟩
    case tradeWithMatcher => exact tradeWithMatcher_auth_spec hB hRun
    case refreshLeg => exact refreshLeg_auth_spec w hB hInv hRun
    case clearDeadLeg => exact clearDeadLeg_auth_spec w hB hInv hRun
    case claimResolved => exact (claimResolved_dex_auth_spec w hB hInv hRun).2
    case initDex | createMarket | updateOracle | initPortfolio | startWindDown | closeAccount
    | setPortfolioMatcher => exact simple_auth_spec w _ (.inl rfl) hB hPol h22 hRun
    case resolveMarket => exact simple_auth_spec w _ (.inr rfl) hB hPol h22 hRun
    all_goals exact absurd ho (by decide)
  by_cases hs : isSimpleOp o
  · have hf : ∀ k, ¬ opDexOk ix o k := by
      cases o
      case refreshLeg | clearDeadLeg | resolveMarket | claimResolved | trade | tradeWithMatcher
      | liquidate => exact absurd hs (by decide)
      all_goals exact nofun
    exact ⟨hAuth, (ite_eq_left hs).symm ▸ fun _ _ hd hd' id id' => dexBucketsEq_of_false hf (hb _ _ hd hd' id id')⟩
  · by_cases hcr : o = .claimResolved
    · subst hcr
      exact ⟨hAuth, (claimResolved_dex_auth_spec w hB hInv hRun).1⟩
    · exact ⟨hAuth, (ite_eq_right hs).symm ▸ (ite_eq_right hcr).symm ▸ hb⟩
/-- **Per-opcode `OpContract` for `Percolator.Core.dispatch` (all 21 live opcodes, 0 `WaveHandlers` premise).** -/
def coreOpContract (w : TypedWorld) (op : UInt8) : OpContract w.progId Percolator.Core.dispatch op where
  Enabled := fun c ms sg ix hCpi linked => CoreAdm w c ms sg ix hCpi linked ∧ w.Inv c
  Spec := CoreOpSpec w op
  Foot := fun ms k => metaIsWritable ms k = true
  sound {c ms sg ix hCpi linked t} hB hOp hRun hAdm hInv := by
    obtain ⟨hPol, h22, hSig, hScope, rfl⟩ := hAdm
    rw [LinkedCpiAuto.serializeTxWithLinkedCpi_nil] at hRun
    obtain ⟨o, hCode, hH⟩ := routeOK hB hRun
    exact ⟨o, hCode.symm.trans hOp, coreBodySpec_of_run w o hB hInv hPol h22 hSig hH (hScope o t hCode hRun),
      (core_wave_handlers w).get o c ms sg ix hCpi t hB hInv hPol h22 hSig hH (hScope o t hCode hRun), rfl,
      fun _ _ _ ha ha' => ⟨core_dispatch_mktInsStepLaw w hB hInv hPol h22 hSig hScope hRun ha ha',
        core_dispatch_mktBufStepLaw w hB hInv hPol h22 hSig hScope hRun ha ha'⟩⟩
  frame {c ms sg ix hCpi linked t} _ _ _ k hClean := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq c ms sg t ((Bool.not_eq_true _).mp hClean)]
/-- Invalid / dead Core opcodes fail to commit (so `coreOpContract` holds vacuously). -/
theorem core_invalid_op_fails {pid : Pubkey} {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {t : SvmState} (hB : AgaveTxBounds c ms sg ix)
    (hBad : ∀ o : LiveOp, o.code ≠ byteArrayRead ix 0) :
    Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix pid hCpi) ≠ .ok () t :=
  fun hRun => (routeOK hB hRun).elim fun _ ⟨hc, _⟩ => hBad _ hc.symm
/-- Whole-trace `w.Inv` preservation across `TxStep` traces of `Core.dispatch` via `OpContract.dispatch_inv`. -/
theorem core_txTrace_inv (w : TypedWorld) {c c' : Chain}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hInv : w.Inv c) : w.Inv c' :=
  OpContract.dispatch_inv (coreOpContract w)
    (fun _ _ ⟨_, _, _, _, _, a, sp, _⟩ hI => (sp a hI).choose_spec.2.2.1.1) tr hInv

/-! ## 2. Opcode-indexed `CoreOpStep` simulation (ZERO `coreRebalance`, ZERO `lowerVNav`) -/
def progIdx : Prog → Fin 6
  | .core => 0 | .vault => 1 | .insurance => 2 | .reward => 3 | .governance => 4 | _ => 5
def compiledStepOf (w : TypedWorld) (i : Fin 6) (c c' : AccountDb) : Prop :=
  ∃ p : Prog, progIdx p = i ∧ CompiledPercolator6Step w p c c'
/-- Single resolved-dust sweep step (strictly the 5 `.sweep*` constructors of `CoreStep`). -/
inductive SweepStep : W → W → Prop
  | sweepDustToIns {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      SweepStep s { s with payout := s.payout - a, insurance := s.insurance + a }
  | sweepDustToFee {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      SweepStep s { s with payout := s.payout - a, fee := s.fee + a }
  | sweepOrphanIns {s : W} (a : Nat) : 0 < a → a + s.iReserved ≤ s.insurance →
      SweepStep s { s with insurance := s.insurance - a, fee := s.fee + a }
  | sweepOrphanBufToFee {s : W} (a : Nat) : 0 < a → a ≤ s.buffer →
      SweepStep s { s with buffer := s.buffer - a, fee := s.fee + a }
  | sweepOrphanBufToIns {s : W} (a : Nat) : 0 < a → a ≤ s.buffer →
      SweepStep s { s with buffer := s.buffer - a, insurance := s.insurance + a }
/-- Finite trace of resolved-dust sweep steps (`SweepStep`). -/
abbrev SweepTrace := LeanSVM.Verify.Star SweepStep
/-- Single `CoreStep` (or `front` + `settlePayout` for `.pnl`) indexed by `DexOp`. -/
inductive CoreDexStep : DexOp → W → W → Prop
  | chargeFee {s : W} (a : Nat) : 0 < a → a + s.vNav ≤ s.userCash →
      CoreDexStep .fee s { s with userCash := s.userCash - a, fee := s.fee + a }
  | frontAndSettle {s : W} (f t : Nat) : 0 < f → f + s.iReserved ≤ s.insurance → 0 < t → t ≤ s.payout + f →
      CoreDexStep .pnl s { s with insurance := s.insurance - f, payout := s.payout + f - t,
                                  insFronted := s.insFronted + f, userCash := s.userCash + t }
  | settlePayout {s : W} (a : Nat) : 0 < a → a ≤ s.payout →
      CoreDexStep .pnl s { s with payout := s.payout - a, userCash := s.userCash + a }
  | settleLoser {s : W} (r t : Nat) : 0 < r + t → r + t + s.vNav ≤ s.userCash →
      CoreDexStep .loser s { s with userCash := s.userCash - (r + t), insurance := s.insurance + r,
                                    payout := s.payout + t, insFronted := s.insFronted - min r s.insFronted }
  | badDebtCover {s : W} (r t : Nat) : 0 < r + t → r + t ≤ s.buffer →
      CoreDexStep .badDebt s { s with buffer := s.buffer - (r + t), insurance := s.insurance + r,
                                      payout := s.payout + t, insFronted := s.insFronted - min r s.insFronted }
  | liqFee {s : W} (a : Nat) : 0 < a → a + s.vNav ≤ s.userCash → a ≤ s.coreVault →
      CoreDexStep .liqFee s { s with coreVault := s.coreVault - a, userCash := s.userCash - a }
  | sweep {s s' : W} : SweepStep s s' → CoreDexStep .sweep s s'
/-- Finite trace of `CoreDexStep`s permitted by `ok : DexOp → Prop`. -/
abbrev CoreOpTrace (ok : DexOp → Prop) (s s' : W) : Prop :=
  LeanSVM.Verify.Star (fun a b => ∃ k, ok k ∧ CoreDexStep k a b) s s'
/-- Op 17 (`ClaimResolved`): at most one residual-only `settlePayout` (never `front`) followed by `SweepTrace`. -/
def ClaimResolvedCoreStep (s s' : W) : Prop :=
  ∃ sm, (sm = s ∨ ∃ a : Nat, 0 < a ∧ a ≤ s.payout ∧
    sm = { s with payout := s.payout - a, userCash := s.userCash + a }) ∧ SweepTrace sm s'
private abbrev trackedOrStutter (w : TypedWorld) (ms : List TxAccMeta) (s s' : W) (P : Prop) : Prop :=
  (¬ isTrackedDex w ms ∧ s' = s) ∨ (isTrackedDex w ms ∧ P)
/-- Opcode-indexed Core abstract step: enforces `opAuth`, exact vault `CoreStep` (or stutter if untracked),
    0 steps on simple ops, `SweepTrace` on Op 16, `ClaimResolvedCoreStep` on Op 17, and `CoreOpTrace (opDexOk ix o)`
    on Ops 10, 11, 12, 13, 23. -/
def CoreOpStep (w : TypedWorld) (op : UInt8) (c : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (s s' : W) : Prop :=
  ∃ o : LiveOp, o.code = op ∧ opAuth w o c ms sg ix ∧
    let a := (byteArrayReadU64 ix 1).toNat
    match o with
    | .depositCollateral => trackedOrStutter w ms s s'
        (0 < a ∧ s' = { s with coreVault := s.coreVault + a, userCash := s.userCash + a })
    | .withdrawCollateral => trackedOrStutter w ms s s'
        (0 < a ∧ a + s.vNav ≤ s.userCash ∧ a ≤ s.coreVault ∧
          s' = { s with coreVault := s.coreVault - a, userCash := s.userCash - a })
    | .depositInsurance => trackedOrStutter w ms s s'
        (0 < a ∧ s' = { s with coreVault := s.coreVault + a, insurance := s.insurance + a })
    | .withdrawInsurance => trackedOrStutter w ms s s'
        (0 < a ∧ a + s.iReserved ≤ s.insurance ∧ a ≤ s.coreVault ∧
          s' = { s with coreVault := s.coreVault - a, insurance := s.insurance - a })
    | .depositBuffer => trackedOrStutter w ms s s'
        (0 < a ∧ s' = { s with coreVault := s.coreVault + a, buffer := s.buffer + a })
    | .withdrawBuffer => trackedOrStutter w ms s s'
        (0 < a ∧ a ≤ s.buffer ∧ a ≤ s.coreVault ∧
          s' = { s with coreVault := s.coreVault - a, buffer := s.buffer - a })
    | .claimReward => trackedOrStutter w ms s s' (∃ (m : ChainAcct) (ca : UInt64), c.accts (slotKey ms 1) = some m ∧
        ca = (if byteArrayReadU64 ix 1 == 0 then (mktOf m).rewardAccrued else byteArrayReadU64 ix 1) ∧
        0 < ca.toNat ∧ ca.toNat ≤ s.fee ∧ ca.toNat ≤ s.coreVault ∧
        s' = { s with coreVault := s.coreVault - ca.toNat, fee := s.fee - ca.toNat })
    | .initDex | .createMarket | .updateOracle | .initPortfolio | .startWindDown | .closeAccount
    | .setPortfolioMatcher => s' = s
    | .resolveMarket => SweepTrace s s'
    | .claimResolved => ClaimResolvedCoreStep s s'
    | .refreshLeg | .clearDeadLeg | .trade | .tradeWithMatcher | .liquidate => CoreOpTrace (opDexOk ix o) s s'
theorem SweepStep.toCore : ∀ {s s'}, SweepStep s s' → CoreStep s s'
  | _, _, .sweepDustToIns a h1 h2 => .sweepDustToIns a h1 h2
  | _, _, .sweepDustToFee a h1 h2 => .sweepDustToFee a h1 h2
  | _, _, .sweepOrphanIns a h1 h2 => .sweepOrphanIns a h1 h2
  | _, _, .sweepOrphanBufToFee a h1 h2 => .sweepOrphanBufToFee a h1 h2
  | _, _, .sweepOrphanBufToIns a h1 h2 => .sweepOrphanBufToIns a h1 h2
private theorem starMono {R Q : W → W → Prop} (h : ∀ {a b}, R a b → Q a b) {a b : W}
    (ht : LeanSVM.Verify.Star R a b) : LeanSVM.Verify.Star Q a b := by
  induction ht with
  | refl => exact .refl _
  | snoc _ s ih => exact .snoc ih (h s)
theorem SweepTrace.toStar {cap : Nat} {s s' : W} (ht : SweepTrace s s') : LeanSVM.Verify.Star (stepOf cap 0) s s' :=
  starMono SweepStep.toCore ht
theorem CoreDexStep.toStar {cap : Nat} : ∀ {k s s'}, CoreDexStep k s s' → LeanSVM.Verify.Star (stepOf cap 0) s s'
  | _, _, _, .chargeFee a h1 h2 => .snoc (.refl _) (.chargeFee a h1 h2)
  | _, _, _, .frontAndSettle f t h1 h2 h3 h4 => .snoc (.snoc (.refl _) (.front f h1 h2)) (.settlePayout t h3 h4)
  | _, _, _, .settlePayout a h1 h2 => .snoc (.refl _) (.settlePayout a h1 h2)
  | _, _, _, .settleLoser r t h1 h2 => .snoc (.refl _) (.settleLoser r t h1 h2)
  | _, _, _, .badDebtCover r t h1 h2 => .snoc (.refl _) (.badDebtCover r t h1 h2)
  | _, _, _, .liqFee a h1 h2 h3 => .snoc (.refl _) (.liqFee a h1 h2 h3)
  | _, _, _, .sweep hs => .snoc (.refl _) hs.toCore
theorem CoreOpTrace.toStar {cap : Nat} {ok : DexOp → Prop} {s s' : W} :
    CoreOpTrace ok s s' → LeanSVM.Verify.Star (stepOf cap 0) s s'
  | .refl _ => .refl _ | .snoc h' st => (CoreOpTrace.toStar h').trans st.choose_spec.2.toStar
theorem ClaimResolvedCoreStep.toStar {cap : Nat} {s s' : W} :
    ClaimResolvedCoreStep s s' → LeanSVM.Verify.Star (stepOf cap 0) s s'
  | ⟨_, .inl rfl, hSw⟩ => hSw.toStar
  | ⟨_, .inr ⟨_, hp, hl, rfl⟩, hSw⟩ =>
    ((.snoc (.refl _) (.settlePayout _ hp hl) : LeanSVM.Verify.Star (stepOf cap 0) _ _)).trans hSw.toStar
/-- Every opcode-indexed `CoreOpStep` lifts to `Star (stepOf cap 0)`. -/
theorem CoreOpStep.toStar {w : TypedWorld} {op : UInt8} {c : Chain} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {s s' : W} (cap : Nat) (h : CoreOpStep w op c ms sg ix s s') :
    LeanSVM.Verify.Star (stepOf cap 0) s s' := by
  obtain ⟨o, -, -, hBody⟩ := h
  cases o
  case depositCollateral => exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, hp, e⟩ => e ▸ .snoc (.refl _) (.userDeposit _ hp)
  case withdrawCollateral =>
    exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, hp, hl, hv, e⟩ => e ▸ .snoc (.refl _) (.userWithdraw _ hp hl hv)
  case depositInsurance => exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, hp, e⟩ => e ▸ .snoc (.refl _) (.insDeposit _ hp)
  case withdrawInsurance =>
    exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, hp, hl, hv, e⟩ => e ▸ .snoc (.refl _) (.insWithdraw _ hp hl hv)
  case depositBuffer => exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, hp, e⟩ => e ▸ .snoc (.refl _) (.depositBuffer _ hp)
  case withdrawBuffer =>
    exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, hp, hl, hv, e⟩ => e ▸ .snoc (.refl _) (.withdrawBuffer _ hp hl hv)
  case claimReward =>
    exact hBody.elim (·.2 ▸ .refl _) fun ⟨_, _, _, _, _, hp, hl, hv, e⟩ => e ▸ .snoc (.refl _) (.claimReward _ hp hl hv)
  case resolveMarket | claimResolved | refreshLeg | clearDeadLeg | trade | tradeWithMatcher | liquidate =>
    exact hBody.toStar
  all_goals
    subst hBody
    exact .refl _
def DexMatch (d : Dex) (s : W) : Prop :=
  s.coreVault = d.vaultBalance.toNat ∧ s.userCash = d.totalCapital.toNat ∧ s.insurance = d.totalInsurance.toNat ∧
  s.buffer = d.totalBuffer.toNat ∧ s.payout = d.totalResidual.toNat ∧ s.fee = d.totalRewards.toNat ∧
  s.iReserved = 0 ∧ s.vNav = 0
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
  vNavZero : s.vNav = 0
theorem Percolator6ChainRel.coreVault_le_splBal {w : TypedWorld} {c : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) : s.coreVault ≤ w.splBal c :=
  hR.coreVaultEq ▸ (TypedWorld.inv_ledger hR.inv).2
private abbrev addN := @MathAuto.toNat_add_eq
private abbrev subNN := @MathAuto.toNat_sub_eq
private theorem leN {a b : UInt64} (h : a ≤ b) : a.toNat ≤ b.toNat := UInt64.le_iff_toNat_le.mp h
private theorem subN {a b : UInt64} (h : b ≤ a) : (a - b).toNat = a.toNat - b.toNat := subNN (leN h)
private theorem dexStep_coreDexStep {k : DexOp} {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hStep : DexStep k d d') : ∃ s', CoreDexStep k s s' ∧ DexMatch d' s' ∧ s'.slot = slot := by
  obtain ⟨hV, hU, hI, hB, hP, hF, hRes, hNav⟩ := id hM
  cases hStep with
  | chargeFee f hp hl hnw =>
    have := leN hl
    exact ⟨_, .chargeFee f.toNat hp (by omega),
      ⟨hV, by rw [hU, subN hl], hI, hB, hP, by rw [hF, addN hnw], hRes, hNav⟩, hSlot⟩
  | realizePnl fromR fromIns hp hr hi hnw =>
    have hLr := leN hr
    have hLi := leN hi
    have hSum : (fromR + fromIns).toNat = fromR.toNat + fromIns.toNat := addN (by omega)
    have hUC := (addN (Nat.lt_of_le_of_lt (by omega : _ ≤ d.totalCapital.toNat + (fromR + fromIns).toNat)
      (by omega : d.totalCapital.toNat + (fromR + fromIns).toNat < 2 ^ 64))).trans
      (congrArg (d.totalCapital.toNat + ·) hSum)
    by_cases hPos : 0 < fromIns.toNat
    · exact ⟨_, .frontAndSettle fromIns.toNat (fromR.toNat + fromIns.toNat) hPos (by omega) (by omega) (by omega),
        ⟨hV, by rw [hUC, hU], by rw [subN hi, hI], hB, by
          dsimp only
          rw [subN hr, hP]
          omega, hF, hRes, hNav⟩, hSlot⟩
    · exact ⟨_, .settlePayout fromR.toNat (by omega) (by omega), ⟨hV, by rw [hUC, hU, (by omega : fromIns.toNat = 0),
        Nat.add_zero], by rw [subN hi, hI, (by omega : fromIns.toNat = 0), Nat.sub_zero], hB,
        by rw [subN hr, hP], hF, hRes, hNav⟩, hSlot⟩
  | settleLoser rep toR hp hl hIn hRn =>
    have hS' : (rep + toR).toNat = rep.toNat + toR.toNat := addN (Nat.lt_of_le_of_lt hl d.totalCapital.toNat_lt)
    exact ⟨_, .settleLoser rep.toNat toR.toNat hp (by omega), ⟨hV, by rw [hU, subN (UInt64.le_iff_toNat_le.mpr
      (hS'.symm ▸ hl)), hS'], by rw [hI, addN hIn], hB, by rw [hP, addN hRn], hF, hRes, hNav⟩, hSlot⟩
  | badDebtCover rep toR hp hl hIn hRn =>
    have hS' : (rep + toR).toNat = rep.toNat + toR.toNat := addN (Nat.lt_of_le_of_lt hl d.totalBuffer.toNat_lt)
    exact ⟨_, .badDebtCover rep.toNat toR.toNat hp (hB ▸ hl), ⟨hV, hU, by rw [hI, addN hIn],
      by rw [hB, subN (UInt64.le_iff_toNat_le.mpr (hS'.symm ▸ hl)), hS'], by rw [hP, addN hRn], hF, hRes, hNav⟩, hSlot⟩
  | liqFee f hp hc hv =>
    have := leN hc
    exact ⟨_, .liqFee f.toNat hp (by omega) (hV ▸ leN hv),
      ⟨by rw [hV, subN hv], by rw [hU, subN hc], hI, hB, hP, hF, hRes, hNav⟩, hSlot⟩
  | sweepDustToIns a hp hr hi => exact ⟨_, .sweep (.sweepDustToIns a.toNat hp (hP ▸ leN hr)),
      ⟨hV, hU, by rw [hI, addN hi], hB, by rw [hP, subN hr], hF, hRes, hNav⟩, hSlot⟩
  | sweepDustToFee a hp hr hf => exact ⟨_, .sweep (.sweepDustToFee a.toNat hp (hP ▸ leN hr)),
      ⟨hV, hU, hI, hB, by rw [hP, subN hr], by rw [hF, addN hf], hRes, hNav⟩, hSlot⟩
  | sweepOrphanIns a hp hi hf => exact ⟨_, .sweep (.sweepOrphanIns a.toNat hp (hI ▸ hRes ▸ leN hi)),
      ⟨hV, hU, by rw [hI, subN hi], hB, hP, by rw [hF, addN hf], hRes, hNav⟩, hSlot⟩
  | sweepOrphanBufToFee a hp hb hf => exact ⟨_, .sweep (.sweepOrphanBufToFee a.toNat hp (hB ▸ leN hb)),
      ⟨hV, hU, hI, by rw [hB, subN hb], hP, by rw [hF, addN hf], hRes, hNav⟩, hSlot⟩
  | sweepOrphanBufToIns a hp hb hi => exact ⟨_, .sweep (.sweepOrphanBufToIns a.toNat hp (hB ▸ leN hb)),
      ⟨hV, hU, by rw [hI, addN hi], by rw [hB, subN hb], hP, hF, hRes, hNav⟩, hSlot⟩
private theorem dexMatch_eq {d dm : Dex} {s : W} (hEq : DexBucketsEq d dm) (hM : DexMatch d s) : DexMatch dm s := by
  obtain ⟨eV, eU, eI, eB, eP, eF⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [DexBucketsEq, Prod.mk.injEq] using hEq
  exact ⟨eV ▸ hM.1, eU ▸ hM.2.1, eI ▸ hM.2.2.1, eB ▸ hM.2.2.2.1, eP ▸ hM.2.2.2.2.1, eF ▸ hM.2.2.2.2.2.1,
    hM.2.2.2.2.2.2.1, hM.2.2.2.2.2.2.2⟩
private theorem dexTrace_opTrace {ok : DexOp → Prop} {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hTr : DexTrace ok d d') : ∃ s', CoreOpTrace ok s s' ∧ DexMatch d' s' ∧ s'.slot = slot := by
  induction hTr with
  | refl => exact ⟨s, .refl s, hM, hSlot⟩
  | snoc _ hSt ih =>
    obtain ⟨s₁, tr₁, hm₁, sl₁⟩ := ih
    obtain ⟨s₂, st₂, hm₂, sl₂⟩ := dexStep_coreDexStep sl₁ hm₁ hSt.choose_spec.2
    exact ⟨s₂, .snoc tr₁ ⟨_, hSt.choose_spec.1, st₂⟩, hm₂, sl₂⟩
private theorem coreOpTrace_sweep {s s' : W} (h : CoreOpTrace (· = .sweep) s s') : SweepTrace s s' := by
  induction h with
  | refl => exact .refl s
  | snoc _ st ih =>
    rcases st with ⟨k, rfl, hSt⟩
    cases hSt
    exact .snoc ih ‹_›
private theorem claimResolved_coreStep {d d' : Dex} {s : W} {slot : Nat} (hSlot : s.slot = slot)
    (hM : DexMatch d s) (hRel : ClaimResolvedDexRel d d') :
    ∃ s', ClaimResolvedCoreStep s s' ∧ DexMatch d' s' ∧ s'.slot = slot := by
  obtain ⟨dm, eq, tr | ⟨pay, hp, hr, hc, tr⟩⟩ := hRel
  · obtain ⟨s', hTr, hM', hSl⟩ := dexTrace_opTrace hSlot (dexMatch_eq eq hM) tr
    exact ⟨s', ⟨s, .inl rfl, coreOpTrace_sweep hTr⟩, hM', hSl⟩
  · have hM0 := dexMatch_eq eq hM
    let sm : W := { s with payout := s.payout - pay.toNat, userCash := s.userCash + pay.toNat }
    have hUsm : sm.userCash = (dm.totalCapital + pay).toNat :=
      (hM0.2.1 ▸ rfl : s.userCash + pay.toNat = dm.totalCapital.toNat + pay.toNat).trans (addN hc).symm
    have hPsm : sm.payout = (dm.totalResidual - pay).toNat :=
      (hM0.2.2.2.2.1 ▸ rfl : s.payout - pay.toNat = dm.totalResidual.toNat - pay.toNat).trans (subN hr).symm
    have hMm : DexMatch { dm with totalCapital := dm.totalCapital + pay, totalResidual := dm.totalResidual - pay } sm :=
      ⟨hM0.1, hUsm, hM0.2.2.1, hM0.2.2.2.1, hPsm, hM0.2.2.2.2.2.1, hM0.2.2.2.2.2.2.1, hM0.2.2.2.2.2.2.2⟩
    obtain ⟨s', hTr, hM', hSl⟩ := dexTrace_opTrace (s := sm) hSlot hMm tr
    exact ⟨s', ⟨sm, .inr ⟨pay.toNat, hp, hM0.2.2.2.2.1 ▸ leN hr, rfl⟩, coreOpTrace_sweep hTr⟩, hM', hSl⟩
/-- Real per-opcode simulation of committed `Core.dispatch` runs by opcode-indexed `CoreOpStep` (ZERO `coreRebalance`,
    ZERO `lowerVNav`). -/
theorem core_committed_opStep (w : TypedWorld) (x : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (y : Chain) (s : W)
    (hAdm : CoreAdm w x ms sg ix hCpi linked) (hR : Percolator6ChainRel w x s)
    (hSp : CoreOpSpec w (byteArrayRead ix 0) x ms sg ix hCpi linked y) :
    ∃ s', Percolator6ChainRel w y s' ∧ CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s' := by
  obtain ⟨o, hCode, hBody, ⟨hInv', -⟩, hSlot', -⟩ := hSp hAdm hR.inv
  have hCon := (TypedWorld.inv_ledger hR.inv).1
  dsimp only [TypedWorld.liabilities, TypedWorld.vaultBal] at hCon
  have hM : DexMatch (dexOf (x.acctOrEmpty w.dexKey)) s :=
    ⟨hR.coreVaultEq, hR.userCashEq, hR.insuranceEq, hR.bufferEq, hR.payoutEq, hR.feeEq, hR.reservedZero, hR.vNavZero⟩
  have hSl : s.slot = y.slot.toNat := hR.slotEq.trans (congrArg UInt64.toNat hSlot'.symm)
  obtain ⟨d0, -, hD0, hIs0, -⟩ := id hR.inv
  obtain ⟨d1, -, hD1, hIs1, -⟩ := id hInv'
  let pack {s' : W} (hOp : CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s')
      (m : DexMatch (dexOf (y.acctOrEmpty w.dexKey)) s') (sl' : s'.slot = y.slot.toNat) :
      ∃ s', Percolator6ChainRel w y s' ∧ CoreOpStep w (byteArrayRead ix 0) x ms sg ix s s' :=
    ⟨s', ⟨hInv', sl', m.1, m.2.1, m.2.2.1, m.2.2.2.1, m.2.2.2.2.1, m.2.2.2.2.2.1,
      m.2.2.2.2.2.2.1, m.2.2.2.2.2.2.2⟩, hOp⟩
  let dexRel {Q : Dex → Dex → Prop} (h : DexsRel Q w.progId w.dexKey x y) :
      Q (dexOf (x.acctOrEmpty w.dexKey)) (dexOf (y.acctOrEmpty w.dexKey)) :=
    AgaveAuto.acctOrEmpty_eq_of_lookup hD0 ▸ AgaveAuto.acctOrEmpty_eq_of_lookup hD1 ▸ h d0 d1 hD0 hD1 hIs0 hIs1
  by_cases ho : o.code ∈ tokenOpCodes
  · simp only [CoreBodySpec, ho, ↓reduceIte] at hBody
    obtain ⟨hV, hU, hI, hB, hP, hF, hRes, hNav⟩ := id hM
    cases o
    all_goals first | exact absurd ho (by decide) | dsimp only [VaultOpSpec] at hBody
    case depositCollateral =>
      rcases hBody.2.2 with ⟨nt, eq⟩ | ⟨trk, hnw, eq⟩
      · exact pack ⟨.depositCollateral, hCode, ⟨hBody.1, hBody.2.1⟩, .inl ⟨nt, rfl⟩⟩ (eq ▸ hM) hSl
      · exact pack ⟨.depositCollateral, hCode, ⟨hBody.1, hBody.2.1⟩, .inr ⟨trk, hBody.2.1, rfl⟩⟩
          (eq.symm ▸ ⟨by rw [hV, addN hnw], by rw [hU, addN (by omega)], hI, hB, hP, hF, hRes, hNav⟩) hSl
    case withdrawCollateral =>
      rcases hBody.2.2 with ⟨nt, eq⟩ | ⟨trk, hlV, hlC, eq⟩
      · exact pack ⟨.withdrawCollateral, hCode, ⟨hBody.1, hBody.2.1⟩, .inl ⟨nt, rfl⟩⟩ (eq ▸ hM) hSl
      · exact pack ⟨.withdrawCollateral, hCode, ⟨hBody.1, hBody.2.1⟩, .inr ⟨trk, hBody.2.1, by omega, by omega, rfl⟩⟩
          (eq.symm ▸ ⟨by rw [hV, subNN hlV], by rw [hU, subNN hlC], hI, hB, hP, hF, hRes, hNav⟩) hSl
    case depositInsurance =>
      rcases hBody.2.2 with ⟨nt, eq⟩ | ⟨trk, hnw, eq⟩
      · exact pack ⟨.depositInsurance, hCode, ⟨hBody.1, hBody.2.1⟩, .inl ⟨nt, rfl⟩⟩ (eq ▸ hM) hSl
      · exact pack ⟨.depositInsurance, hCode, ⟨hBody.1, hBody.2.1⟩, .inr ⟨trk, hBody.2.1, rfl⟩⟩
          (eq.symm ▸ ⟨by rw [hV, addN hnw], hU, by rw [hI, addN (by omega)], hB, hP, hF, hRes, hNav⟩) hSl
    case withdrawInsurance =>
      rcases hBody.2.2 with ⟨nt, eq⟩ | ⟨trk, hlV, hlI, eq⟩
      · exact pack ⟨.withdrawInsurance, hCode, ⟨hBody.1, hBody.2.1⟩, .inl ⟨nt, rfl⟩⟩ (eq ▸ hM) hSl
      · exact pack ⟨.withdrawInsurance, hCode, ⟨hBody.1, hBody.2.1⟩, .inr ⟨trk, hBody.2.1, by omega, by omega, rfl⟩⟩
          (eq.symm ▸ ⟨by rw [hV, subNN hlV], hU, by rw [hI, subNN hlI], hB, hP, hF, hRes, hNav⟩) hSl
    case depositBuffer =>
      rcases hBody.2.2 with ⟨nt, eq⟩ | ⟨trk, hnw, eq⟩
      · exact pack ⟨.depositBuffer, hCode, ⟨hBody.1, hBody.2.1⟩, .inl ⟨nt, rfl⟩⟩ (eq ▸ hM) hSl
      · exact pack ⟨.depositBuffer, hCode, ⟨hBody.1, hBody.2.1⟩, .inr ⟨trk, hBody.2.1, rfl⟩⟩
          (eq.symm ▸ ⟨by rw [hV, addN hnw], hU, hI, by rw [hB, addN (by omega)], hP, hF, hRes, hNav⟩) hSl
    case withdrawBuffer =>
      rcases hBody.2.2 with ⟨nt, eq⟩ | ⟨trk, hlV, hlB, eq⟩
      · exact pack ⟨.withdrawBuffer, hCode, ⟨hBody.1, hBody.2.1⟩, .inl ⟨nt, rfl⟩⟩ (eq ▸ hM) hSl
      · exact pack ⟨.withdrawBuffer, hCode, ⟨hBody.1, hBody.2.1⟩, .inr ⟨trk, hBody.2.1, by omega, by omega, rfl⟩⟩
          (eq.symm ▸ ⟨by rw [hV, subNN hlV], hU, hI, by rw [hB, subNN hlB], hP, hF, hRes, hNav⟩) hSl
    case claimReward =>
      obtain ⟨ca, hPos, ⟨m, hm, isM, nz, eqK, sig, hCa⟩, hWd⟩ := hBody
      have hAuth : opAuth w .claimReward x ms sg ix := ⟨ca, hPos, m, hm, isM, nz, eqK, sig, hCa⟩
      rcases hWd with ⟨nt, eq⟩ | ⟨trk, hlV, hlF, eq⟩
      · exact pack ⟨.claimReward, hCode, hAuth, .inl ⟨nt, rfl⟩⟩ (eq ▸ hM) hSl
      · exact pack ⟨.claimReward, hCode, hAuth, .inr ⟨trk, m, ca, hm, hCa, hPos, by omega, by omega, rfl⟩⟩
          (eq.symm ▸ ⟨by rw [hV, subNN hlV], hU, hI, hB, hP, by rw [hF, subNN hlF], hRes, hNav⟩) hSl
  simp only [CoreBodySpec, ho, ↓reduceIte] at hBody
  by_cases hs : isSimpleOp o
  · simp only [hs, ↓reduceIte] at hBody
    have hMs := dexMatch_eq (dexRel hBody.2) hM
    cases o
    all_goals first | exact absurd hs (by decide) | exact pack ⟨_, hCode, hBody.1, rfl⟩ hMs hSl
  · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hBody
    by_cases hcr : o = .claimResolved
    · subst hcr
      obtain ⟨s', hSt, hMs, hSl'⟩ := claimResolved_coreStep hSl hM (dexRel hBody.2)
      exact pack ⟨.claimResolved, hCode, hBody.1, hSt⟩ hMs hSl'
    · simp only [hcr, ↓reduceIte] at hBody
      have hRel := dexRel hBody.2
      obtain ⟨s', hTr, hMs, hSl'⟩ := dexTrace_opTrace hSl (dexMatch_eq hRel.choose_spec.1 hM) hRel.choose_spec.2
      cases o
      case resolveMarket => exact pack ⟨.resolveMarket, hCode, hBody.1, coreOpTrace_sweep hTr⟩ hMs hSl'
      case refreshLeg => exact pack ⟨.refreshLeg, hCode, hBody.1, hTr⟩ hMs hSl'
      case clearDeadLeg => exact pack ⟨.clearDeadLeg, hCode, hBody.1, hTr⟩ hMs hSl'
      case trade => exact pack ⟨.trade, hCode, hBody.1, hTr⟩ hMs hSl'
      case tradeWithMatcher => exact pack ⟨.tradeWithMatcher, hCode, hBody.1, hTr⟩ hMs hSl'
      case liquidate => exact pack ⟨.liquidate, hCode, hBody.1, hTr⟩ hMs hSl'
      all_goals first | exact absurd ho (by decide) | exact absurd hs (by decide) | exact absurd rfl hcr
/-- Compiled `Core.dispatch` refines opcode-indexed `CoreOpStep` (or leaves chain + model unchanged on revert). -/
theorem core_compiled_refines_opStep (w : TypedWorld) {c : AccountDb} {ms : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} (hB : AgaveTxBounds c ms sg ix) (hPol : CpiPolicyAgave w.progId hCpi)
    (h22 : Token2022NoOwnerEscalation w.progId hCpi)
    (hSig : ExtendedSignerOk w.isOffCurve w.allowedSigners w.allowedInboundPdas sg)
    (hScope : w.TxVaultScope c ms sg ix hCpi) {s : W} (hR : Percolator6ChainRel w c s) :
    let c' := executeChainTxnWithCpi c w.progId Prog.core.dispatch ms sg ix hCpi
    ∃ s', Percolator6ChainRel w c' s' ∧ ((c' = c ∧ s' = s) ∨ CoreOpStep w (byteArrayRead ix 0) c ms sg ix s s') := by
  dsimp only [executeChainTxnWithCpi, Prog.dispatch]
  cases hRun : Percolator.Core.dispatch ACC_MEM_LO (serializeTxWithCpi c ms sg ix w.progId hCpi) with
  | err _ _ => exact ⟨s, hR, .inl ⟨rfl, rfl⟩⟩
  | ok u t =>
    cases u
    have hAdm : CoreAdm w c ms sg ix hCpi [] := ⟨hPol, h22, hSig, hScope, rfl⟩
    have hSp : CoreOpSpec w (byteArrayRead ix 0) c ms sg ix hCpi [] (commitTx c ms sg t) :=
      (coreOpContract w (byteArrayRead ix 0)).sound hB rfl
        (by simpa only [LinkedCpiAuto.serializeTxWithLinkedCpi_nil] using hRun)
    obtain ⟨s', hR', hOp⟩ := core_committed_opStep w c ms sg ix hCpi [] _ s hAdm hR hSp
    exact ⟨s', hR', .inr hOp⟩
/-- Simulation of committed `Core.dispatch` runs by `Star (stepOf cap 0)` (corollary of `core_committed_opStep`). -/
theorem core_committed_sim (w : TypedWorld) (cap : Nat) (x : Chain) (ms : List TxAccMeta) (sg : List Pubkey)
    (ix : ByteArray) (hCpi : VerifyCpiHandler) (linked : List (List UInt8)) (y : Chain) (s : W)
    (hAdm : CoreAdm w x ms sg ix hCpi linked) (hR : Percolator6ChainRel w x s)
    (hSp : CoreOpSpec w (byteArrayRead ix 0) x ms sg ix hCpi linked y) :
    ∃ s', Percolator6ChainRel w y s' ∧ LeanSVM.Verify.Star (stepOf cap 0) s s' :=
  let ⟨s', hR', hOp⟩ := core_committed_opStep w x ms sg ix hCpi linked y s hAdm hR hSp
  ⟨s', hR', hOp.toStar cap⟩
/-- Multi-step Core `TxStep` traces refine `Star (stepOf cap 0)` via `OpContract.refines_star`. -/
theorem core_txTrace_refines_star (w : TypedWorld) (cap : Nat) {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (TxStep w.progId Percolator.Core.dispatch (CoreAdm w)) c c')
    (hR : Percolator6ChainRel w c s) : ∃ s', Percolator6ChainRel w c' s' ∧ LeanSVM.Verify.Star (stepOf cap 0) s s' :=
  OpContract.refines_star (coreOpContract w) (fun x ms sg ix hCpi linked y a adm rel sp _ =>
    core_committed_sim w cap x ms sg ix hCpi linked y a adm rel sp) tr hR
private theorem starToTrace {α : Type} {R : α → α → Prop} {a b : α} (h : LeanSVM.Verify.Star R a b) :
    AbstractTrace R a b :=
  match h with | .refl _ => .refl a | .snoc h' st => .step (starToTrace h') st
/-- **Core compiled simulation (21/21 opcodes + reverted txs, 0 `WaveHandlers` premise, ZERO `coreRebalance`).** -/
theorem core_compiled_refines_star (w : TypedWorld) (cap : Nat) :
    RefinesStep (Percolator6ChainRel w) (CompiledPercolator6Step w .core) (AbstractTrace (stepOf cap 0)) := by
  intro c c' s hR hStep
  match hStep with
  | .core _ _ _ _ _ hB hPol h22 hSign hScope =>
    obtain ⟨s', hR', hOp⟩ := core_compiled_refines_opStep w hB hPol h22 hSign hScope hR
    exact ⟨s', hR', hOp.elim (fun ⟨_, e⟩ => e ▸ .refl _) fun h => starToTrace (h.toStar cap)⟩
private theorem rely_preserves_rel {w : TypedWorld} {c c' : AccountDb} {s : W}
    (hR : Percolator6ChainRel w c s) (hSlot : c'.slot = c.slot) (hRely : CoreRely w c c') :
    Percolator6ChainRel w c' s := by
  obtain ⟨hInv', -⟩ := stepFacts_of_rely hRely hR.inv
  obtain ⟨dA, -, hD, hDl, -⟩ := hR.inv
  obtain ⟨_, hD'⟩ := hRely.1 w.dexKey dA hD hDl.1
  have hEq : dexOf (c.acctOrEmpty w.dexKey) = dexOf (c'.acctOrEmpty w.dexKey) :=
    (congrArg dexOf (AgaveAuto.acctOrEmpty_eq_of_lookup hD)).trans
      (congrArg dexOf (AgaveAuto.acctOrEmpty_eq_of_lookup hD')).symm
  exact ⟨hInv', hSlot ▸ hR.slotEq, hEq ▸ hR.coreVaultEq, hEq ▸ hR.userCashEq, hEq ▸ hR.insuranceEq,
    hEq ▸ hR.bufferEq, hEq ▸ hR.payoutEq, hEq ▸ hR.feeEq, hR.reservedZero, hR.vNavZero⟩
/-- Non-Core compiled refinement (`LimitMatcher`/`OracleAmmMatcher` unconditional, 5 companions under `CoreRely`). -/
theorem noncore_compiled_refines_star (w : TypedWorld) (cap : Nat) {p : Prog} (hp : p ≠ .core) :
    RefinesStep (Percolator6ChainRel w) (CompiledPercolator6Step w p) (AbstractTrace (stepOf cap (progIdx p))) := by
  intro c c' s hR hStep
  let ret {x : Chain} (hSl : x.slot = c.slot) (r : CoreRely w c x) :
      ∃ s', Percolator6ChainRel w x s' ∧ AbstractTrace (stepOf cap (progIdx p)) s s' :=
    ⟨s, rely_preserves_rel hR hSl r, .refl s⟩
  cases hStep with
  | core => exact absurd rfl hp
  | limitMatcher _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact ret (executeChainTxnWithCpi_slot ..) (coreRely_of_external hNe (limitMatcher_external hSys hSpl hB _ _ _))
  | oracleAmm _ _ _ _ _ _ hNe hSys hSpl hB =>
    exact ret (executeChainTxnWithCpi_slot ..) (coreRely_of_external hNe (oracleAmm_external hSys hSpl hB _ _ _))
  | companion _ _ _ _ _ _ _ _ rely => exact ret (executeChainTxnWithCpi_slot ..) rely

/-! ## 3. Global compiled safety via `OpContractAuto` & `percolator6_compiled_safety_star` -/
/-- **Compiled 6-program trace safety (0 `WaveHandlers` premise, 0 `coreRebalance`, 0 undischarged `RefinesStep`).** -/
theorem percolator6_compiled_trace_safe {w : TypedWorld} {rules₀ auth₀ cap : Nat} {c₀ cₙ : AccountDb} {s₀ : W}
    (hR₀ : Percolator6ChainRel w c₀ s₀) (hSafe₀ : GlobalSafe rules₀ auth₀ cap s₀)
    (hTr : AbstractTrace (fun c c' => ∃ p, CompiledPercolator6Step w p c c') c₀ cₙ) :
    ∃ sₙ, Percolator6ChainRel w cₙ sₙ ∧ GlobalSafe rules₀ auth₀ cap sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault ≤ w.splBal cₙ := by
  have hRef : ∀ i, RefinesStep (Percolator6ChainRel w) (compiledStepOf w i)
      (AbstractTrace (percolator6 rules₀ auth₀ cap i).step) := fun i c c' s hR ⟨p, hp, hStep⟩ => by
    subst hp
    cases p
    case core => exact core_compiled_refines_star w cap c c' s hR hStep
    all_goals exact noncore_compiled_refines_star w cap (by decide) c c' s hR hStep
  have hMulti : AbstractTrace (AbstractRelyGuarantee.MultiCompiledStep (compiledStepOf w)) c₀ cₙ := by
    induction hTr with
    | refl => exact .refl _
    | step _ h ih => exact .step ih (.step (progIdx h.choose) ⟨_, rfl, h.choose_spec⟩)
  obtain ⟨sₙ, hRₙ, hSafeₙ⟩ := percolator6_compiled_safety_star hRef hR₀ hSafe₀ hMulti
  exact ⟨sₙ, hRₙ, hSafeₙ, hSafeₙ.bucketsConserved, hRₙ.coreVault_le_splBal⟩
/-- Program ID assignment across the eight compiled programs (`core` fixed at `w.progId`). -/
def progIdOf (w : TypedWorld) (extId : Prog → Pubkey) : Prog → Pubkey
  | .core => w.progId | p => extId p
/-- Admissibility for `OpContractAuto.MultiProgTxStep` (`#220` Stage 2 keeps `CoreRely` on CPI companions). -/
def progAdm (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) : TxPred :=
  match p with
  | .core => CoreAdm w
  | .limitMatcher | .oracleAmm => fun _ _ _ _ _ linked =>
      extId p ≠ w.progId ∧ extId p ≠ Pubkey.zero ∧ extId p ≠ splTokenProgId ∧ linked = []
  | _ => fun c ms sg ix hCpi linked =>
      CoreRely w c (executeChainTxnWithCpi c (extId p) p.dispatch ms sg ix hCpi) ∧ linked = []
private def nonCoreContract (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) (op : UInt8) :
    OpContract (progIdOf w extId p) p.dispatch op where
  Enabled := progAdm w extId p
  Spec := fun c ms sg ix hCpi linked c' =>
    p ≠ .core → progAdm w extId p c ms sg ix hCpi linked → c'.slot = c.slot ∧ CoreRely w c c'
  Foot := fun ms k => metaIsWritable ms k = true
  sound {c ms sg ix hCpi linked t} hB _ hRun hp hAdm := by
    have go {q : Prog} (hL : linked = []) (hpId : progIdOf w extId q = extId q)
        (hRun' : q.dispatch ACC_MEM_LO
          (LinkedCpiAuto.serializeTxWithLinkedCpi c ms sg ix (progIdOf w extId q) hCpi linked) = .ok () t)
        (hR : CoreRely w c (executeChainTxnWithCpi c (extId q) q.dispatch ms sg ix hCpi)) :
        (commitTx c ms sg t).slot = c.slot ∧ CoreRely w c (commitTx c ms sg t) := by
      have hEq : executeChainTxnWithCpi c (extId q) q.dispatch ms sg ix hCpi = commitTx c ms sg t := by
        subst hL
        rw [LinkedCpiAuto.serializeTxWithLinkedCpi_nil, hpId] at hRun'
        unfold executeChainTxnWithCpi
        dsimp only
        rw [hRun']
      exact hEq ▸ ⟨executeChainTxnWithCpi_slot .., hR⟩
    cases p
    case core => exact absurd rfl hp
    case limitMatcher =>
      exact go hAdm.2.2.2 rfl hRun
        (coreRely_of_external hAdm.1 (limitMatcher_external hAdm.2.1 hAdm.2.2.1 hB _ _ _))
    case oracleAmm =>
      exact go hAdm.2.2.2 rfl hRun
        (coreRely_of_external hAdm.1 (oracleAmm_external hAdm.2.1 hAdm.2.2.1 hB _ _ _))
    all_goals exact go hAdm.2 rfl hRun hAdm.1
  frame {c ms sg ix hCpi linked t} _ _ _ k hClean := by
    simp only [Chain.acctOrEmpty, commitTx_not_writable_eq c ms sg t ((Bool.not_eq_true _).mp hClean)]
/-- Unified `OpContract` family over all eight compiled programs. -/
def progContract (w : TypedWorld) (extId : Prog → Pubkey) (p : Prog) (op : UInt8) :
    OpContract (progIdOf w extId p) p.dispatch op :=
  match p with | .core => coreOpContract w op | _ => nonCoreContract w extId _ op
private theorem starToMulti {rules₀ auth₀ cap : Nat} {a b : W} (h : LeanSVM.Verify.Star (stepOf cap 0) a b) :
    LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) a b :=
  match h with | .refl _ => .refl a | .snoc h' st => .snoc (starToMulti h') (.step 0 st)
private theorem multiProg_sim (w : TypedWorld) (extId : Prog → Pubkey) (rules₀ auth₀ cap : Nat) (p : Prog)
    (x : Chain) (ms : List TxAccMeta) (sg : List Pubkey) (ix : ByteArray) (hCpi : VerifyCpiHandler)
    (linked : List (List UInt8)) (y : Chain) (a : W) (adm : progAdm w extId p x ms sg ix hCpi linked)
    (rel : Percolator6ChainRel w x a) (sp : (progContract w extId p (byteArrayRead ix 0)).Spec x ms sg ix hCpi linked y)
    (_ : ∀ k, ¬ (progContract w extId p (byteArrayRead ix 0)).Foot ms k → y.acctOrEmpty k = x.acctOrEmpty k) :
    ∃ a', Percolator6ChainRel w y a' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) a a' := by
  cases p
  case core =>
    obtain ⟨a', rel', seg⟩ := core_committed_sim w cap x ms sg ix hCpi linked y a adm rel sp
    exact ⟨a', rel', starToMulti seg⟩
  all_goals
    obtain ⟨hSl, hRely⟩ := sp (by decide) adm
    exact ⟨a, rely_preserves_rel rel hSl hRely, .refl a⟩
/-- Multi-program trace refinement via `OpContractAuto.multiProg_refines_star` (ZERO `coreRebalance`). -/
theorem percolator6_multiProg_refines_star (w : TypedWorld) (extId : Prog → Pubkey) {rules₀ auth₀ cap : Nat}
    {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)) c c')
    (hR : Percolator6ChainRel w c s) :
    ∃ s', Percolator6ChainRel w c' s' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) s s' :=
  OpContractAuto.multiProg_refines_star (progContract w extId) (multiProg_sim w extId rules₀ auth₀ cap) tr hR
/-- Multi-program `GlobalSafe` preservation via `OpContractAuto.multiProg_preserves_inv` (ZERO `coreRebalance`). -/
theorem percolator6_multiProg_preserves_inv (w : TypedWorld) (extId : Prog → Pubkey) {rules₀ auth₀ cap : Nat}
    {c c' : Chain} {s : W}
    (tr : LeanSVM.Verify.Star (MultiProgTxStep (progIdOf w extId) Prog.dispatch (progAdm w extId)) c c')
    (hR : Percolator6ChainRel w c s) (hSafe : GlobalSafe rules₀ auth₀ cap s) :
    ∃ s', Percolator6ChainRel w c' s' ∧ GlobalSafe rules₀ auth₀ cap s' ∧
      LeanSVM.Verify.Star (AbstractRelyGuarantee.MultiModuleStep (percolator6 rules₀ auth₀ cap)) s s' :=
  OpContractAuto.multiProg_preserves_inv (progContract w extId) (multiProg_sim w extId rules₀ auth₀ cap)
    (fun a _ hI ⟨j, st⟩ => globalSafe_iff.mpr (AbstractRelyGuarantee.rg_n_compose (percolator6 rules₀ auth₀ cap)
      (percolator6_pairwise_compatible rules₀ auth₀ cap) (globalSafe_iff.mp hI) (.step (.refl a) (.step j st))))
    tr hR hSafe

/-! ## 4. Non-vacuity witness: real non-stutter Core step + LimitMatcher step -/
private abbrev wDex : Pubkey := concreteTypedWorld.dexKey
private abbrev wVault : Pubkey := concreteTypedWorld.vaultKey
private def witMetas := withdrawMetas wDex ⟨9, 9, 9, 9⟩ ⟨7, 7, 7, 7⟩ ⟨8, 8, 8, 8⟩ ⟨6, 6, 6, 6⟩ wVault
private def witIx : ByteArray := ⟨#[7, 40, 0, 0, 0, 0, 0, 0, 0]⟩
private def witS₀ : W :=
  ⟨100, 100, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 1000, 500, 0, 10, 0, 1000⟩
private def witC₁ :=
  executeChainTxnWithCpi wChain concreteTypedWorld.progId Prog.core.dispatch witMetas [⟨7, 7, 7, 7⟩] witIx
    defaultCpiHandler
private def witC₂ :=
  executeChainTxnWithCpi witC₁ ⟨1, 0, 0, 0⟩ Prog.limitMatcher.dispatch [] [] ByteArray.empty defaultCpiHandler
private theorem witChain_inv : concreteTypedWorld.Inv wChain := by
  have hAccts : ∀ {k a}, wChain.accts k = some a →
      a.data.size ≠ Market.size.toNat ∧ (a.data.size = portfolioLayout.totalSize.toNat → PflMmExact a) := fun h => by
    unfold wChain WitnessAuto.mkChain at h
    rcases by simpa only [List.mem_cons, List.not_mem_nil, or_false] using List.mem_of_find?_eq_some h with
      rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨by decide +kernel, fun hsz => absurd hsz (by decide +kernel)⟩
      | exact ⟨by decide +kernel, fun _ => (by decide +kernel : (pflOf _).totalLockedMm.toNat = legSum Leg.lockedMm _)⟩
  refine ⟨wChain.acctOrEmpty wDex, wChain.acctOrEmpty wVault, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, ?_, rfl, ⟨rfl, by decide +kernel, by decide +kernel⟩, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, fun _ _ h hm _ => absurd hm.2.1 (hAccts h).1,
    fun _ _ h hp _ => (hAccts h).2 hp.2.1⟩
  unfold DexBucketsConserved
  decide +kernel
/-- Real compiled `Core.dispatch` Op 7 (`WithdrawCollateral 40`) on `wChain` (`coreVault` & `userCash` `100 → 60`,
    exact `CoreStep.userWithdraw 40`) followed by `LimitMatcher`. -/
theorem compiled_6prog_refinement_witness :
    ∃ s₁ sₙ : W, CoreStep witS₀ s₁ ∧ s₁ ≠ witS₀ ∧ s₁.coreVault = 60 ∧ s₁.userCash = 60 ∧
      Percolator6ChainRel concreteTypedWorld witC₂ sₙ ∧ GlobalSafe 7 9 2000 sₙ ∧
      bucketSum sₙ = sₙ.coreVault ∧ sₙ.coreVault = 60 ∧ sₙ.userCash = 60 ∧
      sₙ.coreVault ≤ concreteTypedWorld.splBal witC₂ := by
  let S : ConstructiveChainAuto.LocalTxSetup wChain witMetas [⟨7, 7, 7, 7⟩] witIx
      concreteTypedWorld.progId := ⟨by decide +kernel, by decide, by decide, by decide +kernel⟩
  have hR₀ : Percolator6ChainRel concreteTypedWorld wChain witS₀ := ⟨witChain_inv, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩
  have hNe : (⟨7, 7, 7, 7⟩ : Pubkey) ≠ wVault := by decide
  have hPol := defaultCpiHandler_satisfies_cpiPolicyAgave concreteTypedWorld.progId
  have h22 := defaultCpiHandler_token2022NoOwnerEscalation concreteTypedWorld.progId
  have hSig : ExtendedSignerOk concreteTypedWorld.isOffCurve concreteTypedWorld.allowedSigners
      concreteTypedWorld.allowedInboundPdas [⟨7, 7, 7, 7⟩] := fun k hk =>
    (List.mem_singleton.mp hk) ▸ (Classical.em _).elim (fun hO => Or.inr ⟨hNe, hO⟩) (fun hO => Or.inl ⟨hNe, hO⟩)
  have hScp : concreteTypedWorld.TxVaultScope wChain witMetas [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler :=
    fun _ _ _ _ => concreteTypedWorld_vaultSeedScope rfl
  have hStep₁ : CompiledPercolator6Step concreteTypedWorld .core wChain witC₁ :=
    .core wChain witMetas [⟨7, 7, 7, 7⟩] witIx defaultCpiHandler S.bounds hPol h22 hSig hScp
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
  obtain ⟨s₁, hR₁, hOp₁⟩ := core_compiled_refines_opStep concreteTypedWorld S.bounds hPol h22 hSig hScp hR₀
  have hCoreOp : CoreOpStep concreteTypedWorld (byteArrayRead witIx 0) wChain witMetas [⟨7, 7, 7, 7⟩] witIx
      witS₀ s₁ :=
    hOp₁.resolve_left fun ⟨hEq, _⟩ => absurd (hEq ▸ hVb1 : (dexOf (wChain.acctOrEmpty wDex)).vaultBalance.toNat = 60)
      (by decide +kernel)
  obtain ⟨o, hCode, _, hBody⟩ := hCoreOp
  have hO7 : o = .withdrawCollateral := by
    cases o
    all_goals first | rfl | exact absurd hCode (by decide)
  subst hO7
  have hTrk : isTrackedDex concreteTypedWorld witMetas := by
    simp only [isTrackedDex]
    decide
  have hR₂ : Percolator6ChainRel concreteTypedWorld witC₂ s₁ := rely_preserves_rel hR₁ (executeChainTxnWithCpi_slot ..)
    (coreRely_of_external (by decide) (limitMatcher_external (by decide) (by decide) (nil_bounds witC₁) _ _ _))
  obtain ⟨_, hp, hl, hv, rfl⟩ := hBody.resolve_left fun ⟨nt, _⟩ => nt hTrk
  have hCore₁ : CoreStep witS₀ { witS₀ with coreVault := witS₀.coreVault - 40, userCash := witS₀.userCash - 40 } :=
    .userWithdraw 40 hp hl hv
  obtain ⟨sₙ, hRₙ, hSafeₙ, hSumₙ, hSplₙ⟩ := percolator6_compiled_trace_safe hR₀
    (⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩ : GlobalSafe 7 9 2000 witS₀)
    (.step (.step (.refl wChain) ⟨.core, hStep₁⟩) ⟨.limitMatcher, hStep₂⟩)
  exact ⟨_, sₙ, hCore₁, @percolator6_no_identity_step 2000 0 witS₀ _ hCore₁, rfl, rfl, hRₙ, hSafeₙ, hSumₙ,
    hRₙ.coreVaultEq.trans (hR₂.coreVaultEq.symm.trans (hR₁.coreVaultEq.trans hVb1)),
    hRₙ.userCashEq.trans (hR₂.userCashEq.symm.trans (hR₁.userCashEq.trans hTc1)), hSplₙ⟩
end Percolator.Verify.Promise6ProgCompiledRefinement
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.Promise6ProgCompiledRefinement."
