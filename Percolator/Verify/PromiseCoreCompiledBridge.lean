/-
  Percolator.Verify.PromiseCoreCompiledBridge
  Compiled Handler Grounding Bridge: `Compiled Core handlers ⊑ AbstractWorld`.

  What is PROVED here, with no extra assumptions:
  * §1 `AbsRel` is total and functional, so every `AccountDb` has exactly one typed `AbstractWorld`.
  * §2 Any concrete step relation refines its canonical abstract image, hence `sim_lifts_inv`
    transports every image-preserved abstract invariant along every compiled trace.
  * §4 User-level summaries of the compiled LeanSVM handler specs (init, deposit, withdraw, oracle,
    trade, liquidate, Token-2022 guards), each derived from the real spec under its real hypotheses.
  * §5 A concrete `AccountDb` whose abstract world really contains a typed DEX record.

  What is ASSUMED (and named as a hypothesis wherever it is used):
  * §3 `WaveHandlers tw`, the per-handler preservation interface of `TypedChainComposition`. It is
    discharged by the wire layer outside this file. Given it, compiled multi-transaction traces keep
    the abstract solvency invariant `AbsSolvent`.
-/
import Percolator.Verify.AbstractWorld
import Percolator.Verify.AbstractSimpleSpecs
import Percolator.Verify.AbstractVaultSpecsCollateral
import Percolator.Verify.AbstractTradeAndLiqSpecs
import Percolator.Verify.AbstractKernelSpecs
import Percolator.Verify.TypedChainComposition
import LeanSVM.Verify.Hygiene

namespace Percolator.Verify.PromiseCoreCompiledBridge

open LeanSVM LeanSVM.Verify Percolator Percolator.TypedAccounts
open Percolator.Verify.AbstractWorld Percolator.Verify.TypedChainComposition
open Percolator.Verify.TypedToken2022Guard
open Percolator.Core.SimpleOps Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractSimpleSpecs Percolator.Verify.AbstractVaultSpecs
open Percolator.Verify.AbstractTradeAndLiqSpecs

/-! ## 1. `AbsRel` totality and uniqueness -/

/-- Every concrete `AccountDb` is related to exactly one `AbstractWorld`, namely `abstractOf`. -/
theorem absRel_total_unique (progId : Pubkey) (c : AccountDb) :
    ∃ w, AbsRel progId c w ∧ w = abstractOf progId c ∧ ∀ w', AbsRel progId c w' → w' = w :=
  ⟨abstractOf progId c, absRel_abstractOf progId c, rfl, fun _ h => h.unique (absRel_abstractOf progId c)⟩

/-! ## 2. Generic refinement: any compiled step relation refines its abstract image -/

/-- Canonical abstract image of a concrete step: `w` steps to `w'` when some related concrete
    states take a `CStep`. -/
def ImageStep {α β : Type} (R : α → β → Prop) (CStep : α → α → Prop) (w w' : β) : Prop :=
  ∃ c c', R c w ∧ R c' w' ∧ CStep c c'

/-- Forward simulation for ANY step relation over `AccountDb` (uses only `AbsRel` totality). -/
theorem absRel_refines_image (progId : Pubkey) (CStep : AccountDb → AccountDb → Prop) :
    RefinesStep (AbsRel progId) CStep (ImageStep (AbsRel progId) CStep) :=
  fun c c' _ hR hStep =>
    ⟨abstractOf progId c', absRel_abstractOf progId c', c, c', hR, absRel_abstractOf progId c', hStep⟩

/-- `sim_lifts_inv` for any verified step relation: an abstract invariant preserved by the image
    step holds on the abstract world of every state reached by a compiled trace. -/
theorem compiled_trace_lifts_inv {progId : Pubkey} {CStep : AccountDb → AccountDb → Prop}
    {I : AbstractWorld → Prop}
    (hPres : ∀ w w', I w → ImageStep (AbsRel progId) CStep w w' → I w')
    {c₀ cₙ : AccountDb} (hI₀ : I (abstractOf progId c₀)) (hTr : AbstractTrace CStep c₀ cₙ) :
    I (abstractOf progId cₙ) := by
  obtain ⟨wₙ, hRₙ, hIₙ⟩ :=
    sim_lifts_inv (absRel_refines_image progId CStep) hPres (absRel_abstractOf progId c₀) hI₀ hTr
  exact (absRel_abstractOf progId cₙ).unique hRₙ ▸ hIₙ

/-! ## 3. The verified Core step relation and abstract solvency -/

/-- One verified Core chain step (tick, external program, failed or live handler) taken from a
    state satisfying the canonical global invariant. -/
def CoreStep (tw : TypedWorld) (c c' : AccountDb) : Prop :=
  tw.Inv c ∧ ∃ k, TypedChainStep tw k c c'

/-- Abstract solvency: the typed DEX record conserves its five buckets, points at the world's
    vault, and the vault token balance backs the recorded `vaultBalance`. -/
def AbsSolvent (tw : TypedWorld) (w : AbstractWorld) : Prop :=
  ∃ d bal, w.dex tw.dexKey = some d ∧ DexBucketsConserved d ∧ d.vaultPda = tw.vaultKey ∧
    w.splBalances tw.vaultKey = some bal ∧ d.vaultBalance.toNat ≤ bal

/-- The concrete global invariant implies abstract solvency of any related abstract world. -/
theorem absSolvent_of_inv {tw : TypedWorld} {c : AccountDb} {w : AbstractWorld}
    (hInv : tw.Inv c) (hR : AbsRel tw.progId c w) : AbsSolvent tw w := by
  obtain ⟨dA, vA, hD, hIsD, hVp, hBk, hV, hInit, _, _, _, hBack, _, _⟩ := hInv
  exact ⟨dexOf dA, vA.splAmount.toNat, (hR.dexRel _ _).mpr ⟨dA, hD, hIsD, rfl⟩, hBk, hVp,
    (hR.splRel _ _).mpr ⟨vA, hV, hInit, rfl⟩, hBack⟩

/-- A labelled compiled trace from an invariant state is a trace of guarded `CoreStep`s. -/
theorem coreTrace_of_typedChainTrace {tw : TypedWorld} (H : WaveHandlers tw) {log : List StepRec}
    {c₀ cₙ : AccountDb} (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) :
    AbstractTrace (CoreStep tw) c₀ cₙ := by
  induction tr with
  | refl => exact .refl _
  | step tr h ih => exact .step (ih h₀) ⟨(typedChainTrace_preserves_globalInv H tr h₀).1, _, h⟩

/-- Every `CoreStep` image preserves `AbsSolvent` (given the handler interface `WaveHandlers`). -/
theorem coreStep_image_preserves_solvency {tw : TypedWorld} (H : WaveHandlers tw)
    {w w' : AbstractWorld} (hImg : ImageStep (AbsRel tw.progId) (CoreStep tw) w w') : AbsSolvent tw w' := by
  obtain ⟨c, c', _, hR', hInv, k, hStep⟩ := hImg
  exact absSolvent_of_inv (hStep.facts H hInv).1 hR'

/-- **Compiled-to-abstract solvency.** Across any labelled trace of compiled Core transactions,
    external programs and clock ticks, the abstract world of the final `AccountDb` stays solvent.
    `WaveHandlers tw` is the per-handler preservation hypothesis (discharged by the wire layer). -/
theorem compiled_trace_abstract_solvency {tw : TypedWorld} (H : WaveHandlers tw) {log : List StepRec}
    {c₀ cₙ : AccountDb} (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) :
    AbsRel tw.progId cₙ (abstractOf tw.progId cₙ) ∧ AbsSolvent tw (abstractOf tw.progId cₙ) :=
  ⟨absRel_abstractOf _ _, compiled_trace_lifts_inv (fun _ _ _ h => coreStep_image_preserves_solvency H h)
    (absSolvent_of_inv h₀ (absRel_abstractOf _ _)) (coreTrace_of_typedChainTrace H tr h₀)⟩

/-! ## 4. User-level summaries of the compiled handler specs -/

section Simple
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {p : Pubkey}
  {t : SvmState} (bounds : AgaveTxBounds c metas signers ix)
include bounds

/-- Op 0 `handleInitDex`: the admin signed, and the genesis DEX record is tagged and conserved. -/
theorem initDex_summary (run : handleInitDex ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ b : Lifecycle.InitDexAccs.Bundle c metas signers ix p, b.adminKey ∈ signers ∧
      (Dex.read t b.dexData).magic = MAGIC_DEX ∧ Conserved (Dex.read t b.dexData) := by
  obtain ⟨b, sig, _, _, _, _, _, record, cons⟩ := handleInitDex_spec bounds run
  exact ⟨b, sig, by rw [record], cons⟩

/-- Op 4 `handleUpdateOracle`: only the market's stored oracle authority, as a signer, can move
    the mark of an ACTIVE market, and only at a strictly newer slot. -/
theorem updateOracle_summary (run : handleUpdateOracle ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () t) :
    ∃ (b : Lifecycle.UpdateOracleAccs.Bundle c metas signers ix p) (old : ChainAcct),
      c.accts b.mktKey = some old ∧ (Market.readBytes old.data).oracleAuth = b.oracleAuthKey ∧
      b.oracleAuthKey ∈ signers ∧ (Market.readBytes old.data).status = STATUS_ACTIVE ∧
      (Market.readBytes old.data).lastOracleSlot < c.slot := by
  obtain ⟨b, old, hOld, hAuth, hSig, hAct, hSlot, _⟩ := handleUpdateOracle_spec bounds run
  exact ⟨b, old, hOld, hAuth, hSig, hAct, hSlot⟩

/-- Op 10 `handleTrade`: both portfolio owners signed and the two portfolios are distinct. -/
theorem trade_summary {post : SvmState}
    (run : handleTrade ACC_MEM_LO (serializeTx c metas signers ix p) = .ok () post) :
    ∃ b : Core.TradeAndLiqOps.TradePrefixAccs.Bundle c metas signers ix p, b.ownerLKey ∈ signers ∧
      b.ownerSKey ∈ signers ∧ b.pflLKey ≠ b.pflSKey := by
  obtain ⟨b, hL, hS, _, hNe⟩ := handleTrade_spec bounds run
  exact ⟨b, hL, hS, hNe⟩
end Simple

section Vault
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {pid : Pubkey}
  {hCpi : VerifyCpiHandler} {post : SvmState} (hB : AgaveTxBounds c metas signers ix)
  (hPol : CpiPolicyAgave pid hCpi) (hNe22 : pid ≠ splToken2022ProgId)
include hB hPol hNe22

/-- Op 6 `handleDepositCollateral`: the authority in slot 2 signed, the amount is positive and the
    credited portfolio is bound to the DEX in slot 0. -/
theorem depositCollateral_summary
    (run : handleDepositCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, b.key 2 ∈ signers ∧ 0 < byteArrayReadU64 ix 1 ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).dex = b.key 0 := by
  obtain ⟨b, auth, pos, link, _⟩ := handleDepositCollateral_spec hB hPol hNe22 run
  exact ⟨b, auth.signer, pos, link⟩

/-- Op 7 `handleWithdrawCollateral`: the portfolio OWNER (slot 2) signed, the amount fits in free
    capital, and initial margin is still covered after the debit. -/
theorem withdrawCollateral_summary
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTxWithCpi c metas signers ix pid hCpi) = .ok () post) :
    ∃ b : TxSlotBundle c metas signers ix pid 7, b.key 2 ∈ signers ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).owner = b.key 2 ∧
      byteArrayReadU64 ix 1 ≤ (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital ∧
      (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalIm.toNat ≤
        (PortfolioHeader.read b.sPre (b.dataPtr 1)).capital.toNat - (byteArrayReadU64 ix 1).toNat +
          (PortfolioHeader.read b.sPre (b.dataPtr 1)).totalLockedMm.toNat := by
  obtain ⟨b, auth, _, owner, _, funded, margin, _⟩ := handleWithdrawCollateral_spec hB hPol hNe22 run
  exact ⟨b, auth.signer, owner, funded, margin⟩
end Vault

/-- Op 12 `handleLiquidate`: before any fee or takeover, every active non-flat leg of the victim was
    refreshed at the current slot, and the fee is capped by the victim's own capital plus the
    liquidated leg's lock (`liquidationFee`), never another leg's margin. -/
theorem liquidate_summary {input : Ptr} {s post : SvmState} (run : handleLiquidate input s = .ok () post) :
    ∃ (victim : AccountView) (context slot : UInt64) (beforeFresh afterFresh : SvmState),
      Percolator.Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr victim) context slot 0 false
        beforeFresh = .ok () afterFresh ∧
      (portfolioLayout.frame (AccountView.dataPtr victim) → MathSpecs.StackRoom beforeFresh 192 →
        ∀ j : UInt64, j.toNat < 8 → (legAt beforeFresh (AccountView.dataPtr victim) j).active ≠ 0 →
          (legAt beforeFresh (AccountView.dataPtr victim) j).side ≠ SIDE_FLAT →
          (legAt beforeFresh (AccountView.dataPtr victim) j).lastRefreshSlot = slot) ∧
      ∃ (i : UInt64) (settled : SvmState) (maxFee fee : UInt64), fee.toNat = liquidationFee maxFee.toNat
        (PortfolioHeader.read settled (AccountView.dataPtr victim)).capital.toNat
        (legAt settled (AccountView.dataPtr victim) i).lockedMm.toNat := by
  obtain ⟨_, _, victim, _, _, _, _, _, _, _, slot, context, beforeFresh, afterFresh, _, hLoop, hFresh,
    i, settled, maxFee, fee, hFee, _⟩ := handleLiquidate_spec run
  exact ⟨victim, context, slot, beforeFresh, afterFresh, hLoop, hFresh, i, settled, maxFee, fee, hFee⟩

/-! ### Token-2022 guards -/

/-- `handleInitDex` rejects every mint carrying an accounting- or ABI-breaking Token-2022 extension
    (transfer fee, transfer hook, pausable, confidential transfer, mint close authority, ...). -/
theorem initDex_rejects_token2022_accounting_extensions :
    type_of% @handleInitDex_rejects_accounting_extensions := @handleInitDex_rejects_accounting_extensions

/-- Freeze guard: without the `allowFreeze` opt-in, the collateral-mint check run by `handleInitDex`
    accepts only a mint whose freeze-authority option tag (bytes 46..50) is `None`. -/
theorem collateral_mint_freeze_guard {mint tokProg : AccountView} {decimals : UInt8}
    {e₁ e₂ e₃ e₄ : UInt64} {s s' : SvmState}
    (run : Token2022.requireCollateralMint mint tokProg decimals false e₁ e₂ e₃ e₄ s = .ok () s') :
    s.readU32 (AccountView.dataPtr mint + 46) = 0 :=
  (Token2022Specs.requireCollateralMint_ok_iff.mp run).2.2.2.2.1 rfl

/-- The default CPI handler never lets a Token-2022 invocation escalate account ownership. -/
theorem default_cpi_no_token2022_owner_escalation (progId : Pubkey) :
    Token2022NoOwnerEscalation progId defaultCpiHandler := defaultCpiHandler_token2022NoOwnerEscalation progId

/-- Delegate guard: under the global invariant the vault token account is owned by the vault PDA
    itself and carries NO delegate, so no third party can move vault funds. -/
theorem vault_owned_by_pda_no_delegate {tw : TypedWorld} {c : AccountDb} (hInv : tw.Inv c) :
    ∃ vA, c.accts tw.vaultKey = some vA ∧ vA.splOwner = tw.vaultKey ∧ vA.splDelegateOpt = 0 := by
  obtain ⟨_, vA, _, _, _, _, hV, _, _, hOwn, hDel, _⟩ := hInv
  exact ⟨vA, hV, hOwn, hDel⟩

/-- The delegate guard survives every compiled trace (given the handler interface). -/
theorem compiled_trace_vault_no_delegate {tw : TypedWorld} (H : WaveHandlers tw) {log : List StepRec}
    {c₀ cₙ : AccountDb} (tr : TypedChainTrace tw log c₀ cₙ) (h₀ : tw.Inv c₀) :
    ∃ vA, cₙ.accts tw.vaultKey = some vA ∧ vA.splOwner = tw.vaultKey ∧ vA.splDelegateOpt = 0 :=
  vault_owned_by_pda_no_delegate (typedChainTrace_preserves_globalInv H tr h₀).1

/-! ## 5. Non-vacuous witness: a concrete `AccountDb` with a typed DEX record -/

/-- Concrete program id and DEX key of the witness. -/
def witnessProg : Pubkey := ⟨1, 2, 3, 4⟩
def witnessKey : Pubkey := ⟨5, 6, 7, 8⟩

/-- A 136-byte program-owned account whose first four bytes spell the DEX magic `PDEX`. -/
def witnessDexAcct : ChainAcct where
  key := witnessKey
  owner := witnessProg
  lamports := 1
  data := ⟨#[0x50, 0x44, 0x45, 0x58] ++ Array.replicate 132 0⟩

/-- The one-account database holding `witnessDexAcct`. -/
def witnessDb : AccountDb where
  accts := fun k => if k = witnessKey then some witnessDexAcct else none
  keysConsistent := fun k a h => by
    split at h
    · next hk => exact hk ▸ (Option.some.inj h) ▸ rfl
    · cases h

theorem witness_isDexAcct : IsDexAcct witnessProg witnessDexAcct :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- `AbsRel` is inhabited on a concrete database, and its abstract world is not empty: the DEX map
    returns the typed record read from the account bytes. -/
theorem absRel_witness :
    AbsRel witnessProg witnessDb (abstractOf witnessProg witnessDb) ∧
    (abstractOf witnessProg witnessDb).dex witnessKey = some (dexOf witnessDexAcct) ∧
    (dexOf witnessDexAcct).magic = MAGIC_DEX :=
  ⟨absRel_abstractOf _ _, ((absRel_abstractOf _ _).dexRel _ _).mpr
    ⟨witnessDexAcct, by simp [witnessDb], witness_isDexAcct, rfl⟩, witness_isDexAcct.2.2⟩

end Percolator.Verify.PromiseCoreCompiledBridge

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.PromiseCoreCompiledBridge."
