import Percolator.Verify.TypedVaultLpHistory
import Percolator.Verify.TypedVaultLpWdAuthGate
import Percolator.Verify.TypedVaultLpTakeoverAuth

/-!
Formal atomic-CPI refinement theorems for linked `PercolatorVault` + `Core` transitions
(Issues #131, #150, Astra 6.3 P1 #1 & P1 #2):
1. `withdraw_zero_payout_atomic_eq`: for `payout = 0`, `hwCpi` executes zero CPIs, so atomic
   linked-CPI execution and `deferredCoreCpiHandler` produce identical `commitTx` states.
2. `withdraw_positive_atomic_post_gate_refinement`: genuine linked execution of
   `PercolatorVault.handleWithdrawVault` (`pvWithdrawPreCpi` + `hwCpi`) under
   `calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler` — derives the
   committed post-debit exit IM cap `(pflOf postPfl).totalIm = 0 ∨ totalIm ≤ eq / 5` directly
   from compiled `pvRequireExitGate` after real linked Core Op 7 debit (ZERO `deferredCoreCpiHandler`,
   ZERO assumed `hPostExit`), together with exact pro-rata share burn and `NavPerShareNonDecreasing`.
3. `takeover_atomic_post_gate_refinement`: genuine linked execution of compiled
   `PercolatorVault.handleVaultTakeoverLiquidate` (Op 4) under
   `calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler` — covers BOTH
   Core Op 12 liquidation CPI AND the conditional second Core Op 6 `depositCollateral` keeper-fee
   sweep (`if postFee > preFee`) with exact `lpPfl.capital` credit (`capPostLiq + feeGain`), and
   derives BOTH compiled post-Op-12 `pvCheckTakeoverFee` (`preFee ≤ postFee`, `need ≤ postFee - preFee`)
   AND the committed 10% IM entry cap `(pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10`
   with ZERO assumed `hPostTakeoverGates`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpAtomicRefinement

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpWithdrawLink Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpStepProof
open Percolator.Verify.TypedVaultLpStepProof2 Percolator.Verify.TypedVaultLpHistory
open Percolator.Verify.TypedVaultLpWdAuthGate Percolator.Verify.TypedVaultLpTakeoverAuth
open Percolator.Verify.TypedVaultAmmRewards

private theorem commitAcctsGo_with_cpi (allMetas : List TxAccMeta)
    (allSpecs : List SerializedAccSpec) (sPost : SvmState)
    (hLinked : VerifyCpiHandler) (linked : List (List UInt8)) :
    ∀ (idx : Nat) (ms : List TxAccMeta) (ss : List SerializedAccSpec)
      (acc : Pubkey → Option ChainAcct),
      commitAcctsGo allMetas allSpecs
        { sPost with cpiHandler := hLinked, linkedCalleeProgs := linked } idx ms ss acc =
        commitAcctsGo allMetas allSpecs sPost idx ms ss acc := by
  intro idx ms
  induction ms generalizing idx with
  | nil =>
    intro ss acc
    rfl
  | cons m ms' ih =>
    intro ss acc
    rcases ss with _ | ⟨sSpec, ss'⟩
    · rfl
    · unfold commitAcctsGo
      exact ih (idx + 1) ss' _

/-- When the committed post-Op-7 portfolio has `totalIm = 0` and non-wrapping realized equity,
compiled `pvRequireExitGate` succeeds on `post` for every `TxSlotBundle ... 7`. -/
theorem withdrawCollateral_postExitGate_of_zero_im {w : TypedWorld} {c : AccountDb}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {pKey : Pubkey} {post : SvmState} {after : ChainAcct} {payout : UInt64}
    (bounds : AgaveTxBounds c metas signers ix)
    (run : handleWithdrawCollateral ACC_MEM_LO (serializeTx c metas signers ix w.progId) = .ok () post)
    (hHit : ∀ b : TxSlotBundle c metas signers ix w.progId 7, pKey = b.key 1)
    (hAfter : (commitTx c metas signers post).accts pKey = some after)
    (hIm0 : (pflOf after).totalIm = 0)
    (hNoWrap : (pflOf after).capital.toNat + (pflOf after).totalLockedMm.toNat < 2 ^ 64) :
    ∀ b : TxSlotBundle c metas signers ix w.progId 7,
      pvRequireExitGate (b.dataPtr 1) payout post = .ok () post := by
  obtain ⟨b0, hRd⟩ := withdrawCollateral_post_read_eq bounds run hHit hAfter
  intro b
  have hDpEq : b.dataPtr 1 = b0.dataPtr 1 := rfl
  rw [hDpEq]
  have hCap : post.readU64 (b0.dataPtr 1 + PflOff.capital) = (pflOf after).capital :=
    congrArg PortfolioHeader.capital hRd
  have hLock : post.readU64 (b0.dataPtr 1 + PflOff.totalLockedMm) = (pflOf after).totalLockedMm :=
    congrArg PortfolioHeader.totalLockedMm hRd
  have hIm : post.readU64 (b0.dataPtr 1 + PflOff.totalIm) = (pflOf after).totalIm :=
    congrArg PortfolioHeader.totalIm hRd
  unfold pvRequireExitGate loadU64 rawLoadU64 checkedAdd64 SolanaM.require
  simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, hCap, hLock, hIm, hIm0]
  have hLe : (pflOf after).capital ≤ (pflOf after).capital + (pflOf after).totalLockedMm := by
    rw [UInt64.le_iff_toNat_le, MathAuto.toNat_add_eq hNoWrap]
    omega
  simp only [hLe, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_or, Bool.or_true, SolanaM.pure]

/-- Zero-payout `hwCpi` executes zero CPIs: replacing `cpiHandler` and `linkedCalleeProgs` with
ANY atomic linked-CPI configuration leaves both the post-state memory and `commitTx` identical. -/
theorem withdraw_zero_payout_atomic_eq {a : AbstractVaultWithdrawExists.Accs} {mk nm : UInt64}
    {uB2 tPv : SvmState} (hLinked : VerifyCpiHandler) (linked : List (List UInt8))
    (hRun : AbstractVaultWithdrawExists.hwCpi a 0 mk nm uB2 = .ok () tPv) :
    AbstractVaultWithdrawExists.hwCpi a 0 mk nm
      { uB2 with cpiHandler := hLinked, linkedCalleeProgs := linked } =
        .ok () { tPv with cpiHandler := hLinked, linkedCalleeProgs := linked } ∧
    ∀ c metas signers,
      commitTx c metas signers { tPv with cpiHandler := hLinked, linkedCalleeProgs := linked } =
        commitTx c metas signers tPv := by
  unfold AbstractVaultWithdrawExists.hwCpi AbstractVaultWithdrawExists.hwGate pvRequireExitGate at hRun ⊢
  simp only [show ¬ ((0 : UInt64) > 0) from by decide, ↓reduceIte] at hRun ⊢
  svm_symexec hRun
  subst hpost
  refine ⟨?_, fun c metas signers => ?_⟩
  · unfold loadU64 rawLoadU64 checkedAdd64 SolanaM.require
    simp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure, SvmState.readU64, SvmState.readU32]
    have hLe : tPv.readU64 (a.vaultPfl.dataPtr + PflOff.capital) ≤
        tPv.readU64 (a.vaultPfl.dataPtr + PflOff.capital) +
          tPv.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm) := by
      rw [UInt64.le_iff_toNat_le, MathAuto.toNat_add_eq hadd]
      omega
    simp only [SvmState.readU64, SvmState.readU32] at hLe
    simp only [hLe, decide_true, ↓reduceIte, beq_self_eq_true, Bool.true_or, SolanaM.pure]
  · unfold commitTx
    dsimp only
    congr 1
    exact commitAcctsGo_with_cpi metas (txAccSpecs c metas signers) tPv hLinked linked
      0 metas (txAccSpecs c metas signers) c.accts

/-- Authentic linked-CPI refinement theorem for positive-payout `handleWithdrawVault`:
runs `pvWithdrawPreCpi` + `hwCpi` directly under
`calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler` (genuine linked
Core Op 7 withdraw CPI + compiled post-CPI `pvRequireExitGate`), deriving the committed
post-debit exit IM cap `(pflOf postPfl).totalIm = 0 ∨ totalIm ≤ eq / 5`, exact realized-equity
debit, exact share burn, `NavPerShareNonDecreasing`, and `VaultLiveAt` with ZERO
`deferredCoreCpiHandler` and ZERO assumed `hPostExit`. -/
theorem withdraw_positive_atomic_post_gate_refinement {cfg : VaultLpConfig}
    {c : AccountDb} {prePfl : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : AbstractVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 post : SvmState}
    (bounds : AgaveTxBounds c pvMetas pvSigners pvIx)
    (hK0 : (pvMetas[0]?).map TxAccMeta.key = some cfg.vaultKey)
    (hK5 : (pvMetas[5]?).map TxAccMeta.key = some cfg.lpPflKey)
    (hK10 : (pvMetas[10]?).map TxAccMeta.key = some cfg.w.progId)
    (hWr5 : ∀ m5, pvMetas[5]? = some m5 → m5.isWritable = true)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hRoom : 1265 ≤ uB2.stackSp.toNat)
    (hFit : 11 + nm.toNat ≤ pvMetas.length) (hNmLe : nm.toNat ≤ 8)
    (hTrailNd : ∀ j : Fin pvMetas.length, 11 ≤ j.val → j.val < 11 + nm.toNat →
      ((txAccSpecs c pvMetas pvSigners)[j.val]'(by
        rw [txAccSpecs_length]
        exact j.isLt)).isDup = false)
    (hTrailMk : 0 < nm → mk = accPtr ACC_MEM_LO (txAccSpecs c pvMetas pvSigners) 11)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (LinkedCpiAuto.serializeTxWithLinkedCpi c pvMetas pvSigners pvIx cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler)
        [pubkeyToBytes cfg.w.progId]) =
        .ok (a, payout, mk, nm) uB2)
    (hCpiRun : AbstractVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () post)
    (hPPos : 0 < payout.toNat) :
    let c' := commitTx c pvMetas pvSigners post
    ∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = VaultRealizedEquity prePfl - payout.toNat ∧
      vaultTotalShares c' cfg.vaultKey =
        vaultTotalShares c cfg.vaultKey - (byteArrayReadU64 pvIx 1).toNat ∧
      ((pflOf postPfl).totalIm = 0 ∨ (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5) ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
        (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) ∧
      VaultLiveAt cfg.vaultProgId cfg.vaultKey c' := by
  have hPflMeta : prePfl.owner = cfg.w.progId ∧ prePfl.data.size = PflOff.size.toNat ∧
      byteArrayReadU32 prePfl.data 0 = MAGIC_PORTFOLIO := by
    obtain ⟨pa, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact ⟨live.1, live.2.1, live.2.2⟩
  obtain ⟨postPfl, hLk, _, hEq, _, _, _, _, _, hTot, hGate, hNav, hLive'⟩ :=
    withdraw_authentic_pos_post_gate bounds hK0 hK5 hK10 hWr5 hLive hPflLk
      hPflMeta.1 hPflMeta.2.1 hPflMeta.2.2 hRoom hFit hNmLe hTrailNd hTrailMk hPre hCpiRun
  exact ⟨postPfl, hLk, hEq, hTot, hGate hPPos, hNav, hLive'⟩

/-- Authentic full-handler refinement theorem for `handleVaultTakeoverLiquidate` (Op 4):
runs compiled `PercolatorVault.handleVaultTakeoverLiquidate` under
`serializeTxWithLinkedCpi` registering Core (`cfg.w.progId` / `Core.dispatch`), deterministically
binding `mid`, `preFee`, `postFee`, `capPostLiq`, `feeGain` to the executed pre-CPI (`pre`, `sGap`,
`s0`) and post-Op-12 (`s1`) states, covering Core Op 12 liquidation CPI, compiled post-Op-12
`pvCheckTakeoverFee`, conditional Core Op 6 sweep with exact `lpPfl.capital` credit, and the
committed 10% IM entry cap with ZERO assumed `hPostTakeoverGates`. -/
theorem takeover_atomic_post_gate_refinement {cfg : VaultLpConfig}
    {c : AccountDb} {prePfl : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
    (hPvK9 : bPv.key 9 = cfg.lpPflKey)
    (hPvK11 : bPv.key 11 = cfg.w.progId)
    (hw9 : metaIsWritable pvMetas cfg.lpPflKey = true)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (LinkedCpiAuto.serializeTxWithLinkedCpi c pvMetas pvSigners pvIx cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler)
        [pubkeyToBytes cfg.w.progId]) =
        .ok () tPv) :
    let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
    let pre := LinkedCpiAuto.serializeTxWithLinkedCpi c pvMetas pvSigners pvIx cfg.vaultProgId
      hCpi [pubkeyToBytes cfg.w.progId]
    let mid := pre.readU64 (bPv.dataPtr 3 + MktOff.marketId)
    let preFee := pre.readU64 (bPv.dataPtr 5 + 64)
    let c' := commitTx c pvMetas pvSigners tPv
    ∃ (postPfl : ChainAcct) (accs qty count gap preRaw : UInt64) (trail : AccountView)
      (bump : UInt8) (sGap s0 s1 : SvmState),
      let postFee := s1.readU64 (bPv.dataPtr 5 + 64)
      let capPostLiq := s1.readU64 (bPv.dataPtr 9 + PflOff.capital)
      let feeGain := if postFee > preFee then postFee - preFee else 0
      c'.accts cfg.lpPflKey = some postPfl ∧
      pre.readU8 (bPv.dataPtr 1 + OracleAmmMatcher.AmmOff.paused) = 1 ∧
      readPubkey pre (AccountView.keyPtr (bPv.slotPtr 1)) =
        readPubkey pre (bPv.dataPtr 9 + PflOff.matcherCtx) ∧
      pvTakeoverSpotGap (bPv.dataPtr 1) (bPv.dataPtr 3) (bPv.slotPtr 12) mid pre = .ok gap sGap ∧
      pvLegRawByMid (bPv.dataPtr 4) mid 0 sGap = .ok preRaw sGap ∧
      MemStackOr pre s0 (fun _ => False) ∧
      cpiTakeoverLiquidateSigned (bPv.slotPtr 11) accs qty (AccountView.keyPtr (bPv.slotPtr 0))
        bump trail count s0 = .ok () s1 ∧
      preFee ≤ postFee ∧
      (∃ (postRaw need : UInt64) (sM : SvmState),
        pvLegRawByMid (bPv.dataPtr 4) mid 0 s1 = .ok postRaw s1 ∧
        postRaw ≤ preRaw ∧
        Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE s1 = .ok need sM ∧
        need ≤ postFee - preFee) ∧
      capPostLiq.toNat + feeGain.toNat < 2 ^ 64 ∧
      (pflOf postPfl).capital = capPostLiq + feeGain ∧
      (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10 := by
  have hPflMeta : prePfl.owner = cfg.w.progId ∧ prePfl.data.size = PflOff.size.toNat := by
    obtain ⟨pa, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact ⟨live.1, live.2.1⟩
  exact takeover_authentic_full_refinement bPv hPvK9 hPvK11 hw9 hPflLk hPflMeta.1 hPflMeta.2 pvRun

#print axioms withdrawCollateral_postExitGate_of_zero_im
#print axioms withdraw_zero_payout_atomic_eq
#print axioms withdraw_positive_atomic_post_gate_refinement
#print axioms takeover_atomic_post_gate_refinement

end Percolator.Verify.TypedVaultLpAtomicRefinement

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpAtomicRefinement."
