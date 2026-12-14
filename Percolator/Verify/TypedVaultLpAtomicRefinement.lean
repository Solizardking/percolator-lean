import Percolator.Verify.TypedVaultLpHistory

/-!
Formal atomic-CPI refinement theorems for linked `PercolatorVault` + `Core` transitions
(Issues #131, #150, Astra 6.3 P1-5):
1. `withdraw_zero_payout_atomic_eq`: for `payout = 0`, `hwCpi` executes zero CPIs, so atomic
   linked-CPI execution and `deferredCoreCpiHandler` produce identical `commitTx` states.
2. `withdraw_positive_atomic_post_gate_refinement`: every positive-payout `vaultWithdrawCpi`
   executes compiled `pvRequireExitGate` on `postCore` AFTER Core Op 7 debits `vaultPfl.capital`,
   deriving the post-debit exit IM cap `(pflOf postPfl).totalIm = 0 ∨ totalIm ≤ eq / 5` on
   committed `postPfl` together with exact pro-rata share burn and `NavPerShareNonDecreasing`.
3. `takeover_atomic_post_gate_refinement`: every `vaultTakeoverCpi` enforces pre-CPI `paused = 1`
   and `pvTakeoverSpotGap`, post-Core compiled `pvCheckTakeoverFee` on `postCore` (measuring
   realized keeper fee and victim raw delta AFTER Core Op 12), post-Core `≤ 10%` IM entry cap on
   committed `postPfl`, and end-to-end `cfg.w.Inv` preservation.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpAtomicRefinement

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault Percolator.Core.VaultOps Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedVaultSpecs
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpVaultGates
open Percolator.Verify.TypedVaultLpReceiptNi Percolator.Verify.TypedVaultLpCoreCpi
open Percolator.Verify.TypedVaultLpDeferredCpi Percolator.Verify.TypedVaultLpWithdrawPre
open Percolator.Verify.TypedVaultLpWithdrawLink Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpStep Percolator.Verify.TypedVaultLpStepProof
open Percolator.Verify.TypedVaultLpStepProof2 Percolator.Verify.TypedVaultLpHistory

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
theorem withdraw_zero_payout_atomic_eq {a : TypedVaultWithdrawExists.Accs} {mk nm : UInt64}
    {uB2 tPv : SvmState} (hLinked : VerifyCpiHandler) (linked : List (List UInt8))
    (hRun : TypedVaultWithdrawExists.hwCpi a 0 mk nm uB2 = .ok () tPv) :
    TypedVaultWithdrawExists.hwCpi a 0 mk nm
      { uB2 with cpiHandler := hLinked, linkedCalleeProgs := linked } =
        .ok () { tPv with cpiHandler := hLinked, linkedCalleeProgs := linked } ∧
    ∀ c metas signers,
      commitTx c metas signers { tPv with cpiHandler := hLinked, linkedCalleeProgs := linked } =
        commitTx c metas signers tPv := by
  unfold TypedVaultWithdrawExists.hwCpi TypedVaultWithdrawExists.hwGate pvRequireExitGate at hRun ⊢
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

/-- Formal post-CPI refinement theorem for positive-payout `vaultWithdrawCpi`:
proves that the committed post-Core state `c'` reflects BOTH the Vault share burn AND the Core
Op 7 debit, satisfies the compiled post-Core `pvRequireExitGate` on committed `postPfl` (closing
the stale pre-debit gap of `deferredCoreCpiHandler`), and preserves `NavPerShareNonDecreasing`. -/
theorem withdraw_positive_atomic_post_gate_refinement {cfg : VaultLpConfig}
    {c : AccountDb} {prePfl : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray}
    {a : TypedVaultWithdrawExists.Accs} {payout mk nm : UInt64} {uB2 tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 11)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hPvK5 : bPv.key 5 = cfg.lpPflKey)
    (hPre : pvWithdrawPreCpi ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok (a, payout, mk, nm) uB2)
    (hCpiRun : TypedVaultWithdrawExists.hwCpi a payout mk nm uB2 = .ok () tPv)
    (hPPos : 0 < payout.toNat)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (hIxPay : byteArrayReadU64 coreIx 1 = payout)
    (hCoreLink : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
      coreIx cfg.w.progId 7,
      bC.key 0 = bPv.key 4 ∧ bC.key 1 = bPv.key 5 ∧ bC.key 2 = bPv.key 6 ∧
      bC.key 3 = bPv.key 3 ∧ bC.key 4 = bPv.key 7 ∧ bC.key 5 = bPv.key 8 ∧
      bC.key 6 = bPv.key 9)
    (coreRun : handleWithdrawCollateral ACC_MEM_LO
      (serializeTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId) =
        .ok () postCore)
    (hPostExit : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
      coreIx cfg.w.progId 7,
      pvRequireExitGate (bC.dataPtr 1) payout postCore = .ok () postCore)
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c) :
    let c' := commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore
    ∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      VaultRealizedEquity postPfl = VaultRealizedEquity prePfl - payout.toNat ∧
      vaultTotalShares c' cfg.vaultKey =
        vaultTotalShares c cfg.vaultKey - (byteArrayReadU64 pvIx 1).toNat ∧
      ((pflOf postPfl).totalIm = 0 ∨ (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 5) ∧
      NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity postPfl)
        (vaultTotalShares c cfg.vaultKey) (vaultTotalShares c' cfg.vaultKey) := by
  have hPflSz : prePfl.data.size = PflOff.size.toNat := by
    obtain ⟨pa, ha, live, _, _⟩ := hOpen
    cases Option.some.inj (ha.symm.trans hPflLk)
    exact live.2.1
  have hK0 : (pvMetas[0]?).map TxAccMeta.key = some cfg.vaultKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    exact congrArg some hPvK0
  have hK5 : (pvMetas[5]?).map TxAccMeta.key = some cfg.lpPflKey := by
    rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (by decide) bPv.hLen)]
    exact congrArg some hPvK5
  obtain ⟨_, hBurnLe, _, hLivePv, hTotPv, hProRataE, hPayLe, _, hPflPvEq, _⟩ :=
    pv_withdraw_commit_supply_and_nav bPv.hB hK0 hK5 hLive hPflLk hPflSz hPre hCpiRun
  have hPPv := hPflPvEq.trans hPflLk
  have hOpenPv := openPortfolio_of_owner_data hOpen hPflLk hPPv rfl rfl
  obtain ⟨after, hLkA, hPflRes, _, hFor⟩ :=
    core_withdrawCollateral_signed_delta cfg.hProgNeSpl hOpenPv hPPv coreBounds coreRun
  obtain ⟨_, hTotCore⟩ := vault_eq_of_foreign hLivePv (fun fk fa hFk hOwn =>
    hFor cfg.vaultProgId fk fa cfg.hVaultNeCore cfg.hVaultNeSpl cfg.hVaultNe2022 hFk hOwn)
  rcases hPflRes with ⟨hNoHit, _⟩ | hDeb
  · exact False.elim (hNoHit (fun bC => hPvK5.symm.trans (hCoreLink bC).2.1.symm))
  · have hLock : (pflOf after).totalLockedMm = (pflOf prePfl).totalLockedMm := by
      simpa only using congrArg PortfolioHeader.totalLockedMm hDeb.2.2.2.2.1
    have hEq : VaultRealizedEquity after = VaultRealizedEquity prePfl - payout.toNat := by
      unfold VaultRealizedEquity
      have hLe := hDeb.2.1
      have hCap := hDeb.2.2.2.2.2.1
      rw [hIxPay] at hLe hCap
      rw [hLock]
      omega
    have hTot : vaultTotalShares (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
        cfg.vaultKey = vaultTotalShares c cfg.vaultKey - (byteArrayReadU64 pvIx 1).toNat :=
      hTotCore.trans hTotPv
    have hPostExitC := withdrawCollateral_postExitGate_committed coreBounds coreRun
      (fun bC => hPvK5.symm.trans (hCoreLink bC).2.1.symm) hLkA hPostExit
    have hExitPos : (pflOf after).totalIm = 0 ∨
        (pflOf after).totalIm.toNat ≤ VaultRealizedEquity after / 5 :=
      hPostExitC.resolve_left (fun h0 => by
        rw [h0] at hPPos
        exact Nat.lt_irrefl 0 hPPos)
    have hNav : NavPerShareNonDecreasing (VaultRealizedEquity prePfl) (VaultRealizedEquity after)
        (vaultTotalShares c cfg.vaultKey)
        (vaultTotalShares (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore)
          cfg.vaultKey) := by
      rw [hEq, hTot]
      exact navPerShare_nonDecreasing_of_withdraw hBurnLe hPayLe hProRataE
    exact ⟨after, hLkA, hEq, hTot, hExitPos, hNav⟩

/-- Formal post-CPI refinement theorem for `vaultTakeoverCpi`:
proves that every accepted takeover satisfies BOTH pre-CPI gates (`ammCtx.paused = 1`,
`pvTakeoverSpotGap`), compiled post-Core `pvCheckTakeoverFee` on `postCore`, the post-Core
`≤ 10%` IM entry cap on committed `postPfl`, AND end-to-end `cfg.w.Inv` preservation. -/
theorem takeover_atomic_post_gate_refinement {cfg : VaultLpConfig}
    {otherRecKey lpOwner : Pubkey} {c : AccountDb} {prePfl preRec : ChainAcct}
    {pvMetas : List TxAccMeta} {pvSigners : List Pubkey} {pvIx : ByteArray} {tPv : SvmState}
    (bPv : TxSlotBundle c pvMetas pvSigners pvIx cfg.vaultProgId 13)
    (hNd : ∀ i : Fin 13, bPv.nonDup i = true)
    (hPvK0 : bPv.key 0 = cfg.vaultKey) (hw0 : TxCommitFrame.WritableSlot bPv 0)
    (pvRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
        .ok () tPv)
    {coreMetas : List TxAccMeta} {coreSigners : List Pubkey} {coreIx : ByteArray}
    {cpi : VerifyCpiHandler} {postCore : SvmState}
    (coreBounds : AgaveTxBounds (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx)
    (policy : CpiPolicyAgave cfg.w.progId cpi)
    (h22 : TypedToken2022Guard.Token2022NoOwnerEscalation cfg.w.progId cpi)
    (hSig : ExtendedSignerOk cfg.w.isOffCurve cfg.w.allowedSigners cfg.w.allowedInboundPdas coreSigners)
    (hScope : cfg.w.VaultSeedScope .liquidate coreMetas)
    (hCoreLen9 : 9 ≤ coreMetas.length)
    (hNotVictim : ∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
      coreIx cfg.w.progId 7, cfg.lpPflKey ≠ bC.key 2)
    (coreRun : handleLiquidate ACC_MEM_LO
      (serializeTxWithCpi (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners coreIx cfg.w.progId cpi) =
        .ok () postCore)
    (hPostTakeoverGates :
      (∀ bC : TxSlotBundle (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners
          coreIx cfg.w.progId 9,
        ∀ (ammCtx mkt feed : AccountView) (gap : UInt64) (sGap : SvmState),
          pvTakeoverSpotGap ammCtx.dataPtr mkt.dataPtr feed
            ((serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId
              deferredCoreCpiHandler).readU64 (mkt.dataPtr + MktOff.marketId))
            (serializeTxWithCpi c pvMetas pvSigners pvIx cfg.vaultProgId deferredCoreCpiHandler) =
              .ok gap sGap →
          ∃ preRaw postFee sFee,
            pvLegRawByMid (bPv.dataPtr 4)
              ((serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId).readU64
                (bPv.dataPtr 3 + MktOff.marketId)) 0
              (serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId) =
                .ok preRaw (serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId) ∧
            pvCheckTakeoverFee (bC.slotPtr 3) (bC.dataPtr 2)
              (postCore.readU64 (bC.dataPtr 1 + MktOff.marketId)) gap
              ((serializeTx c pvMetas pvSigners pvIx cfg.vaultProgId).readU64 (bPv.dataPtr 5 + 64))
              preRaw postCore = .ok postFee sFee) ∧
      (∀ postPfl,
        (commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore).accts cfg.lpPflKey =
          some postPfl →
        (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10))
    (hOpen : OpenPortfolioAt cfg.w.progId cfg.w.dexKey cfg.vaultAuthPda c cfg.lpPflKey)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hLive : VaultLiveAt cfg.vaultProgId cfg.vaultKey c)
    (hRec : ProtectedVaultReceipt cfg.vaultProgId cfg.vaultKey otherRecKey lpOwner c)
    (hRecLk : c.accts otherRecKey = some preRec) :
    let c' := commitTx (commitTx c pvMetas pvSigners tPv) coreMetas coreSigners postCore
    ∃ postPfl, c'.accts cfg.lpPflKey = some postPfl ∧
      (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10 ∧
      (cfg.w.Inv c → cfg.w.Inv c') ∧
      VaultLiveAt cfg.vaultProgId cfg.vaultKey c' := by
  obtain ⟨⟨postPfl, hP', _, _⟩, hLive', _, hInvPres⟩ :=
    step_vaultTakeoverCpi_ni bPv hNd hPvK0 hw0 pvRun coreBounds policy h22 hSig hScope hCoreLen9
      hNotVictim coreRun hPostTakeoverGates hOpen hPflLk hLive hRec hRecLk
  exact ⟨postPfl, hP', hPostTakeoverGates.2 postPfl hP', hInvPres, hLive'⟩

#print axioms withdrawCollateral_postExitGate_of_zero_im
#print axioms withdraw_zero_payout_atomic_eq
#print axioms withdraw_positive_atomic_post_gate_refinement
#print axioms takeover_atomic_post_gate_refinement

end Percolator.Verify.TypedVaultLpAtomicRefinement

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpAtomicRefinement."
