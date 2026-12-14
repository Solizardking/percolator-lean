import Percolator.Verify.TypedVaultLpTakeoverAuthSetup
import Percolator.Verify.TypedVaultLpTakeoverSweep
import Percolator.Verify.TypedVaultLpDelta
import LeanSVM.Verify.Hygiene
/-!
End-to-end authentic linked-CPI takeover refinement (`handleVaultTakeoverLiquidate`, Op 4)
under `serializeTxWithLinkedCpi` registering Core (`cfg.w.progId` / `Core.dispatch`) (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpTakeoverAuth
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.LinkedCpiAuto Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedVaultLpNavMath Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpTakeoverAuthSetup Percolator.Verify.TypedVaultLpTakeoverSweep
open Percolator.Verify.TypedVaultAmmRewards

/-- Authentic full-handler refinement for `handleVaultTakeoverLiquidate` under
`serializeTxWithLinkedCpi` registering Core (`cfg.w.progId` / `Core.dispatch`):
deterministically binds `mid`, `preFee`, `postFee`, `capPostLiq`, `feeGain` to the actual
executed pre-CPI (`pre`, `sGap`, `s0`) and post-Op-12 (`s1`) states, proves `amm.paused = 1`,
`amm = pfl.matcherCtx`, compiled `pvCheckTakeoverFee`, conditional Core Op 6 sweep with exact
`lpPfl.capital` credit (`capPostLiq + feeGain`), and the committed 10% IM entry cap. -/
theorem takeover_authentic_full_refinement {cfg : VaultLpConfig} {c : AccountDb}
    {prePfl : ChainAcct} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray}
    {t : SvmState}
    (b : TxSlotBundle c metas signers ix cfg.vaultProgId 13)
    (hK9 : b.key 9 = cfg.lpPflKey)
    (hK11 : b.key 11 = cfg.w.progId)
    (hw9 : metaIsWritable metas cfg.lpPflKey = true)
    (hPflLk : c.accts cfg.lpPflKey = some prePfl)
    (hPflOwn : prePfl.owner = cfg.w.progId)
    (hPflSz : prePfl.data.size = PflOff.size.toNat)
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (LinkedCpiAuto.serializeTxWithLinkedCpi c metas signers ix cfg.vaultProgId
        (calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler)
        [pubkeyToBytes cfg.w.progId]) = .ok () t) :
    let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
    let pre := LinkedCpiAuto.serializeTxWithLinkedCpi c metas signers ix cfg.vaultProgId hCpi
      [pubkeyToBytes cfg.w.progId]
    let mid := pre.readU64 (b.dataPtr 3 + MktOff.marketId)
    let preFee := pre.readU64 (b.dataPtr 5 + 64)
    let c' := commitTx c metas signers t
    ∃ (postPfl : ChainAcct) (accs qty count gap preRaw : UInt64) (trail : AccountView)
      (bump : UInt8) (sGap s0 s1 : SvmState),
      let postFee := s1.readU64 (b.dataPtr 5 + 64)
      let capPostLiq := s1.readU64 (b.dataPtr 9 + PflOff.capital)
      let feeGain := if postFee > preFee then postFee - preFee else 0
      c'.accts cfg.lpPflKey = some postPfl ∧
      pre.readU8 (b.dataPtr 1 + OracleAmmMatcher.AmmOff.paused) = 1 ∧
      readPubkey pre (AccountView.keyPtr (b.slotPtr 1)) =
        readPubkey pre (b.dataPtr 9 + PflOff.matcherCtx) ∧
      pvTakeoverSpotGap (b.dataPtr 1) (b.dataPtr 3) (b.slotPtr 12) mid pre = .ok gap sGap ∧
      pvLegRawByMid (b.dataPtr 4) mid 0 sGap = .ok preRaw sGap ∧
      MemStackOr pre s0 (fun _ => False) ∧
      cpiTakeoverLiquidateSigned (b.slotPtr 11) accs qty (AccountView.keyPtr (b.slotPtr 0))
        bump trail count s0 = .ok () s1 ∧
      preFee ≤ postFee ∧
      (∃ (postRaw need : UInt64) (sM : SvmState),
        pvLegRawByMid (b.dataPtr 4) mid 0 s1 = .ok postRaw s1 ∧
        postRaw ≤ preRaw ∧
        Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE s1 = .ok need sM ∧
        need ≤ postFee - preFee) ∧
      capPostLiq.toNat + feeGain.toNat < 2 ^ 64 ∧
      (pflOf postPfl).capital = capPostLiq + feeGain ∧
      (pflOf postPfl).totalIm.toNat ≤ VaultRealizedEquity postPfl / 10 := by
  let hCpi := calleeLinkedProgramCpiHandler cfg.w.progId Core.dispatch defaultCpiHandler
  let L := txSlotLayout c metas signers ix cfg.vaultProgId hCpi b.hB
  obtain ⟨b', nd, accs, qty, count, gap, preRaw, trail, bump, sGap, s0, s1, s2, s3,
      hAmmP, hAmmK, hGapRun, hRawRun, hMem0, hLiqRun, _, hHdl2, hSp2Lo, hSp2Hi,
      hLens2, hLens1, hK2, hOwn2, hS2Ab, hFeeLe, hFeeWit, sweepOrSkip, finish⟩ :=
    takeover_auth_phases_0_2 b hK11 hRun
  let pre := LinkedCpiAuto.serializeTxWithLinkedCpi c metas signers ix cfg.vaultProgId hCpi
    [pubkeyToBytes cfg.w.progId]
  let preFee := pre.readU64 (b.dataPtr 5 + 64)
  let postFee := s1.readU64 (b.dataPtr 5 + 64)
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b'.hLen⟩, b'.hNonDup j (nd j)⟩
  have hPflRd2 (off : UInt64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat) :
      s2.readU64 (L.dataPtr (idx 9) + off) = s1.readU64 (L.dataPtr (idx 9) + off) := by
    have hF := L.fits (idx 9)
    have hDP := L.dataPtr_toNat (idx 9)
    have hA := L.above (idx 9)
    have hS : PflOff.size.toNat = 976 := rfl
    have hAdd : (L.dataPtr (idx 9) + off).toNat = (L.slotPtr (idx 9)).toNat + 88 + off.toNat :=
      (u64_add_toNat_noWrap (by omega)).trans (congrArg (· + off.toNat) hDP)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      exact hS2Ab x (by omega)
  have hA9 : b'.acct 9 = prePfl := by
    simp only [TxSlotBundle.acct, show b'.key 9 = cfg.lpPflKey from hK9,
      AgaveAuto.acctOrEmpty_eq_of_lookup hPflLk]
  have hOrig9 : L.origLen (idx 9) = PflOff.size.toNat := by
    have hVal := serializeTxWithCpi_valid_input_of_bounds c metas signers ix cfg.vaultProgId hCpi b'.hB
    have hSl := hVal.slotsValid (idx 9).1.1 (idx 9).1.2
    simp only [ValidAccSlot, (idx 9).2, Bool.false_eq_true, ↓reduceIte] at hSl
    have hF9 := L.fits (idx 9)
    have hEqU := hSl.2.2.2.2.2.2.2.1.symm.trans (b'.slot_info (nd 9)).2.2.2.2.2.2.1
    rw [hA9, hPflSz] at hEqU
    simpa only [L, txSlotLayout, originalSlotLayoutOfValid, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : L.origLen (idx 9) < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : PflOff.size.toNat < 2 ^ 64)] using congrArg UInt64.toNat hEqU
  -- Phase 3: conditional second Core Op 6 `depositCollateral` keeper-fee sweep
  let feeGain : UInt64 := if postFee > preFee then postFee - preFee else 0
  let capPostLiq : UInt64 := s1.readU64 (L.dataPtr (idx 9) + PflOff.capital)
  have hPhase3 : capPostLiq.toNat + feeGain.toNat < 2 ^ 64 ∧
      s3.readU64 (L.dataPtr (idx 9) + PflOff.capital) = capPostLiq + feeGain ∧
      s3.readU64 (L.lamportsPtr (idx 9) + 8) = PflOff.size ∧
      readPubkey s3 (L.ownerPtr (idx 9)) = (b'.acct 9).owner := by
    rcases sweepOrSkip with ⟨hGt, accs7, uSw, hSwRun, hCpiSw⟩ | ⟨hNotGt, hS3Eq⟩
    · have hFg : feeGain = postFee - preFee := ite_eq_left_of_eq_true _ _ (eq_true hGt)
      have hPercAb : STACK_MEM_HI.toNat ≤ (L.slotPtr (idx 11)).toNat ∧
          (L.slotPtr (idx 11)).toNat + 88 < 2 ^ 64 := by
        have := L.fits (idx 11)
        exact ⟨L.above (idx 11), by omega⟩
      have hKeyNe2 : readPubkey s2 (AccountView.keyPtr (L.slotPtr (idx 2))) ≠
          readPubkey s2 (AccountView.keyPtr (L.slotPtr (idx 9))) :=
        (hK2 2).symm ▸ (hK2 9).symm ▸ b'.key_ne (i := 2) (j := 9) (by decide) (nd 2) (nd 9)
      have hSlotInj : Function.Injective (fun j : Fin 13 => L.slotPtr (idx j)) := fun i j hEq =>
        Classical.byContradiction fun hNe => by
          have hDisj := L.disjoint (i := idx i) (j := idx j) fun h =>
            hNe (Fin.ext (congrArg (fun x => x.1.1) h))
          have := L.fits (idx i)
          have := L.fits (idx j)
          rcases hDisj with h | h
          all_goals
            rw [show L.slotPtr (idx i) = L.slotPtr (idx j) from hEq] at h
            omega
      have hNd7 : ([L.slotPtr (idx 2), L.slotPtr (idx 9), L.slotPtr (idx 10), L.slotPtr (idx 5),
          L.slotPtr (idx 6), L.slotPtr (idx 7), L.slotPtr (idx 8)] : List AccountView).Nodup :=
        List.pairwise_map (R := (· ≠ ·)) (f := fun j : Fin 13 => L.slotPtr (idx j)) |>.mpr
          ((show ([2, 9, 10, 5, 6, 7, 8] : List (Fin 13)).Nodup by decide).imp fun hNe hEq => hNe (hSlotInj hEq))
      have hV0Out : L.slotPtr (idx 0) ∉ ([L.slotPtr (idx 2), L.slotPtr (idx 9), L.slotPtr (idx 10),
          L.slotPtr (idx 5), L.slotPtr (idx 6), L.slotPtr (idx 7), L.slotPtr (idx 8)] :
            List AccountView) := fun hMem => by
        obtain ⟨k, hk, hEq⟩ := List.mem_map.mp (show L.slotPtr (idx 0) ∈ ([2, 9, 10, 5, 6, 7, 8] :
          List (Fin 13)).map (fun j => L.slotPtr (idx j)) from hMem)
        exact absurd (hSlotInj hEq ▸ hk) (by decide)
      letI : DecidableEq (OriginalSlotIndex (txAccSpecs c metas signers)) :=
        fun a b => Classical.propDecidable (a = b)
      obtain ⟨hCapAdd, hCapEq, _, _, hOwn3, hLen3, _⟩ := takeover_sweep_authentic_effects (L := L)
        (iVault := idx 0) (iDex := idx 2) (iPfl := idx 9) (iAuth := idx 10) (iFee := idx 5)
        (iMint := idx 6) (iDv := idx 7) (iTok := idx 8)
        hHdl2 hSp2Lo hSp2Hi hPercAb ((hK2 11).trans hK11) hLens2 hKeyNe2 hNd7 hV0Out hSwRun hCpiSw
      rw [hPflRd2 PflOff.capital (by decide)] at hCapAdd hCapEq
      exact ⟨hFg ▸ hCapAdd, hFg ▸ hCapEq, hLen3, hOwn3.trans (hA9.symm ▸ hPflOwn.symm)⟩
    · have hFg : feeGain = 0 := ite_eq_right_of_eq_false _ _ (eq_false hNotGt)
      subst hS3Eq
      have hLen2 : s3.readU64 (L.lamportsPtr (idx 9) + 8) = PflOff.size :=
        UInt64.toNat_inj.mp ((hLens2 (idx 9)).trans hOrig9)
      refine ⟨hFg ▸ capPostLiq.toNat_lt, ?_, hLen2, hOwn2⟩
      rw [hFg, u64_add_0, hPflRd2 PflOff.capital (by decide)]
  -- Phase 4: compiled finish block (slot-0 counter writes disjoint from slot 9 + 10% IM cap)
  obtain ⟨w, sW, hIsW, hBranch⟩ := (bind_ok_iff ..).mp finish
  cases (SvmStep.ok.inj hIsW).2
  have hFinSuf : ∃ s4,
      (∀ x : Ptr, (L.slotPtr (idx 9)).toNat ≤ x.toNat →
        x.toNat < (L.slotPtr (idx 9)).toNat + 88 + L.origLen (idx 9) → s4.mem x = s3.mem x) ∧
      (do
        let postCap ← loadU64 (AccountView.dataPtr (L.slotPtr (idx 9))) PflOff.capital
        let postLock ← loadU64 (AccountView.dataPtr (L.slotPtr (idx 9))) PflOff.totalLockedMm
        let postIm ← loadU64 (AccountView.dataPtr (L.slotPtr (idx 9))) PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s4 = .ok () t := by
    cases w with
    | false =>
      exact ⟨s3, fun _ _ _ => rfl, hBranch⟩
    | true =>
      obtain ⟨_, sA, hA1, hB1⟩ := (bind_ok_iff ..).mp hBranch
      obtain ⟨_, sB, hA2, hB2⟩ := (bind_ok_iff ..).mp hB1
      obtain ⟨_, sC, hA3, hB3⟩ := (bind_ok_iff ..).mp hB2
      obtain ⟨_, s4, hA4, hSuf⟩ := (bind_ok_iff ..).mp hB3
      cases (SvmStep.ok.inj hA1).2
      cases (SvmStep.ok.inj hA3).2
      have hSt1 := (storeU64_ok_iff ..).mp hA2
      have hSt2 := (storeU64_ok_iff ..).mp hA4
      refine ⟨s4, ?_, hSuf⟩
      have hDisj09 := L.disjoint (i := idx 0) (j := idx 9) (fun h => by
        have h09 : (0 : Nat) = 9 := congrArg (fun x => x.1.1) h
        omega)
      have hF0 := L.fits (idx 0)
      have hF9 := L.fits (idx 9)
      have hDP0 : (AccountView.dataPtr (L.slotPtr (idx 0))).toNat = (L.slotPtr (idx 0)).toNat + 88 :=
        L.dataPtr_toNat (idx 0)
      have hC1 : PvOff.totalTakeoverCount.toNat + 8 ≤ 10240 := by decide
      have hC2 : PvOff.totalTakeoverFees.toNat + 8 ≤ 10240 := by decide
      have hOut (off : UInt64) (hC : off.toNat + 8 ≤ 10240) (x : Ptr)
          (hxLo : (L.slotPtr (idx 9)).toNat ≤ x.toNat)
          (hxHi : x.toNat < (L.slotPtr (idx 9)).toNat + 88 + L.origLen (idx 9)) :
          (AccountView.dataPtr (L.slotPtr (idx 0)) + off).toNat + 8 ≤ 2 ^ 64 ∧
          ¬ inSpan (AccountView.dataPtr (L.slotPtr (idx 0)) + off) 8 x := by
        have hOff : (AccountView.dataPtr (L.slotPtr (idx 0)) + off).toNat =
            (L.slotPtr (idx 0)).toNat + 88 + off.toNat := by
          rw [u64_add_toNat_noWrap (by omega), hDP0]
        refine ⟨by omega, fun hIn => ?_⟩
        unfold inSpan at hIn
        change _ ≤ _ ∧ _ < _ + (8 : Nat) at hIn
        rcases hDisj09 with h | h
        all_goals omega
      intro x hxLo hxHi
      rw [hSt2, hSt1]
      have hO2 := hOut PvOff.totalTakeoverFees hC2 x hxLo hxHi
      have hO1 := hOut PvOff.totalTakeoverCount hC1 x hxLo hxHi
      rw [mem_writeU64_outside_span _ _ x _ hO2.1 hO2.2, mem_writeU64_outside_span _ _ x _ hO1.1 hO1.2]
  obtain ⟨s4, hS4Frame, hSuf⟩ := hFinSuf
  obtain ⟨postCap, s5, hL1, hR1⟩ := (bind_ok_iff ..).mp hSuf
  obtain ⟨postLock, s6, hL2, hR2⟩ := (bind_ok_iff ..).mp hR1
  obtain ⟨postIm, s7, hL3, hR3⟩ := (bind_ok_iff ..).mp hR2
  obtain ⟨postEq, s8, hAdd, hReq⟩ := (bind_ok_iff ..).mp hR3
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL1
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL2
  obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj hL3
  obtain ⟨hAddLt, hEqVal, rfl⟩ :
      (s4.readU64 (AccountView.dataPtr (L.slotPtr (idx 9)) + PflOff.capital)).toNat +
        (s4.readU64 (AccountView.dataPtr (L.slotPtr (idx 9)) + PflOff.totalLockedMm)).toNat < 2 ^ 64 ∧
      postEq = s4.readU64 (AccountView.dataPtr (L.slotPtr (idx 9)) + PflOff.capital) +
        s4.readU64 (AccountView.dataPtr (L.slotPtr (idx 9)) + PflOff.totalLockedMm) ∧ s8 = s4 := by
    unfold checkedAdd64 at hAdd
    obtain ⟨_, _, hReqA, hPur⟩ := (bind_ok_iff ..).mp hAdd
    obtain ⟨hOkA, rfl⟩ := (require_ok_iff ..).mp hReqA
    obtain ⟨rfl, rfl⟩ := (pure_ok_iff ..).mp hPur
    have hGe := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hOkA)
    rw [UInt64.toNat_add] at hGe
    have := (s8.readU64 (AccountView.dataPtr (L.slotPtr (idx 9)) + PflOff.capital)).toNat_lt
    have := (s8.readU64 (AccountView.dataPtr (L.slotPtr (idx 9)) + PflOff.totalLockedMm)).toNat_lt
    exact ⟨by omega, rfl, rfl⟩
  obtain ⟨hLeB, rfl⟩ := (require_ok_iff ..).mp hReq
  have hF9 := L.fits (idx 9)
  have hDP9 := L.dataPtr_toNat (idx 9)
  have hLP9 := L.lengthPtr_toNat (idx 9)
  have hS : PflOff.size.toNat = 976 := rfl
  have hS4Span (n : Nat) {p : Ptr} (hN : n < 2 ^ 64)
      (hLo : (L.slotPtr (idx 9)).toNat ≤ p.toNat)
      (hHi : p.toNat + n ≤ (L.slotPtr (idx 9)).toNat + 88 + L.origLen (idx 9)) :
      ∀ x, inSpan p (UInt64.ofNat n) x → t.mem x = s3.mem x := fun x hx => by
    unfold inSpan at hx
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hN] at hx
    exact hS4Frame x (by omega) (by omega)
  have hEqCap : t.readU64 (L.dataPtr (idx 9) + PflOff.capital) = capPostLiq + feeGain := by
    have hCapO : PflOff.capital.toNat + 8 ≤ PflOff.size.toNat := by decide
    have hAddC : (L.dataPtr (idx 9) + PflOff.capital).toNat =
        (L.slotPtr (idx 9)).toNat + 88 + PflOff.capital.toNat :=
      (u64_add_toNat_noWrap (by omega)).trans (congrArg (· + PflOff.capital.toNat) hDP9)
    exact (readU64_eq_of_memEqRange (by omega) (hS4Span 8 (by decide) (by omega) (by omega))).trans hPhase3.2.1
  have hLenT : t.readU64 (L.lamportsPtr (idx 9) + 8) = PflOff.size :=
    (readU64_eq_of_memEqRange (by omega) (hS4Span 8 (by decide) (by omega) (by omega))).trans hPhase3.2.2.1
  have hOwnT : readPubkey t (L.ownerPtr (idx 9)) = (b'.acct 9).owner := by
    have hOP9 := L.ownerPtr_toNat (idx 9)
    exact (readPubkey_eq_of_memEqRange (by omega) (hS4Span 32 (by decide) (by omega) (by omega))).trans hPhase3.2.2.2
  have hLe : (t.readU64 (L.dataPtr (idx 9) + PflOff.totalIm)).toNat ≤
      ((t.readU64 (L.dataPtr (idx 9) + PflOff.capital)).toNat +
        (t.readU64 (L.dataPtr (idx 9) + PflOff.totalLockedMm)).toNat) / 10 := by
    have h := UInt64.le_iff_toNat_le.mp (of_decide_eq_true hLeB)
    rwa [hEqVal, UInt64.toNat_div, MathAuto.toNat_add_eq hAddLt] at h
  have hDl9 : t.readU64 (b'.slotPtr 9 + ABI.accDataLenOffset) = PflOff.size :=
    (show b'.slotPtr 9 + ABI.accDataLenOffset = L.lamportsPtr (idx 9) + 8 by
      simp only [OriginalSlotLayout.lamportsPtr, u64_add_assoc,
        show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
      rfl) ▸ hLenT
  have hRb9 := TxCommitFrame.readback_of_fields
    (⟨nd 9, (show b'.key 9 = cfg.lpPflKey from hK9).symm ▸ hw9⟩ : TxCommitFrame.WritableSlot b' 9) hOwnT
    (by rw [hA9, hPflSz]
        exact congrArg UInt64.toNat hDl9)
  let postPfl := (commitTx c metas signers t).acctOrEmpty (b'.key 9)
  have hLkPost : (commitTx c metas signers t).accts cfg.lpPflKey = some postPfl :=
    (show b'.key 9 = cfg.lpPflKey from hK9) ▸ hRb9.lookup
  have hRd (off : UInt64) (hOff : off.toNat + 8 ≤ PflOff.size.toNat) :
      byteArrayReadU64 postPfl.data off.toNat = t.readU64 (L.dataPtr (idx 9) + off) := by
    rw [← show AccountView.dataPtr (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 9) +
        UInt64.ofNat off.toNat = L.dataPtr (idx 9) + off from by
      rw [UInt64.ofNat_toNat]
      rfl]
    exact commitTx_slot_readU64 c metas signers t (j := 9) (Nat.lt_of_lt_of_le (by decide) b'.hLen)
      (show b'.key 9 = cfg.lpPflKey from hK9) (b'.hNonDup 9 (nd 9)) hw9 hLkPost off.toNat
      ((hRb9.data_size_eq.trans (hA9.symm ▸ hPflSz)) ▸ hOff)
      (by change (L.dataPtr (idx 9)).toNat + off.toNat + 8 ≤ 2 ^ 64
          omega)
  refine ⟨postPfl, accs, qty, count, gap, preRaw, trail, bump, sGap, s0, s1, hLkPost,
    hAmmP, hAmmK, hGapRun, hRawRun, hMem0, hLiqRun, hFeeLe, hFeeWit,
    hPhase3.1, (hRd PflOff.capital (by decide)).trans hEqCap, ?_⟩
  unfold VaultRealizedEquity
  change (byteArrayReadU64 postPfl.data PflOff.totalIm.toNat).toNat ≤
    ((byteArrayReadU64 postPfl.data PflOff.capital.toNat).toNat +
      (byteArrayReadU64 postPfl.data PflOff.totalLockedMm.toNat).toNat) / 10
  rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide), hRd PflOff.totalIm (by decide)]
  exact hLe

#print axioms takeover_authentic_full_refinement

end Percolator.Verify.TypedVaultLpTakeoverAuth

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverAuth."
