import Percolator.Verify.AbstractVaultLpTakeoverLiqCpi
import Percolator.Verify.AbstractVaultLpTakeoverBind
import Percolator.Verify.AbstractVaultQueueCpiTakeoverTrail
import LeanSVM.Verify.Hygiene
/-!
Phase 0-2 authentic linked-CPI decomposition for `handleVaultTakeoverLiquidate` (Op 4) under
`serializeTxWithLinkedCpi` registering Core (`percProgId` / `Core.dispatch`) (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultLpTakeoverAuthSetup
open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.LinkedCpiAuto Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerVaultOps Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit Percolator.Verify.AbstractVaultLpTakeoverLiqCpi
open Percolator.Verify.AbstractVaultAmmRewards Percolator.Verify.AbstractVaultLpTakeoverBind
open Percolator.Verify.AbstractVaultQueueCpiTakeoverPre Percolator.Verify.AbstractVaultQueueCpiTakeoverTrail
/-- Authentic Phase 0-2 decomposition of `handleVaultTakeoverLiquidate` under
`serializeTxWithLinkedCpi` registering Core (`percProgId` / `Core.dispatch`). -/
theorem takeover_auth_phases_0_2 {vaultProgId percProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (b : TxSlotBundle c metas signers ix vaultProgId 13)
    (hK11 : b.key 11 = percProgId)
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (LinkedCpiAuto.serializeTxWithLinkedCpi c metas signers ix vaultProgId
        (calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
        [pubkeyToBytes percProgId]) = .ok () t) :
    let hCpi := calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler
    let pre := LinkedCpiAuto.serializeTxWithLinkedCpi c metas signers ix vaultProgId hCpi
      [pubkeyToBytes percProgId]
    let L := txSlotLayout c metas signers ix vaultProgId hCpi b.hB
    let mid := pre.readU64 (b.dataPtr 3 + MktOff.marketId)
    let preFee := pre.readU64 (b.dataPtr 5 + 64)
    ∃ (b' : TxSlotBundle c metas signers ix vaultProgId 13)
      (nd : ∀ i : Fin 13, b'.nonDup i = true) (accs qty count gap preRaw : UInt64)
      (trail : AccountView) (bump : UInt8) (sGap s0 s1 s2 s3 : SvmState),
      let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j.val, by
          rw [txAccSpecs_length]
          exact Nat.lt_of_lt_of_le j.isLt b'.hLen⟩, b'.hNonDup j (nd j)⟩
      let postFee := s1.readU64 (b.dataPtr 5 + 64)
      pre.readU8 (b.dataPtr 1 + OracleAmmMatcher.AmmOff.paused) = 1 ∧
      readPubkey pre (AccountView.keyPtr (b.slotPtr 1)) =
        readPubkey pre (b.dataPtr 9 + PflOff.matcherCtx) ∧
      pvTakeoverSpotGap (b.dataPtr 1) (b.dataPtr 3) (b.slotPtr 12) mid pre = .ok gap sGap ∧
      pvLegRawByMid (b.dataPtr 4) mid 0 sGap = .ok preRaw sGap ∧
      MemStackOr pre s0 (fun _ => False) ∧
      cpiTakeoverLiquidateSigned (b.slotPtr 11) accs qty (AccountView.keyPtr (b.slotPtr 0))
        bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee (b.slotPtr 5) (b.dataPtr 4) mid gap preFee preRaw s1 = .ok postFee s2 ∧
      s2.cpiHandler = hCpi ∧ 1265 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ i, (s2.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) ∧
      (∀ i, (s1.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) ∧
      (∀ j : Fin 13, readPubkey s2 (AccountView.keyPtr (L.slotPtr (idx j))) = b.key j) ∧
      readPubkey s2 (L.ownerPtr (idx 9)) = (b'.acct 9).owner ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x) ∧
      preFee ≤ postFee ∧
      (∃ (postRaw need : UInt64) (sM : SvmState),
        pvLegRawByMid (b.dataPtr 4) mid 0 s1 = .ok postRaw s1 ∧ postRaw ≤ preRaw ∧
        Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE s1 = .ok need sM ∧
        need ≤ postFee - preFee) ∧
      ((postFee > preFee ∧ ∃ (accs7 : Ptr) (u : SvmState),
        takeoverSweepAccounts (L.slotPtr (idx 2)) (L.slotPtr (idx 9)) (L.slotPtr (idx 10))
          (L.slotPtr (idx 5)) (L.slotPtr (idx 6)) (L.slotPtr (idx 7)) (L.slotPtr (idx 8)) s2 =
            .ok accs7 u ∧
        cpiVaultTransfer7 (L.slotPtr (idx 11)) accs7 IxOp.depositCollateral
          (postFee - preFee) (AccountView.keyPtr (b.slotPtr 0)) bump 1 0 0 u = .ok () s3) ∨
        (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable (L.slotPtr (idx 0))) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 (AccountView.dataPtr (L.slotPtr (idx 0))) PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr (L.slotPtr (idx 0)))
              PvOff.totalTakeoverCount) 1)
          storeU64 (AccountView.dataPtr (L.slotPtr (idx 0))) PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 (AccountView.dataPtr (L.slotPtr (idx 0)))
              PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 (AccountView.dataPtr (L.slotPtr (idx 9))) PflOff.capital
        let postLock ← loadU64 (AccountView.dataPtr (L.slotPtr (idx 9))) PflOff.totalLockedMm
        let postIm ← loadU64 (AccountView.dataPtr (L.slotPtr (idx 9))) PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  let hCpi := calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler
  let pre := LinkedCpiAuto.serializeTxWithLinkedCpi c metas signers ix vaultProgId hCpi
    [pubkeyToBytes percProgId]
  let L := txSlotLayout c metas signers ix vaultProgId hCpi b.hB
  have initSp : pre.stackSp = STACK_MEM_HI := rfl
  have hHiGe : 4096 ≤ STACK_MEM_HI.toNat := by decide
  have hPreSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat initSp
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, count, gap, preRaw, bump, postFee,
      sGap, s0, s1, s2, s3, entry, hPaused, hMatchEq, hSpotGap, hGapFr, hPreRaw, countEq,
      prefixStack, trailing, pointers, prep, handler0, _, _, liquidate, feeCheck,
      sweepOrSkip, finish⟩ :=
    takeover_handler_bound_phases (by
      change 256 ≤ pre.stackSp.toNat
      omega) (Nat.le_of_eq hPreSp) hRun
  obtain ⟨b', nd, fixed, countLength⟩ := takeover_entry_bundle_linked b.hB
    (entry : TakeoverEntry ACC_MEM_LO (AbstractVaultQueueNiReadback.serializeTxWithLinkedCpi
      c metas signers ix vaultProgId hCpi [pubkeyToBytes percProgId]) v pfl perc fee victim)
  change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [b'.slotPtr 0, b'.slotPtr 1, b'.slotPtr 2, b'.slotPtr 3, b'.slotPtr 4, b'.slotPtr 5,
      b'.slotPtr 6, b'.slotPtr 7, b'.slotPtr 8, b'.slotPtr 9, b'.slotPtr 10, b'.slotPtr 11,
      b'.slotPtr 12] at fixed
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨rfl, ammEq, dexEq, marketEq, rfl, rfl, mintEq, dvEq, tokenEq, rfl, authEq, rfl, feedEq⟩ := fixed
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b'.hLen⟩, b'.hNonDup j (nd j)⟩
  have hSlotEq (j : Fin 13) : b'.slotPtr j.val = L.slotPtr (idx j) := rfl
  have hWin (i : OriginalSlotIndex (txAccSpecs c metas signers)) : AccWindow (L.slotPtr i) := by
    have := L.fits i
    exact ⟨L.above i, by omega⟩
  have hRoom0 : 3896 ≤ s0.stackSp.toNat := by have := prefixStack.1
                                              omega
  have hHi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by have := prefixStack.2
                                                          omega
  have hPtrs := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hPtrs
  have hBase : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ j : Fin 13, s0.readU64 (accs + k) = L.slotPtr (idx j) ∧ (j = 9 ↔ k = 56) := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, hPtrs.1.trans dexEq, by decide⟩
    · exact ⟨3, hPtrs.2.1.trans marketEq, by decide⟩
    · exact ⟨4, hPtrs.2.2.1, by decide⟩
    · exact ⟨5, hPtrs.2.2.2.1, by decide⟩
    · exact ⟨6, hPtrs.2.2.2.2.1.trans mintEq, by decide⟩
    · exact ⟨7, hPtrs.2.2.2.2.2.1.trans dvEq, by decide⟩
    · exact ⟨8, hPtrs.2.2.2.2.2.2.1.trans tokenEq, by decide⟩
    · exact ⟨9, hPtrs.2.2.2.2.2.2.2.1, by decide⟩
    · exact ⟨10, hPtrs.2.2.2.2.2.2.2.2.trans authEq, by decide⟩
  have hSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s0.readU64 (accs + k) = L.slotPtr i := fun k hk =>
    (hBase k hk).elim fun j h => ⟨idx j, h.1⟩
  have hWindows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s0.readU64 (accs + k)) := fun k hk => by
    obtain ⟨i, hi⟩ := hSlots k hk
    exact hi ▸ hWin i
  have hCountNat : count.toNat = metas.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
    simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
  have hCountFit : 13 + count.toNat ≤ (txAccSpecs c metas signers).length := by
    rw [hCountNat, txAccSpecs_length]
    have := b.hLen
    omega
  have hVal := serializeTxWithLinkedCpi_valid_input_of_bounds c metas signers ix vaultProgId hCpi
    [pubkeyToBytes percProgId] b.hB
  have hTrailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13 := by
    intro pos
    rcases trailing with ⟨_, cur⟩ | ⟨z, _⟩
    · have curr := takeover_cursor_stack prep (hWin (idx 12)) (hVal.nextCursor_at (by omega))
      change AccountView.nextCursor (b'.slotPtr 12) s0 =
        .ok (accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13) s0 at curr
      rw [feedEq, curr] at cur
      exact (SvmStep.ok.inj cur).1.symm
    · exact False.elim (z pos)
  have hChecked := takeover_liquidate_trail_checked hVal prep 13 hCountFit hTrailEq (by omega) hHi0
    hWindows liquidate
  let full := mkCanonBundle (progId := vaultProgId) b.hB (Nat.le_refl metas.length)
  have hTrailNd (j : Fin metas.length) (lo : 13 ≤ j.val) (hi : j.val < 13 + count.toNat) :
      full.nonDup j = true := by
    simp only [full, mkCanonBundle, Bool.not_eq_true']
    exact hChecked.2 j.val lo hi
  let trails := (List.range' 13 count.toNat).map full.slotPtr
  have hTrailLen : trails.length = count.toNat := by simp only [trails, List.length_map, List.length_range']
  have hTrailSlots : ∀ a ∈ trails, ∃ i, a = L.slotPtr i :=
    takeover_bundle_trail_slots full hCpi 13 count.toNat
      (by simpa only [txAccSpecs_length] using hCountFit) hTrailNd
  have hPath : TakeoverTrailPath s0 trail trails := by
    by_cases pos : 0 < count
    · rw [hTrailEq pos]
      exact takeover_trail_path_stack prep
        (takeover_trail_path_stack (s := serializeTxWithCpi c metas signers ix vaultProgId hCpi)
          (t := pre) (fun _ _ => rfl)
          (takeover_bundle_trail_path full hCpi 13 count.toNat
            (by simpa only [txAccSpecs_length] using hCountFit) hTrailNd))
    · have z : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp pos)
        change count.toNat ≤ 0 at le
        omega
      simp only [trails, z, List.range'_zero, List.map_nil]
      exact .nil _
  have hPreAb : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = b'.sPre.mem x := fun x hx =>
    (prep x fun h => h.elim (fun hLo => by omega) id).trans
      (congrFun (serializeTxWithLinkedCpi_mem c metas signers ix vaultProgId hCpi [pubkeyToBytes percProgId]) x)
  have hInit := takeover_init_lens_and_keys b' hPreAb
  have hKeyPre (j : Fin 13) : readPubkey s0 (AccountView.keyPtr (b'.slotPtr j.val)) = b'.key j := by
    have hF := L.fits (idx j)
    have hA := L.above (idx j)
    have hKP : (AccountView.keyPtr (b'.slotPtr j.val)).toNat = (L.slotPtr (idx j)).toNat + 8 := by
      rw [hSlotEq j]
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hPreAb x (by
      unfold inSpan at hx
      omega)).trans (b'.slot_info (nd j)).2.2.2.1
  have hPercAb : STACK_MEM_HI.toNat ≤ (L.slotPtr (idx 11)).toNat ∧ (L.slotPtr (idx 11)).toNat + 88 < 2 ^ 64 := by
    have := L.fits (idx 11)
    exact ⟨L.above (idx 11), by omega⟩
  have hKeyNe7 : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k))) ≠
        readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + 56))) := fun k hk => by
    obtain ⟨j, hj, hjk⟩ := hBase k (List.mem_append_left [56, 64] hk)
    rw [hj, hPtrs.2.2.2.2.2.2.2.1]
    exact hInit.2 (idx j) (idx 9) fun h => absurd hk (by
      rw [hjk.mp (Fin.ext (congrArg (fun x => x.1.1) h))]
      decide)
  letI : DecidableEq (OriginalSlotIndex (txAccSpecs c metas signers)) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hHdl1, hStk1, hLens1, hKeys1, hOwners1⟩ := takeover_liq_cpi_headers (L := L)
    (handler0.trans rfl) (by omega) hHi0 hPercAb ((hKeyPre 11).trans hK11) hSlots hChecked.1 hTrailLen hPath hTrailSlots
    hInit.1 hKeyNe7 liquidate
  obtain ⟨hPostFeeEq, hFeeLe, hFeeWit⟩ := compiled_pvCheckTakeoverFee_spec feeCheck
  have hPreFeeEq : sGap.readU64 (AccountView.dataPtr (b'.slotPtr 5) + 64) = pre.readU64 (b.dataPtr 5 + 64) := by
    have hF5 := L.fits (idx 5)
    have hDP5 := L.dataPtr_toNat (idx 5)
    have hA5 := L.above (idx 5)
    have h64 : (64 : UInt64).toNat = 64 := rfl
    change sGap.readU64 (L.dataPtr (idx 5) + 64) = pre.readU64 (L.dataPtr (idx 5) + 64)
    have hAdd : (L.dataPtr (idx 5) + 64).toNat = (L.slotPtr (idx 5)).toNat + 88 + 64 :=
      (u64_add_toNat_noWrap (by omega)).trans (congrArg (· + 64) hDP5)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hGapFr.mem x (fun h => h.elim (fun hLt => by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      omega) id)
  have hFeeStk := takeover_fee_check_stack (by have := hStk1.1
                                               omega) (by have := hStk1.2
                                                          omega) feeCheck
  have hFeeCfg := takeover_fee_config _ _ _ gap _ preRaw s1 postFee s2 feeCheck
  have hS2Lo : 1265 ≤ s2.stackSp.toNat := by have := hStk1.1
                                             have := hFeeStk.2.1
                                             omega
  have hS2Hi : s2.stackSp.toNat ≤ STACK_MEM_HI.toNat := by have := hStk1.2
                                                           have := hFeeStk.2.2
                                                           omega
  have hS2Ab : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x := fun x hx =>
    hFeeStk.1 x fun h => h.elim (fun hLo => by have := hStk1.2
                                               omega) id
  have hPk2 {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey s2 p = readPubkey s1 p :=
    readPubkey_eq_of_memEqRange hHi fun x hx => hS2Ab x (by
      unfold inSpan at hx
      omega)
  have hLens2 : ∀ i, (s2.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := fun i => by
    have hF := L.fits i
    have hL := L.lengthPtr_toNat i
    have hA := L.above i
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => hS2Ab x (by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      omega)]
    exact hLens1 i
  have hK2 (j : Fin 13) : readPubkey s2 (AccountView.keyPtr (L.slotPtr (idx j))) = b.key j := by
    have hF := L.fits (idx j)
    have hA := L.above (idx j)
    have hKP : (AccountView.keyPtr (L.slotPtr (idx j))).toNat = (L.slotPtr (idx j)).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact (hPk2 (by omega) (by omega)).trans ((hKeys1 (idx j)).trans (hKeyPre j))
  have hOwn2 : readPubkey s2 (L.ownerPtr (idx 9)) = (b'.acct 9).owner := by
    have hF := L.fits (idx 9)
    have hA := L.above (idx 9)
    have hOP := L.ownerPtr_toNat (idx 9)
    rw [hPk2 (by omega) (by omega), hOwners1 (idx 9)]
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hPreAb x (by
      unfold inSpan at hx
      omega)).trans (b'.slot_info (nd 9)).2.2.2.2.1
  have hMktD : entry.market.dataPtr = b.dataPtr 3 := congrArg AccountView.dataPtr marketEq
  have hAmmD : entry.amm.dataPtr = b.dataPtr 1 := congrArg AccountView.dataPtr ammEq
  rw [hPreFeeEq, hPostFeeEq] at feeCheck hFeeLe hFeeWit sweepOrSkip finish
  rw [hAmmD] at hPaused hSpotGap
  rw [ammEq] at hMatchEq
  rw [hMktD, feedEq] at hSpotGap
  rw [hMktD] at hPreRaw hFeeWit feeCheck
  rw [dexEq, authEq, mintEq, dvEq, tokenEq] at sweepOrSkip
  exact ⟨b', nd, accs, qty, count, gap, preRaw, trail, bump, sGap, s0, s1, s2, s3,
    hPaused, hMatchEq, hSpotGap, hPreRaw, prep, liquidate, feeCheck,
    hFeeCfg.1.trans (hHdl1.trans (handler0.trans rfl)), hS2Lo, hS2Hi,
    hLens2, hLens1, hK2, hOwn2, hS2Ab, hFeeLe, hFeeWit, sweepOrSkip, finish⟩
#print axioms takeover_auth_phases_0_2
end Percolator.Verify.AbstractVaultLpTakeoverAuthSetup
open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverAuthSetup."
