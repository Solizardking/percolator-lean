import Percolator.Verify.TypedVaultLpTakeoverLiqCpi
import Percolator.Verify.TypedVaultAmmRewards
import LeanSVM.Verify.Hygiene

/-!
Phase 0-2 authentic linked-CPI decomposition for `handleVaultTakeoverLiquidate` (Op 4) under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`:
entry bundle + Core Op 12 liquidation CPI header preservation + compiled post-Op-12
`pvCheckTakeoverFee` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverAuthSetup

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedVaultLpTakeoverLiqCpi Percolator.Verify.TypedVaultAmmRewards

/-- Authentic Phase 0-2 decomposition of `handleVaultTakeoverLiquidate` under
`calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler`. -/
theorem takeover_auth_phases_0_2 {vaultProgId percProgId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {t : SvmState}
    (b : TxSlotBundle c metas signers ix vaultProgId 13)
    (hK11 : b.key 11 = percProgId)
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithCpi c metas signers ix vaultProgId
        (calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)) = .ok () t) :
    let hCpi := calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler
    let L := txSlotLayout c metas signers ix vaultProgId hCpi b.hB
    ∃ (b' : TxSlotBundle c metas signers ix vaultProgId 13)
      (nd : ∀ i : Fin 13, b'.nonDup i = true) (mid gap preFee postFee preRaw : UInt64)
      (s1 s2 s3 : SvmState),
      let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
        ⟨⟨j.val, by
          rw [txAccSpecs_length]
          exact Nat.lt_of_lt_of_le j.isLt b'.hLen⟩, b'.hNonDup j (nd j)⟩
      s2.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler ∧
      1265 ≤ s2.stackSp.toNat ∧ s2.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      (∀ i, (s2.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) ∧
      (∀ i, (s1.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) ∧
      (∀ j : Fin 13, readPubkey s2 (AccountView.keyPtr (L.slotPtr (idx j))) = b.key j) ∧
      readPubkey s2 (L.ownerPtr (idx 9)) = (b'.acct 9).owner ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x) ∧
      preFee ≤ postFee ∧
      (∃ (postRaw need : UInt64) (sM : SvmState),
        pvLegRawByMid (b.dataPtr 4) mid 0 s1 = .ok postRaw s1 ∧
        postRaw ≤ preRaw ∧
        Math.mulDiv64Ceil (preRaw - postRaw) gap POS_SCALE s1 = .ok need sM ∧
        need ≤ postFee - preFee) ∧
      ((postFee > preFee ∧ ∃ (accs7 : Ptr) (u : SvmState) (vk : Ptr) (bump : UInt8),
        takeoverSweepAccounts (L.slotPtr (idx 2)) (L.slotPtr (idx 9)) (L.slotPtr (idx 10))
          (L.slotPtr (idx 5)) (L.slotPtr (idx 6)) (L.slotPtr (idx 7)) (L.slotPtr (idx 8)) s2 =
            .ok accs7 u ∧
        cpiVaultTransfer7 (L.slotPtr (idx 11)) accs7 IxOp.depositCollateral
          (postFee - preFee) vk bump 1 0 0 u = .ok () s3) ∨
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
  let pre := serializeTxWithCpi c metas signers ix vaultProgId hCpi
  let L := txSlotLayout c metas signers ix vaultProgId hCpi b.hB
  have initSp : pre.stackSp = STACK_MEM_HI := rfl
  have hHiGe : 4096 ≤ STACK_MEM_HI.toNat := by decide
  have hPreSp : pre.stackSp.toNat = STACK_MEM_HI.toNat := congrArg UInt64.toNat initSp
  have hHiLt : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨v, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw,
      bump, postFee, s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep,
      handler0, _, _, liquidate, feeCheck, sweepOrSkip, finish⟩ :=
    takeover_handler_commit_phases (by
      change 256 ≤ pre.stackSp.toNat
      omega) (Nat.le_of_eq hPreSp) hRun
  obtain ⟨b', nd, fixed, countLength⟩ := takeover_entry_bundle b.hB entry
  change [v, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [b'.slotPtr 0, b'.slotPtr 1, b'.slotPtr 2, b'.slotPtr 3, b'.slotPtr 4, b'.slotPtr 5,
      b'.slotPtr 6, b'.slotPtr 7, b'.slotPtr 8, b'.slotPtr 9, b'.slotPtr 10, b'.slotPtr 11,
      b'.slotPtr 12] at fixed
  simp only [List.cons.injEq, and_true] at fixed
  obtain ⟨vEq, _, dexEq, marketEq, victimEq, feeEq, mintEq, dvEq, tokenEq, pflEq, authEq,
    percEq, feedEq⟩ := fixed
  let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
    ⟨⟨j.val, by
      rw [txAccSpecs_length]
      exact Nat.lt_of_lt_of_le j.isLt b'.hLen⟩, b'.hNonDup j (nd j)⟩
  have hSlotEq (j : Fin 13) : b'.slotPtr j.val = L.slotPtr (idx j) := rfl
  have hWin (j : Fin 13) : AccWindow (b'.slotPtr j.val) := by
    rw [hSlotEq]
    have hF := L.fits (idx j)
    exact ⟨L.above _, by omega⟩
  have hLow0 := prefixStack.1
  have hHigh0 := prefixStack.2
  change pre.stackSp.toNat - 200 ≤ s0.stackSp.toNat at hLow0
  change s0.stackSp.toNat ≤ pre.stackSp.toNat at hHigh0
  have hRoom0 : 1929 ≤ s0.stackSp.toNat := by omega
  have hHi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have hSlots : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      ∃ i, s0.readU64 (accs + k) = L.slotPtr i := by
    intro k hk
    have hit : s0.readU64 (accs + k) ∈
        ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun o => s0.readU64 (accs + o)) :=
      List.mem_map.mpr ⟨k, hk, rfl⟩
    rw [pointers] at hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with e | e | e | e | e | e | e | e | e
    · exact ⟨idx 2, e.trans dexEq⟩
    · exact ⟨idx 3, e.trans marketEq⟩
    · exact ⟨idx 4, e.trans victimEq⟩
    · exact ⟨idx 5, e.trans feeEq⟩
    · exact ⟨idx 6, e.trans mintEq⟩
    · exact ⟨idx 7, e.trans dvEq⟩
    · exact ⟨idx 8, e.trans tokenEq⟩
    · exact ⟨idx 9, e.trans pflEq⟩
    · exact ⟨idx 10, e.trans authEq⟩
  have hWindows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s0.readU64 (accs + k)) := by
    intro k hk
    obtain ⟨i, hi⟩ := hSlots k hk
    have hF := L.fits i
    exact hi ▸ ⟨L.above i, by omega⟩
  have hCountNat : count.toNat = metas.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1)]
    simpa only [UInt64.reduceToNat] using congrArg (fun n => n - 13) countLength
  have hCountFit : 13 + count.toNat ≤ (txAccSpecs c metas signers).length := by
    rw [hCountNat, txAccSpecs_length]
    have := b.hLen
    omega
  have hTrailEq : 0 < count → trail = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 13 := by
    intro pos
    rcases trailing with ⟨_, cur⟩ | ⟨z, _⟩
    · have orig := b'.nextCursor_at_cpi hCpi (i := 12) (by
        have := b'.hLen
        omega)
      have curr := takeover_cursor_stack prep (hWin 12) orig
      change AccountView.nextCursor (b'.slotPtr 12) s0 = .ok (b'.slotPtr 13) s0 at curr
      rw [feedEq, curr] at cur
      exact (SvmStep.ok.inj cur).1.symm
    · exact False.elim (z pos)
  have hChecked := takeover_liquidate_trail_checked
    (serializeTxWithCpi_valid_input_of_bounds c metas signers ix vaultProgId hCpi b.hB)
    prep 13 hCountFit hTrailEq hRoom0 hHi0 hWindows liquidate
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
        (takeover_bundle_trail_path full hCpi 13 count.toNat
          (by simpa only [txAccSpecs_length] using hCountFit) hTrailNd)
    · have z : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp pos)
        change count.toNat ≤ 0 at le
        omega
      simp only [trails, z, List.range'_zero, List.map_nil]
      exact .nil _
  have hPreAb : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = pre.mem x := fun x hx =>
    prep x fun h => h.elim (fun hLo => by omega) id
  have hVal := serializeTxWithCpi_valid_input_of_bounds c metas signers ix vaultProgId hCpi b.hB
  have hLens0 : ∀ i, (s0.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := fun i => by
    have hF := L.fits i
    have hL := L.lengthPtr_toNat i
    have hA := L.above i
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      exact hPreAb x (by omega)]
    have hSl := hVal.slotsValid i.1.1 i.1.2
    simp only [ValidAccSlot, i.2, Bool.false_eq_true, ↓reduceIte] at hSl
    have hOff : L.lamportsPtr i + 8 = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i.1.1 + ABI.accDataLenOffset := by
      simp only [L, txSlotLayout, originalSlotLayoutOfValid, OriginalSlotLayout.lamportsPtr,
        u64_add_assoc, show ABI.accLamportsOffset + 8 = ABI.accDataLenOffset from rfl]
    rw [hOff]
    simpa only [L, txSlotLayout, originalSlotLayoutOfValid, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : L.origLen i < 2 ^ 64)] using congrArg UInt64.toNat hSl.2.2.2.2.2.2.2.1
  have hKeyPre (j : Fin 13) : readPubkey s0 (AccountView.keyPtr (b'.slotPtr j.val)) = b'.key j := by
    have hF := L.fits (idx j)
    have hA := L.above (idx j)
    have hKP : (AccountView.keyPtr (b'.slotPtr j.val)).toNat = (L.slotPtr (idx j)).toNat + 8 := by
      rw [hSlotEq j]
      exact u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hPreAb x (by omega)).trans (b'.slot_info (nd j)).2.2.2.1
  have hPercAb : STACK_MEM_HI.toNat ≤ perc.toNat ∧ perc.toNat + 88 < 2 ^ 64 := by
    have hF := L.fits (idx 11)
    exact percEq ▸ ⟨L.above (idx 11), by change (L.slotPtr (idx 11)).toNat + 88 < 2 ^ 64
                                         omega⟩
  have hProg0 : readPubkey s0 (AccountView.keyPtr perc) = percProgId := percEq ▸ (hKeyPre 11).trans hK11
  have hPtrs := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hPtrs
  have hKeyNe7 : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64),
      readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + k))) ≠
        readPubkey s0 (AccountView.keyPtr (s0.readU64 (accs + 56))) := by
    intro k hk
    rw [hPtrs.2.2.2.2.2.2.2.1, pflEq, show readPubkey s0 (AccountView.keyPtr (b'.slotPtr 9)) = b'.key 9 from hKeyPre 9]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hPtrs.1 ▸ dexEq ▸ (hKeyPre 2).symm ▸ b'.key_ne (i := 2) (j := 9) (by decide) (nd 2) (nd 9)
    · exact hPtrs.2.1 ▸ marketEq ▸ (hKeyPre 3).symm ▸ b'.key_ne (i := 3) (j := 9) (by decide) (nd 3) (nd 9)
    · exact hPtrs.2.2.1 ▸ victimEq ▸ (hKeyPre 4).symm ▸ b'.key_ne (i := 4) (j := 9) (by decide) (nd 4) (nd 9)
    · exact hPtrs.2.2.2.1 ▸ feeEq ▸ (hKeyPre 5).symm ▸ b'.key_ne (i := 5) (j := 9) (by decide) (nd 5) (nd 9)
    · exact hPtrs.2.2.2.2.1 ▸ mintEq ▸ (hKeyPre 6).symm ▸ b'.key_ne (i := 6) (j := 9) (by decide) (nd 6) (nd 9)
    · exact hPtrs.2.2.2.2.2.1 ▸ dvEq ▸ (hKeyPre 7).symm ▸ b'.key_ne (i := 7) (j := 9) (by decide) (nd 7) (nd 9)
    · exact hPtrs.2.2.2.2.2.2.1 ▸ tokenEq ▸ (hKeyPre 8).symm ▸ b'.key_ne (i := 8) (j := 9) (by decide) (nd 8) (nd 9)
  letI : DecidableEq (OriginalSlotIndex (txAccSpecs c metas signers)) :=
    fun a b => Classical.propDecidable (a = b)
  obtain ⟨hHdl1, hStk1, hLens1, hKeys1, hOwners1⟩ := takeover_liq_cpi_headers (L := L)
    (handler0.trans rfl) hRoom0 hHi0 hPercAb hProg0 hSlots hChecked.1 hTrailLen hPath hTrailSlots
    hLens0 hKeyNe7 liquidate
  obtain ⟨_, hFeeLe, hFeeWit⟩ := compiled_pvCheckTakeoverFee_spec feeCheck
  have hS1Lo := hStk1.1
  have hS1Hi := hStk1.2
  change s0.stackSp.toNat - 1928 ≤ s1.stackSp.toNat at hS1Lo
  change s1.stackSp.toNat ≤ s0.stackSp.toNat at hS1Hi
  have hFeeStk := takeover_fee_check_stack (by omega) (by omega) feeCheck
  have hFeeCfg := takeover_fee_config fee victim.dataPtr mid gap preFee preRaw s1 postFee s2 feeCheck
  have hS2Lo := hFeeStk.2.1
  have hS2Hi := hFeeStk.2.2
  change s1.stackSp.toNat - 8 ≤ s2.stackSp.toNat at hS2Lo
  change s2.stackSp.toNat ≤ s1.stackSp.toNat at hS2Hi
  have hS2Ab : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x := fun x hx =>
    hFeeStk.1 x fun h => h.elim (fun hLo => by omega) id
  have hLens2 : ∀ i, (s2.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := fun i => by
    have hF := L.fits i
    have hL := L.lengthPtr_toNat i
    have hA := L.above i
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      exact hS2Ab x (by omega)]
    exact hLens1 i
  have hK2 (j : Fin 13) : readPubkey s2 (AccountView.keyPtr (L.slotPtr (idx j))) = b.key j := by
    have hF := L.fits (idx j)
    have hA := L.above (idx j)
    have hKP : (AccountView.keyPtr (L.slotPtr (idx j))).toNat = (L.slotPtr (idx j)).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    rw [readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hS2Ab x (by omega), hKeys1 (idx j), ← hSlotEq j]
    exact hKeyPre j
  have hOwn2 : readPubkey s2 (L.ownerPtr (idx 9)) = (b'.acct 9).owner := by
    have hF := L.fits (idx 9)
    have hA := L.above (idx 9)
    have hOP := L.ownerPtr_toNat (idx 9)
    rw [readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hS2Ab x (by omega), hOwners1 (idx 9)]
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => by
      unfold inSpan at hx
      exact hPreAb x (by omega)).trans (b'.slot_info (nd 9)).2.2.2.2.1
  refine ⟨b', nd, mid, gap, preFee, postFee, preRaw, s1, s2, s3,
    hFeeCfg.1.trans (hHdl1.trans (handler0.trans rfl)), by omega, by omega,
    hLens2, hLens1, hK2, hOwn2, hS2Ab, hFeeLe, ?_, ?_, ?_⟩
  · rw [victimEq] at hFeeWit
    exact hFeeWit
  · rcases sweepOrSkip with ⟨hGt, accs7, uSw, hSw, hCpiSw⟩ | hNo
    · exact Or.inl ⟨hGt, accs7, uSw, vk, bump,
        (show entry.dex = L.slotPtr (idx 2) from dexEq) ▸
        (show pfl = L.slotPtr (idx 9) from pflEq) ▸
        (show entry.auth = L.slotPtr (idx 10) from authEq) ▸
        (show fee = L.slotPtr (idx 5) from feeEq) ▸
        (show entry.mint = L.slotPtr (idx 6) from mintEq) ▸
        (show entry.dexVault = L.slotPtr (idx 7) from dvEq) ▸
        (show entry.token = L.slotPtr (idx 8) from tokenEq) ▸ hSw,
        (show perc = L.slotPtr (idx 11) from percEq) ▸ hCpiSw⟩
    · exact Or.inr hNo
  · exact (show v = L.slotPtr (idx 0) from vEq) ▸ (show pfl = L.slotPtr (idx 9) from pflEq) ▸ finish

#print axioms takeover_auth_phases_0_2

end Percolator.Verify.TypedVaultLpTakeoverAuthSetup

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverAuthSetup."
