import Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
import Percolator.Verify.TypedVaultAmmRewards
import LeanSVM.Verify.Hygiene

/-!
Deterministic phase decomposition for `PercolatorVault.handleVaultTakeoverLiquidate` (Op 4),
binding `mid`, `gap`, `preFee`, `preRaw`, `sGap`, `s0`, `s1`, `s2`, `s3`, `ammCtx.paused = 1`,
and `ammCtx = vaultPfl.matcherCtx` directly to the input state `s` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverBind

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerVaultOps Percolator.Verify.TypedShareLedgerVaultTakeover
open Percolator.Verify.TypedShareLedgerVaultTakeoverCommit Percolator.Verify.TypedVaultAmmRewards

/-- Deterministic phase decomposition of `handleVaultTakeoverLiquidate` binding `mid`, `gap`,
`preFee`, `preRaw`, `sGap`, `s0`, `s1`, `s2`, `s3`, `amm.paused = 1`, and `amm = pfl.matcherCtx`. -/
theorem takeover_handler_bound_phases {input : Ptr} {s t : SvmState}
    (room : 256 ≤ s.stackSp.toNat) (hi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    ∃ (vault pfl perc fee victim trail : AccountView) (accs qty count gap preRaw : Ptr)
      (bump : UInt8) (postFee : UInt64) (sGap s0 s1 s2 s3 : SvmState),
      ∃ entry : TakeoverEntry input s vault pfl perc fee victim,
      let mid := s.readU64 (entry.market.dataPtr + MktOff.marketId)
      let preFee := sGap.readU64 (fee.dataPtr + 64)
      s.readU8 (entry.amm.dataPtr + OracleAmmMatcher.AmmOff.paused) = 1 ∧
      readPubkey s entry.amm.keyPtr = readPubkey s (pfl.dataPtr + PflOff.matcherCtx) ∧
      pvTakeoverSpotGap entry.amm.dataPtr entry.market.dataPtr entry.feed mid s = .ok gap sGap ∧
      SymFrame (fun _ => False) s sGap ∧
      pvLegRawByMid victim.dataPtr mid 0 sGap = .ok preRaw sGap ∧
      count = entry.count - 13 ∧
      MathSpecs.StackStep s s0 200 ∧
      ((0 < count ∧ AccountView.nextCursor entry.feed s0 = .ok trail s0) ∨
        (¬ 0 < count ∧ trail = 0)) ∧
      ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map (fun k => s0.readU64 (accs + k)) =
        [entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault, entry.token, pfl, entry.auth] ∧
      MemStackOr s s0 (fun _ => False) ∧
      s0.cpiHandler = s.cpiHandler ∧ s0.linkedCalleeProgs = s.linkedCalleeProgs ∧
      s.readU64 (entry.market + ABI.accDataLenOffset) = MktOff.size ∧
      cpiTakeoverLiquidateSigned perc accs qty vault.keyPtr bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee fee victim.dataPtr mid gap preFee preRaw s1 = .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u,
        takeoverSweepAccounts entry.dex pfl entry.auth fee entry.mint entry.dexVault entry.token s2 =
          .ok accs7 u ∧
        cpiVaultTransfer7 perc accs7 IxOp.depositCollateral (postFee - preFee) vault.keyPtr bump 1 0 0 u =
          .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      (do
        if (← AccountView.isWritable vault) then
          let gained := if postFee > preFee then postFee - preFee else 0
          storeU64 vault.dataPtr PvOff.totalTakeoverCount
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverCount) 1)
          storeU64 vault.dataPtr PvOff.totalTakeoverFees
            (PercolatorVault.satAdd64 (← loadU64 vault.dataPtr PvOff.totalTakeoverFees) gained)
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () t := by
  haveI : ∀ d mid i, SvmPeel.PureOp (pvLegRawByMid d mid i) :=
    fun d mid i => ⟨pure_pvLegRawByMid d mid i⟩
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  let entry : TakeoverEntry input s vault vaultPfl percProg vaultFeeTok victimPfl := {
    count := n, slice := ix, program := progId, amm := ammCtx, dex := dex, market := mkt,
    mint := mint, dexVault := dexVault, token := tokProg, auth := vaultAuthPda, feed := feedAcc,
    parsed := hparse, enough := hreq, cursor0 := hcursor, cursor1 := hcursor_1,
    cursor2 := hcursor_2, cursor3 := hcursor_3, cursor4 := hcursor_4, cursor5 := hcursor_5,
    cursor6 := hcursor_6, cursor7 := hcursor_7, cursor8 := hcursor_8, cursor9 := hcursor_9,
    cursor10 := hcursor_10, cursor11 := hcursor_11,
    markers := by
      intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals assumption
    owner := hreq_14, size := hreq_15, magic := hreq_16 }
  obtain ⟨gap, g, gapRun, run⟩ := (bind_ok_iff ..).mp run
  obtain ⟨gapHandler, gapLinked⟩ := takeover_spot_config (by omega) hi gapRun
  have gapEffects := takeover_spot_stack (by omega) hi gapRun
  have gapFrame := gapEffects.1
  have gapStack := gapEffects.2
  svm_symexec +split run
  all_goals
    have prefixStack : MathSpecs.StackStep s g₁₀ 200 := by
      have low := gapStack.1
      have high := gapStack.2
      have low' := hstack.1
      have high' := hstack.2
      exact ⟨by omega, by omega⟩
    first
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok trailStart g₁₀) ∨
          (¬ 0 < n - 13 ∧ trailStart = 0)) := Or.inl ⟨hc, hcursor_12⟩
    | have trailing : ((0 < n - 13 ∧ AccountView.nextCursor entry.feed g₁₀ = .ok 0 g₁₀) ∨
          (¬ 0 < n - 13 ∧ (0 : Ptr) = 0)) := Or.inr ⟨hc, rfl⟩
    have pointers : ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64).map
        (fun k => g₁₀.readU64 (accs9 + k)) =
        [dex, mkt, victimPfl, vaultFeeTok, mint, dexVault, tokProg, vaultPfl, vaultAuthPda] := by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals svm_pres_close
    obtain ⟨_, s1, liquidate, run⟩ := (bind_ok_iff ..).mp run
    obtain ⟨postFee, s2, feeRun, run⟩ := (bind_ok_iff ..).mp run
    split at run
    · rename_i hGt
      obtain ⟨accs7, w, alloc, run⟩ := (bind_ok_iff ..).mp run
      try dsimp only at run
      obtain ⟨_, w1, p1, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w2, p2, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w3, p3, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w4, p4, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w5, p5, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w6, p6, run⟩ := (bind_ok_iff ..).mp run
      obtain ⟨_, w7, p7, run⟩ := (bind_ok_iff ..).mp run
      have prep : takeoverSweepAccounts dex vaultPfl vaultAuthPda vaultFeeTok mint dexVault tokProg s2 =
          .ok accs7 w7 := by
        simp only [takeoverSweepAccounts, bind_ok_iff, pure_ok_iff]
        exact ⟨accs7, w, alloc, (), w1, p1, (), w2, p2, (), w3, p3, (), w4, p4,
          (), w5, p5, (), w6, p6, (), w7, p7, rfl, rfl⟩
      obtain ⟨_, s3, sweep, finish⟩ := (bind_ok_iff ..).mp run
      have hFr0 : MemStackOr s g₁₀ (fun _ => False) := by svm_frame_close
      have hHdl0 : g₁₀.cpiHandler = s.cpiHandler := by
        simp only [*]
        exact gapHandler
      have hLk0 : g₁₀.linkedCalleeProgs = s.linkedCalleeProgs := by
        simp only [*]
        exact gapLinked
      refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, gap, _, _, postFee,
        g, g₁₀, s1, s2, s3, entry, hreq_30, hreq_24, gapRun, gapFrame, hpvLegRawByMid,
        rfl, prefixStack, trailing, pointers, hFr0, hHdl0, hLk0, hreq_32, liquidate, feeRun,
        Or.inl ⟨hGt, accs7, w7, prep, sweep⟩, ?_⟩
      simp only [hGt, ite_true]
      exact finish
    · rename_i hNotGt
      have hFr0 : MemStackOr s g₁₀ (fun _ => False) := by svm_frame_close
      have hHdl0 : g₁₀.cpiHandler = s.cpiHandler := by
        simp only [*]
        exact gapHandler
      have hLk0 : g₁₀.linkedCalleeProgs = s.linkedCalleeProgs := by
        simp only [*]
        exact gapLinked
      refine ⟨vault, vaultPfl, percProg, vaultFeeTok, victimPfl, _, _, _, _, gap, _, _, postFee,
        g, g₁₀, s1, s2, s2, entry, hreq_30, hreq_24, gapRun, gapFrame, hpvLegRawByMid,
        rfl, prefixStack, trailing, pointers, hFr0, hHdl0, hLk0, hreq_32, liquidate, feeRun,
        Or.inr ⟨hNotGt, rfl⟩, ?_⟩
      simp only [hNotGt, ite_false]
      exact run

/-- Generic slot-header transport across `s2.mem = s1.mem` above `STACK_MEM_HI`. -/
theorem takeover_s2_headers {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {vaultProgId : Pubkey} {hCpi : VerifyCpiHandler}
    {b b' : TxSlotBundle c metas signers ix vaultProgId 13}
    {nd : ∀ i : Fin 13, b'.nonDup i = true} {s0 s1 s2 : SvmState}
    (hS2Ab : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s2.mem x = s1.mem x)
    (hPreAb : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = b'.sPre.mem x)
    (hLens1 : ∀ i, (s1.readU64 ((txSlotLayout c metas signers ix vaultProgId hCpi b.hB).lamportsPtr i + 8)).toNat =
      (txSlotLayout c metas signers ix vaultProgId hCpi b.hB).origLen i)
    (hKeys1 : ∀ i,
      readPubkey s1 (AccountView.keyPtr ((txSlotLayout c metas signers ix vaultProgId hCpi b.hB).slotPtr i)) =
      readPubkey s0 (AccountView.keyPtr ((txSlotLayout c metas signers ix vaultProgId hCpi b.hB).slotPtr i)))
    (hOwners1 : ∀ i, readPubkey s1 ((txSlotLayout c metas signers ix vaultProgId hCpi b.hB).ownerPtr i) =
      readPubkey s0 ((txSlotLayout c metas signers ix vaultProgId hCpi b.hB).ownerPtr i)) :
    let L := txSlotLayout c metas signers ix vaultProgId hCpi b.hB
    let idx (j : Fin 13) : OriginalSlotIndex (txAccSpecs c metas signers) :=
      ⟨⟨j.val, by rw [txAccSpecs_length]
                  exact Nat.lt_of_lt_of_le j.isLt b'.hLen⟩, b'.hNonDup j (nd j)⟩
    (∀ i, (s2.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i) ∧
    (∀ j : Fin 13, readPubkey s2 (AccountView.keyPtr (L.slotPtr (idx j))) = b.key j) ∧
    readPubkey s2 (L.ownerPtr (idx 9)) = (b'.acct 9).owner := by
  intro L idx
  have hLEq : L = txSlotLayout c metas signers ix vaultProgId hCpi b.hB := rfl
  rw [← hLEq] at hLens1 hKeys1 hOwners1
  have hPk2 {p : Ptr} (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64) :
      readPubkey s2 p = readPubkey s1 p :=
    readPubkey_eq_of_memEqRange hHi fun x hx => hS2Ab x (by
      unfold inSpan at hx
      omega)
  refine ⟨fun i => ?_, fun j => ?_, ?_⟩
  · have hF := L.fits i
    have hL := L.lengthPtr_toNat i
    have hA := L.above i
    rw [readU64_eq_of_memEqRange (by omega) fun x hx => hS2Ab x (by
      unfold inSpan at hx
      change _ ≤ _ ∧ _ < _ + (8 : Nat) at hx
      omega)]
    exact hLens1 i
  · have hF := L.fits (idx j)
    have hA := L.above (idx j)
    have hKP : (AccountView.keyPtr (L.slotPtr (idx j))).toNat = (L.slotPtr (idx j)).toNat + 8 :=
      u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
    rw [hPk2 (by omega) (by omega), hKeys1 (idx j)]
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hPreAb x (by
      unfold inSpan at hx
      omega)).trans (b'.slot_info (nd j)).2.2.2.1
  · have hF := L.fits (idx 9)
    have hA := L.above (idx 9)
    have hOP := L.ownerPtr_toNat (idx 9)
    rw [hPk2 (by omega) (by omega), hOwners1 (idx 9)]
    exact (readPubkey_eq_of_memEqRange (by omega) fun x hx => hPreAb x (by
      unfold inSpan at hx
      omega)).trans (b'.slot_info (nd 9)).2.2.2.2.1

#print axioms takeover_handler_bound_phases
#print axioms takeover_s2_headers

end Percolator.Verify.TypedVaultLpTakeoverBind

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverBind."
