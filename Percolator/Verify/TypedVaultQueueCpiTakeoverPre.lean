import Percolator.Verify.TypedVaultQueueCpiTakeoverGeom
import Percolator.Verify.TypedVaultQueueCpiTakeoverSweep
import Percolator.Verify.TypedVaultQueueCpiDepKeys
import Percolator.Verify.TypedVaultQueueCpiCommitAux
import LeanSVM.Verify.Hygiene

/-!
Pre-CPI and finish-phase helpers for compiled `PercolatorVault.dispatch` Op 4
(`handleVaultTakeoverLiquidate`) under `serializeTxWithLinkedCpi`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverPre

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.TypedOpenOwnerScopedNi
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultOps
open Percolator.Verify.TypedShareLedgerVaultTakeover Percolator.Verify.TypedShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedVaultLpDelta Percolator.Verify.TypedVaultQueueNiSteps
open Percolator.Verify.TypedVaultQueueNiReadback Percolator.Verify.TypedVaultQueueLiveMath
open Percolator.Verify.TypedVaultQueueCpiDepKeys Percolator.Verify.TypedVaultQueueCpiCommitAux

/-- Dispatches opcode 4 from `PercolatorVault.dispatch` directly to `handleVaultTakeoverLiquidate`. -/
theorem takeover_dispatch_to_handler {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} {hCpi : VerifyCpiHandler} {linked : List (List UInt8)}
    {post : SvmState} (bounds : AgaveTxBounds c metas sg ix) (hIx : 0 < ix.size)
    (hOp : byteArrayRead ix 0 = 4)
    (run : PercolatorVault.dispatch ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post) :
    handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked) = .ok () post := by
  have hVL := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := progId) bounds
  have hB0 : (serializeTxWithLinkedCpi c metas sg ix progId hCpi linked).readU8
      (afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8) = 4 := by
    have hRd := ChainLiveness.serializeTx_ix_readU8 c metas sg ix progId bounds 0 hIx
    simp only [show UInt64.ofNat 0 = 0 from rfl, u64_add_0, hOp] at hRd
    exact hRd
  unfold PercolatorVault.dispatch at run
  rw [bind_ok_iff] at run
  obtain ⟨⟨_, _, slice, _⟩, s1, hParse, run⟩ := run
  have hPEq := SvmStep.ok.inj (hParse.symm.trans hVL.parseIxOnly_valid)
  have hSlEq : slice = ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs c metas sg) + 8, UInt64.ofNat ix.size⟩ :=
    congrArg (fun p => p.2.2.1) hPEq.1
  cases hPEq.2
  rw [hSlEq, bind_ok_iff] at run
  obtain ⟨_, s2, hReq, run⟩ := run
  cases ((require_ok_iff ..).mp hReq).2
  rw [bind_ok_iff] at run
  obtain ⟨op, s3, hLd, run⟩ := run
  unfold loadU8 at hLd
  have hL := SvmStep.ok.inj hLd
  cases hL.2.symm
  have hOpEq : op = 4 := by
    rw [← hL.1, u64_add_0]
    exact hB0
  subst hOpEq
  exact run

/-- Extracts the `percProg` and `vaultPfl` key bindings checked at the top of Op 4. -/
theorem takeover_handler_pinned_keys {input : Ptr} {s t : SvmState}
    {v0 pfl0 perc0 fee0 victim0 : AccountView}
    (entry : TakeoverEntry input s v0 pfl0 perc0 fee0 victim0)
    (run : handleVaultTakeoverLiquidate input s = .ok () t) :
    readPubkey s (AccountView.keyPtr perc0) = readPubkey s (AccountView.dataPtr v0 + PvOff.percProg) ∧
    readPubkey s (AccountView.keyPtr pfl0) = readPubkey s (AccountView.dataPtr v0 + PvOff.vaultPortfolio) := by
  unfold handleVaultTakeoverLiquidate at run
  svm_symexec run using [checkPvVault, PercolatorVault.requireNonDup, checkSplTokenProg, pvPubkeyIsZero]
  have hP := (SvmStep.ok.inj (hparse.symm.trans entry.parsed)).1
  have hvEq : vault = v0 := congrArg (fun p => p.2.1) hP
  subst hvEq
  have h1 := (SvmStep.ok.inj (hcursor.symm.trans entry.cursor0)).1
  subst h1
  have h2 := (SvmStep.ok.inj (hcursor_1.symm.trans entry.cursor1)).1
  subst h2
  have h3 := (SvmStep.ok.inj (hcursor_2.symm.trans entry.cursor2)).1
  subst h3
  have h4 := (SvmStep.ok.inj (hcursor_3.symm.trans entry.cursor3)).1
  subst h4
  have h5 := (SvmStep.ok.inj (hcursor_4.symm.trans entry.cursor4)).1
  subst h5
  have h6 := (SvmStep.ok.inj (hcursor_5.symm.trans entry.cursor5)).1
  subst h6
  have h7 := (SvmStep.ok.inj (hcursor_6.symm.trans entry.cursor6)).1
  subst h7
  have h8 := (SvmStep.ok.inj (hcursor_7.symm.trans entry.cursor7)).1
  subst h8
  have h9 := (SvmStep.ok.inj (hcursor_8.symm.trans entry.cursor8)).1
  subst h9
  have h10 := (SvmStep.ok.inj (hcursor_9.symm.trans entry.cursor9)).1
  subst h10
  have h11 := (SvmStep.ok.inj (hcursor_10.symm.trans entry.cursor10)).1
  subst h11
  exact ⟨by assumption, by assumption⟩

/-- Extracts the 13-slot `TxSlotBundle` from `TakeoverEntry` on `serializeTxWithLinkedCpi`. -/
theorem takeover_entry_bundle_linked {progId : Pubkey} {c : Chain}
    {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {hCpi : VerifyCpiHandler}
    {linked : List (List UInt8)} {vault pfl perc fee victim : AccountView}
    (bounds : AgaveTxBounds c metas signers ix)
    (entry : TakeoverEntry ACC_MEM_LO (serializeTxWithLinkedCpi c metas signers ix progId hCpi linked)
      vault pfl perc fee victim) :
    ∃ b : TxSlotBundle c metas signers ix progId 13,
      (∀ i, b.nonDup i = true) ∧
      [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
        entry.token, pfl, entry.auth, perc, entry.feed] = (List.range 13).map b.slotPtr ∧
      entry.count.toNat = metas.length := by
  have valid := validInput_linkedCpi (hCpi := hCpi) (linked := linked) (progId := progId) bounds
  have fields := (SvmStep.ok.inj (entry.parsed.symm.trans valid.parseIxOnly_valid)).1
  have countEq := congrArg Prod.fst fields
  have vaultEq := congrArg (fun p => p.2.1) fields
  dsimp only at countEq vaultEq
  have count : entry.count.toNat = metas.length := by
    rw [countEq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt valid.lenLt64, txAccSpecs_length]
  have enough : 13 ≤ (txAccSpecs c metas signers).length := by
    have le := UInt64.le_iff_toNat_le.mp entry.enough.1
    change 13 ≤ entry.count.toNat at le
    rw [count, ← txAccSpecs_length] at le
    exact le
  have hStep {i : Nat} (hi : i < (txAccSpecs c metas signers).length) {a a' : AccountView}
      (ha : a = accPtr ACC_MEM_LO (txAccSpecs c metas signers) i)
      (hCur : AccountView.nextCursor a (serializeTxWithLinkedCpi c metas signers ix progId hCpi linked) =
        .ok a' (serializeTxWithLinkedCpi c metas signers ix progId hCpi linked)) :
      a' = accPtr ACC_MEM_LO (txAccSpecs c metas signers) (i + 1) := by
    rw [ha, valid.nextCursor_at hi] at hCur
    exact (SvmStep.ok.inj hCur).1.symm
  have e0 : vault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 0 := vaultEq
  have e1 : entry.amm = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 1 := hStep (by omega) e0 entry.cursor0
  have e2 : entry.dex = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 2 := hStep (by omega) e1 entry.cursor1
  have e3 : entry.market = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 3 := hStep (by omega) e2 entry.cursor2
  have e4 : victim = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 4 := hStep (by omega) e3 entry.cursor3
  have e5 : fee = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 5 := hStep (by omega) e4 entry.cursor4
  have e6 : entry.mint = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 6 := hStep (by omega) e5 entry.cursor5
  have e7 : entry.dexVault = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 7 := hStep (by omega) e6 entry.cursor6
  have e8 : entry.token = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 8 := hStep (by omega) e7 entry.cursor7
  have e9 : pfl = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 9 := hStep (by omega) e8 entry.cursor8
  have e10 : entry.auth = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 10 := hStep (by omega) e9 entry.cursor9
  have e11 : perc = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 11 := hStep (by omega) e10 entry.cursor10
  have e12 : entry.feed = accPtr ACC_MEM_LO (txAccSpecs c metas signers) 12 := hStep (by omega) e11 entry.cursor11
  have markers := entry.markers
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12] at markers
  let b : TxSlotBundle c metas signers ix progId 13 := {
    hB := bounds
    hLen := by simpa only [txAccSpecs_length] using enough
    hNonDup := by
      intro i _
      apply nonDup_of_marker_on_validInput valid
      apply markers
      have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
          i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨ i.val = 12 := by
        omega
      rcases cases with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
      all_goals simp [eq] }
  refine ⟨b, fun _ => rfl, ?_, count⟩
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]
  rfl

/-- Op 4's finish block ONLY writes `PvOff.totalTakeoverCount` and `PvOff.totalTakeoverFees`
in `vault.dataPtr` (16 bytes total), preserving all other memory. -/
theorem takeover_finish_preserves {vault pfl : AccountView} {postFee preFee : UInt64} {s3 post : SvmState}
    (hVNW : (AccountView.dataPtr vault).toNat + PvOff.size.toNat < 2 ^ 64)
    (hFinish : (do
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
      SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) s3 = .ok () post) :
    ∀ x : Ptr, ¬ inSpan (AccountView.dataPtr vault + PvOff.totalTakeoverCount) 8 x →
      ¬ inSpan (AccountView.dataPtr vault + PvOff.totalTakeoverFees) 8 x → post.mem x = s3.mem x := by
  have hO1 : PvOff.totalTakeoverCount.toNat + 8 ≤ PvOff.size.toNat := by decide
  have hO2 : PvOff.totalTakeoverFees.toNat + 8 ≤ PvOff.size.toNat := by decide
  have h1 : (AccountView.dataPtr vault + PvOff.totalTakeoverCount).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  have h2 : (AccountView.dataPtr vault + PvOff.totalTakeoverFees).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega)]
    omega
  rw [bind_ok_iff] at hFinish
  obtain ⟨isW, s4, hIsW, hBody⟩ := hFinish
  have hS4 : s4 = s3 := by
    unfold AccountView.isWritable at hIsW
    svm_symexec hIsW
    exact hpost
  subst s4
  have hPureTail {u : SvmState}
      (h : (do
        let postCap ← loadU64 pfl.dataPtr PflOff.capital
        let postLock ← loadU64 pfl.dataPtr PflOff.totalLockedMm
        let postIm ← loadU64 pfl.dataPtr PflOff.totalIm
        let postEq ← checkedAdd64 postCap postLock
        SolanaM.require (postIm <= postEq / 10) VErr.imCapExceeded) u = .ok () post) :
      post = u := by
    unfold loadU64 checkedAdd64 SolanaM.require at h
    svm_symexec h
    rw [bind_ok_iff] at h
    obtain ⟨_, sA, hA, hB⟩ := h
    split at hA
    · cases hA
      rw [bind_ok_iff] at hB
      obtain ⟨_, sB, hC, hD⟩ := hB
      cases hC
      split at hD
      · cases hD
        rfl
      · cases hD
    · cases hA
  intro x hx1 hx2
  cases isW
  · simp only [Bool.false_eq_true, ↓reduceIte] at hBody
    rw [hPureTail hBody]
  · simp only [↓reduceIte] at hBody
    rw [bind_ok_iff] at hBody
    obtain ⟨v1, s5, hLd1, hBody⟩ := hBody
    have hS5 : s5 = s3 := by
      unfold loadU64 at hLd1
      exact (SvmStep.ok.inj hLd1).2.symm
    subst s5
    rw [bind_ok_iff] at hBody
    obtain ⟨_, s6, hSt1, hBody⟩ := hBody
    unfold storeU64 at hSt1
    have hS6 : s6 = s3.writeU64 (AccountView.dataPtr vault + PvOff.totalTakeoverCount)
        (PercolatorVault.satAdd64 v1 1) :=
      (SvmStep.ok.inj hSt1).2.symm
    subst s6
    rw [bind_ok_iff] at hBody
    obtain ⟨v2, s7, hLd2, hBody⟩ := hBody
    have hS7 : s7 = s3.writeU64 (AccountView.dataPtr vault + PvOff.totalTakeoverCount)
        (PercolatorVault.satAdd64 v1 1) := by
      unfold loadU64 at hLd2
      exact (SvmStep.ok.inj hLd2).2.symm
    subst s7
    rw [bind_ok_iff] at hBody
    obtain ⟨_, s8, hSt2, hTail⟩ := hBody
    unfold storeU64 at hSt2
    have hS8 : s8 = (s3.writeU64 (AccountView.dataPtr vault + PvOff.totalTakeoverCount)
        (PercolatorVault.satAdd64 v1 1)).writeU64 (AccountView.dataPtr vault + PvOff.totalTakeoverFees)
        (PercolatorVault.satAdd64 v2 (if postFee > preFee then postFee - preFee else 0)) :=
      (SvmStep.ok.inj hSt2).2.symm
    subst s8
    rw [hPureTail hTail]
    exact (mem_writeU64_outside_span _ _ _ _ h2 hx2).trans (mem_writeU64_outside_span _ _ _ _ h1 hx1)

end Percolator.Verify.TypedVaultQueueCpiTakeoverPre

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverPre."
