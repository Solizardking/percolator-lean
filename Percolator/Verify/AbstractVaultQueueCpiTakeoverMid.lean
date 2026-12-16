import Percolator.Verify.AbstractVaultQueueCpiTakeoverReadback
import LeanSVM.Verify.Hygiene

/-!
Mid-phase bridge for compiled `PercolatorVault.dispatch` Op 4 (`VaultTakeoverLiquidate`):
combines `pvCheckTakeoverFee` (`s1 → s2`) and the optional keeper-fee sweep
(`takeoverSweepAccounts` + `cpiVaultTransfer7`, `s2 → s3`) under `AuthenticCpi`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultQueueCpiTakeoverMid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.AbstractVaultQueueCpiTakeoverSweep

theorem mem_above_of_memStackOr {s0 s1 : SvmState} (h : MemStackOr s0 s1 (fun _ => False))
    (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : s1.mem x = s0.mem x :=
  h x (fun hIn => hIn.elim (by omega) False.elim)

theorem layout_slotPtr_inj {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι} {i j : ι}
    (h : L.slotPtr i = L.slotPtr j) : i = j := by
  by_cases hEq : i = j
  · exact hEq
  · have hd := L.disjoint i j hEq
    have hEqN := congrArg UInt64.toNat h
    omega

/-- Combines Op 4's fee-check (`s1 → s2`) and optional Op 6 keeper-fee sweep (`s2 → s3`). -/
theorem takeover_sweep_phase {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {percProgId : Pubkey}
    (b : TxSlotBundle c metas sg ix progId 13) (nd : ∀ i, b.nonDup i = true)
    {s0 s1 s2 s3 : SvmState} {mid gap preFee preRaw postFee vk : UInt64} {bump : UInt8}
    (hRoom1 : 2000 ≤ s1.stackSp.toNat) (hHi1 : s1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hCpi1 : s1.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hProg0 : readPubkey s0 (AccountView.keyPtr (b.slotPtr 11)) = percProgId)
    (hDistinctKeys : ∀ i j : OriginalSlotIndex b.specs, i ≠ j →
      readPubkey s0 (AccountView.keyPtr ((originalSlotLayoutOfValid b.validInput).slotPtr i)) ≠
      readPubkey s0 (AccountView.keyPtr ((originalSlotLayoutOfValid b.validInput).slotPtr j)))
    (hLens0 : ∀ i : OriginalSlotIndex b.specs,
      (s0.readU64 ((originalSlotLayoutOfValid b.validInput).lamportsPtr i + 8)).toNat =
        (originalSlotLayoutOfValid b.validInput).origLen i)
    (hLiq0 : ∀ x : Ptr, inSpanNat (b.slotPtr 0)
      (88 + (originalSlotLayoutOfValid b.validInput).origLen
        ⟨⟨0, by rw [TxSlotBundle.specs, txAccSpecs_length]
                have := b.hLen
                omega⟩, b.hNonDup 0 (nd 0)⟩) x → s1.mem x = s0.mem x)
    (hLiqOwn : readPubkey s1 (b.slotPtr 9 + ABI.accOwnerOffset) = percProgId)
    (hLiqLen : s1.readU64 (b.slotPtr 9 + ABI.accLamportsOffset + 8) = PflOff.size)
    (hLiqMag : s1.readU32 (b.dataPtr 9 + PflOff.magic) = s0.readU32 (b.dataPtr 9 + PflOff.magic))
    (hLiqDex : readPubkey s1 (b.dataPtr 9 + PflOff.dex) = readPubkey s0 (b.dataPtr 9 + PflOff.dex))
    (hLiqOwner : readPubkey s1 (b.dataPtr 9 + PflOff.owner) = readPubkey s0 (b.dataPtr 9 + PflOff.owner))
    (hLiqCtx : readPubkey s1 (b.dataPtr 9 + PflOff.matcherCtx) = readPubkey s0 (b.dataPtr 9 + PflOff.matcherCtx))
    (hLiqLens : ∀ i : OriginalSlotIndex b.specs,
      s1.readU64 ((originalSlotLayoutOfValid b.validInput).lamportsPtr i + 8) =
      s0.readU64 ((originalSlotLayoutOfValid b.validInput).lamportsPtr i + 8))
    (hLiqKeys : ∀ i : OriginalSlotIndex b.specs,
      readPubkey s1 (AccountView.keyPtr ((originalSlotLayoutOfValid b.validInput).slotPtr i)) =
      readPubkey s0 (AccountView.keyPtr ((originalSlotLayoutOfValid b.validInput).slotPtr i)))
    (feeRun : pvCheckTakeoverFee (b.slotPtr 5) (b.dataPtr 4) mid gap preFee preRaw s1 = .ok postFee s2)
    (sweep : (postFee > preFee ∧ ∃ accs7 u,
      takeoverSweepAccounts (b.slotPtr 2) (b.slotPtr 9) (b.slotPtr 10) (b.slotPtr 5)
        (b.slotPtr 6) (b.slotPtr 7) (b.slotPtr 8) s2 = .ok accs7 u ∧
      cpiVaultTransfer7 (b.slotPtr 11) accs7 IxOp.depositCollateral (postFee - preFee) vk bump 1 0 0 u =
        .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) :
    let L := originalSlotLayoutOfValid b.validInput
    let idx0 : OriginalSlotIndex b.specs :=
      ⟨⟨0, by rw [TxSlotBundle.specs, txAccSpecs_length]
              have := b.hLen
              omega⟩, b.hNonDup 0 (nd 0)⟩
    (∀ x : Ptr, inSpanNat (b.slotPtr 0) (88 + L.origLen idx0) x → s3.mem x = s0.mem x) ∧
    readPubkey s3 (b.slotPtr 9 + ABI.accOwnerOffset) = percProgId ∧
    s3.readU64 (b.slotPtr 9 + ABI.accLamportsOffset + 8) = PflOff.size ∧
    s3.readU32 (b.dataPtr 9 + PflOff.magic) = s0.readU32 (b.dataPtr 9 + PflOff.magic) ∧
    readPubkey s3 (b.dataPtr 9 + PflOff.dex) = readPubkey s0 (b.dataPtr 9 + PflOff.dex) ∧
    readPubkey s3 (b.dataPtr 9 + PflOff.owner) = readPubkey s0 (b.dataPtr 9 + PflOff.owner) ∧
    readPubkey s3 (b.dataPtr 9 + PflOff.matcherCtx) = readPubkey s0 (b.dataPtr 9 + PflOff.matcherCtx) ∧
    (s1.readU64 (b.dataPtr 9 + PflOff.capital)).toNat ≤
      (s3.readU64 (b.dataPtr 9 + PflOff.capital)).toNat ∧
    s3.readU64 (b.dataPtr 9 + PflOff.totalLockedMm) =
      s1.readU64 (b.dataPtr 9 + PflOff.totalLockedMm) := by
  let L := originalSlotLayoutOfValid b.validInput
  let idx (j : Fin 13) : OriginalSlotIndex b.specs :=
    ⟨⟨j.val, by rw [TxSlotBundle.specs, txAccSpecs_length]
                exact Nat.lt_of_lt_of_le j.isLt b.hLen⟩, b.hNonDup j (nd j)⟩
  obtain ⟨feeFrame, low2, high2⟩ := takeover_fee_check_stack (by omega) (by omega) feeRun
  have feeCfg := takeover_fee_config (b.slotPtr 5) (b.dataPtr 4) mid gap preFee preRaw s1 postFee s2 feeRun
  have hFeeMem := mem_above_of_memStackOr feeFrame
  have hF9 := L.fits (idx 9)
  have hD9 := L.dataPtr_toNat (idx 9)
  have hAb9 := L.above (idx 9)
  have hAb0 := L.above (idx 0)
  have hO9 := L.ownerPtr_toNat (idx 9)
  have hL9 := L.lamportsPtr_toNat (idx 9)
  have hL98 : (L.lamportsPtr (idx 9) + 8).toNat = (L.lamportsPtr (idx 9)).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hLift {z : SvmState} (h : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → z.mem x = s1.mem x) :
      readPubkey z (L.ownerPtr (idx 9)) = percProgId ∧ z.readU64 (L.lamportsPtr (idx 9) + 8) = PflOff.size ∧
      z.readU32 (L.dataPtr (idx 9) + PflOff.magic) = s0.readU32 (L.dataPtr (idx 9) + PflOff.magic) ∧
      readPubkey z (L.dataPtr (idx 9) + PflOff.dex) = readPubkey s0 (L.dataPtr (idx 9) + PflOff.dex) ∧
      readPubkey z (L.dataPtr (idx 9) + PflOff.owner) = readPubkey s0 (L.dataPtr (idx 9) + PflOff.owner) ∧
      readPubkey z (L.dataPtr (idx 9) + PflOff.matcherCtx) = readPubkey s0 (L.dataPtr (idx 9) + PflOff.matcherCtx) ∧
      z.readU64 (L.dataPtr (idx 9) + PflOff.capital) = s1.readU64 (L.dataPtr (idx 9) + PflOff.capital) ∧
      z.readU64 (L.dataPtr (idx 9) + PflOff.totalLockedMm) = s1.readU64 (L.dataPtr (idx 9) + PflOff.totalLockedMm) := by
    have hAt (off w : Ptr) (hO : off.toNat + w.toNat ≤ 976) :
        (L.dataPtr (idx 9) + off).toNat + w.toNat ≤ 2 ^ 64 ∧ memEqRange z.mem s1.mem (L.dataPtr (idx 9) + off) w := by
      have hAdd := u64_add_toNat_noWrap (a := L.dataPtr (idx 9)) (b := off) (by omega)
      exact ⟨by omega, fun x ⟨_, _⟩ => h x (by omega)⟩
    exact ⟨(readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => h x (by omega)).trans hLiqOwn,
      (readU64_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => h x (by omega)).trans hLiqLen,
      ((hAt PflOff.magic 4 (by decide)).elim readU32_eq_of_memEqRange).trans hLiqMag,
      ((hAt PflOff.dex 32 (by decide)).elim readPubkey_eq_of_memEqRange).trans hLiqDex,
      ((hAt PflOff.owner 32 (by decide)).elim readPubkey_eq_of_memEqRange).trans hLiqOwner,
      ((hAt PflOff.matcherCtx 32 (by decide)).elim readPubkey_eq_of_memEqRange).trans hLiqCtx,
      (hAt PflOff.capital 8 (by decide)).elim readU64_eq_of_memEqRange,
      (hAt PflOff.totalLockedMm 8 (by decide)).elim readU64_eq_of_memEqRange⟩
  rcases sweep with ⟨_, accs7, u, sweepPrep, deposit⟩ | ⟨_, rfl⟩
  · obtain ⟨sweepFrame, ⟨lowU, highU⟩, sweepPtrs⟩ :=
      takeover_sweep_accounts_stack (by omega) (by omega) sweepPrep
    have sweepCfg := takeover_sweep_config (b.slotPtr 2) (b.slotPtr 9) (b.slotPtr 10) (b.slotPtr 5)
      (b.slotPtr 6) (b.slotPtr 7) (b.slotPtr 8) s2 accs7 u sweepPrep
    have hUS1 (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s1.mem x :=
      (mem_above_of_memStackOr sweepFrame x hx).trans (hFeeMem x hx)
    have hPtrs := sweepPtrs
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hPtrs
    obtain ⟨p0, p1, p2, p3, p4, p5, p6⟩ := hPtrs
    have hSwMap : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), ∃ i, u.readU64 (accs7 + k) = L.slotPtr i := by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
      exact ⟨⟨idx 2, p0⟩, ⟨idx 9, p1⟩, ⟨idx 10, p2⟩, ⟨idx 5, p3⟩, ⟨idx 6, p4⟩, ⟨idx 7, p5⟩, ⟨idx 8, p6⟩⟩
    have hSlotNat (j k : Nat) (hj : j < 13) (hk : k < 13) (hEq : b.slotPtr j = b.slotPtr k) : j = k :=
      congrArg (fun z => z.val.val) (layout_slotPtr_inj (L := L) (i := idx ⟨j, hj⟩) (j := idx ⟨k, hk⟩) hEq)
    have hSwNd : (([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs7 + k))).Nodup := by
      rw [sweepPtrs]
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      repeat' apply And.intro
      all_goals exact fun h => absurd (hSlotNat _ _ (by decide) (by decide) h) (by decide)
    have hSwNot0 : L.slotPtr (idx 0) ∉
        ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs7 + k)) := by
      rw [sweepPtrs]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h | h)
      all_goals exact absurd (hSlotNat 0 _ (by decide) (by decide) h) (by decide)
    have hSwLens (i : OriginalSlotIndex b.specs) : (u.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
      have hFi := L.fits i
      have hLi := L.lamportsPtr_toNat i
      have hAi := L.above i
      have hL8 : (L.lamportsPtr i + 8).toNat = (L.lamportsPtr i).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have h1 : u.readU64 (L.lamportsPtr i + 8) = s1.readU64 (L.lamportsPtr i + 8) :=
        readU64_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hUS1 x (by omega)
      rw [h1, hLiqLens i]
      exact hLens0 i
    have hSwKey (i : OriginalSlotIndex b.specs) :
        readPubkey u (AccountView.keyPtr (L.slotPtr i)) = readPubkey s0 (AccountView.keyPtr (L.slotPtr i)) := by
      have hFi := L.fits i
      have hAi := L.above i
      have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x ⟨_, _⟩ => hUS1 x (by omega)).trans (hLiqKeys i)
    have hF11 := L.fits (idx 11)
    obtain ⟨_, _, hMagU, hDexU, hOwnerU, hCtxU, hCapU, hLockU⟩ := hLift hUS1
    obtain ⟨hSwOut, hSwOwn, hSwLen, hSwMag, hSwDex, hSwOwner, hSwCtx, hSwCap, hSwLock, _⟩ :=
      takeover_sweep_cpi_authentic (L := L) (i0 := idx 0) (i9 := idx 9)
        (sweepCfg.1.trans (feeCfg.1.trans hCpi1))
        (by omega) (by omega) ⟨L.above (idx 11), by omega⟩
        ((hSwKey (idx 11)).trans hProg0)
        p1 (by rw [show u.readU64 (accs7 + 0) = L.slotPtr (idx 2) from p0, hSwKey (idx 2), hSwKey (idx 9)]
               exact hDistinctKeys (idx 2) (idx 9) fun h =>
                 absurd (show 2 = 9 from congrArg (fun z => z.val.val) h) (by decide))
        hSwMap hSwNd hSwNot0 hSwLens deposit
    exact ⟨fun x hx => by
        have hx' : (L.slotPtr (idx 0)).toNat ≤ x.toNat ∧
            x.toNat < (L.slotPtr (idx 0)).toNat + (88 + L.origLen (idx 0)) := hx
        exact (hSwOut x hx'.1 (by omega)).trans ((hUS1 x (by omega)).trans (hLiq0 x hx)),
      hSwOwn, hSwLen, hSwMag.trans hMagU, hSwDex.trans hDexU, hSwOwner.trans hOwnerU, hSwCtx.trans hCtxU,
      hCapU ▸ hSwCap, hSwLock.trans hLockU⟩
  · obtain ⟨hOwnS, hLenS, hMagS, hDexS, hOwnerS, hCtxS, hCapS, hLockS⟩ := hLift hFeeMem
    exact ⟨fun x hx => by
        have hx' : (L.slotPtr (idx 0)).toNat ≤ x.toNat ∧
            x.toNat < (L.slotPtr (idx 0)).toNat + (88 + L.origLen (idx 0)) := hx
        exact (hFeeMem x (by omega)).trans (hLiq0 x hx),
      hOwnS, hLenS, hMagS, hDexS, hOwnerS, hCtxS, Nat.le_of_eq (congrArg UInt64.toNat hCapS.symm), hLockS⟩

end Percolator.Verify.AbstractVaultQueueCpiTakeoverMid

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiTakeoverMid."
