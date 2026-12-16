import Percolator.Verify.TypedVaultQueueCpiTakeoverReadback
import LeanSVM.Verify.Hygiene

/-!
Mid-phase bridge for compiled `PercolatorVault.dispatch` Op 4 (`VaultTakeoverLiquidate`):
combines `pvCheckTakeoverFee` (`s1 → s2`) and the optional keeper-fee sweep
(`takeoverSweepAccounts` + `cpiVaultTransfer7`, `s2 → s3`) under `AuthenticCpi`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiTakeoverMid

open LeanSVM LeanSVM.Verify LeanSVM.Verify.TxCommitFrame LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.PercolatorVault
open Percolator.Verify.AbstractShareLedgerTrace Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.AbstractShareLedgerVaultTakeover Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit
open Percolator.Verify.TypedVaultQueueCpiTakeoverGeomHelpers
open Percolator.Verify.TypedVaultQueueCpiTakeoverSweep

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
  obtain ⟨feeFrame, feeStack⟩ := takeover_fee_check_stack (by omega) (by omega) feeRun
  have feeCfg := takeover_fee_config (b.slotPtr 5) (b.dataPtr 4) mid gap preFee preRaw s1 postFee s2 feeRun
  have hFeeMem (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : s2.mem x = s1.mem x :=
    mem_above_of_memStackOr feeFrame x hx
  have hF9 := L.fits (idx 9)
  have hD9 := L.dataPtr_toNat (idx 9)
  have hAb9 := L.above (idx 9)
  have hAb0 := L.above (idx 0)
  have hO9 := L.ownerPtr_toNat (idx 9)
  have hL9 := L.lamportsPtr_toNat (idx 9)
  have hL98 : (L.lamportsPtr (idx 9) + 8).toNat = (L.lamportsPtr (idx 9)).toNat + 8 :=
    u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
  have hPkS2 (off : Ptr) (hO : off.toNat + 32 ≤ PflOff.size.toNat) :
      readPubkey s2 (L.dataPtr (idx 9) + off) = readPubkey s1 (L.dataPtr (idx 9) + off) := by
    have : PflOff.size.toNat = 976 := rfl
    have hAdd := u64_add_toNat_noWrap (a := L.dataPtr (idx 9)) (b := off) (by omega)
    exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hFeeMem x (by unfold inSpan at hx
                    omega)
  have hS2Own : readPubkey s2 (L.ownerPtr (idx 9)) = percProgId :=
    (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
      hFeeMem x (by unfold inSpan at hx
                    omega)).trans hLiqOwn
  have hS2Len : s2.readU64 (L.lamportsPtr (idx 9) + 8) = PflOff.size :=
    (readU64_eq_of_memEqRange (by omega) fun x hx =>
      hFeeMem x (by unfold inSpan at hx
                    omega)).trans hLiqLen
  have hS2Mag : s2.readU32 (L.dataPtr (idx 9) + PflOff.magic) = s0.readU32 (L.dataPtr (idx 9) + PflOff.magic) :=
    (readU32_eq_of_memEqRange (by rw [show PflOff.magic = 0 from rfl, u64_add_0]
                                  omega) fun x hx =>
      hFeeMem x (by unfold inSpan at hx
                    rw [show PflOff.magic = 0 from rfl, u64_add_0] at hx
                    omega)).trans hLiqMag
  have hS2Dex : readPubkey s2 (L.dataPtr (idx 9) + PflOff.dex) = readPubkey s0 (L.dataPtr (idx 9) + PflOff.dex) :=
    (hPkS2 PflOff.dex (by decide)).trans hLiqDex
  have hS2Owner : readPubkey s2 (L.dataPtr (idx 9) + PflOff.owner) = readPubkey s0 (L.dataPtr (idx 9) + PflOff.owner) :=
    (hPkS2 PflOff.owner (by decide)).trans hLiqOwner
  have hS2Ctx : readPubkey s2 (L.dataPtr (idx 9) + PflOff.matcherCtx) =
      readPubkey s0 (L.dataPtr (idx 9) + PflOff.matcherCtx) :=
    (hPkS2 PflOff.matcherCtx (by decide)).trans hLiqCtx
  have hS2U64 (off : Ptr) (hO : off.toNat + 8 ≤ PflOff.size.toNat) :
      s2.readU64 (L.dataPtr (idx 9) + off) = s1.readU64 (L.dataPtr (idx 9) + off) := by
    have : PflOff.size.toNat = 976 := rfl
    have hAdd := u64_add_toNat_noWrap (a := L.dataPtr (idx 9)) (b := off) (by omega)
    exact readU64_eq_of_memEqRange (by omega) fun x hx => hFeeMem x (by unfold inSpan at hx
                                                                        omega)
  have hS2Cap := hS2U64 PflOff.capital (by decide)
  have hS2Lock := hS2U64 PflOff.totalLockedMm (by decide)
  rcases sweep with ⟨_, accs7, u, sweepPrep, deposit⟩ | ⟨_, rfl⟩
  · have low2 := feeStack.1
    have high2 := feeStack.2
    obtain ⟨sweepFrame, sweepStack, sweepPtrs⟩ := takeover_sweep_accounts_stack (by omega) (by omega) sweepPrep
    have sweepCfg := takeover_sweep_config (b.slotPtr 2) (b.slotPtr 9) (b.slotPtr 10) (b.slotPtr 5)
      (b.slotPtr 6) (b.slotPtr 7) (b.slotPtr 8) s2 accs7 u sweepPrep
    have lowU := sweepStack.1
    have highU := sweepStack.2
    have hUMem (x : Ptr) (hx : STACK_MEM_HI.toNat ≤ x.toNat) : u.mem x = s2.mem x :=
      mem_above_of_memStackOr sweepFrame x hx
    have hSwMap : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48] : List UInt64), ∃ i, u.readU64 (accs7 + k) = L.slotPtr i := by
      intro k hk
      have hM : u.readU64 (accs7 + k) ∈
          ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun j => u.readU64 (accs7 + j)) :=
        List.mem_map.mpr ⟨k, hk, rfl⟩
      rw [sweepPtrs] at hM
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with h | h | h | h | h | h | h
      · exact ⟨idx 2, h⟩
      · exact ⟨idx 9, h⟩
      · exact ⟨idx 10, h⟩
      · exact ⟨idx 5, h⟩
      · exact ⟨idx 6, h⟩
      · exact ⟨idx 7, h⟩
      · exact ⟨idx 8, h⟩
    have hSlotIdx (i j : OriginalSlotIndex b.specs) (hEq : L.slotPtr i = L.slotPtr j) : i.val.val = j.val.val :=
      congrArg (fun z => z.val.val) (layout_slotPtr_inj hEq)
    have hSlotFin (a b' : Fin 13) (hEq : b.slotPtr a.val = b.slotPtr b'.val) : a.val = b'.val :=
      hSlotIdx (idx a) (idx b') hEq
    have hSwNd : (([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs7 + k))).Nodup := by
      rw [sweepPtrs]
      have hNe (a b' : Fin 13) (hne : a ≠ b') : b.slotPtr a.val ≠ b.slotPtr b'.val :=
        fun h => hne (Fin.ext (hSlotFin a b' h))
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hNe 2 9 (by decide), hNe 2 10 (by decide), hNe 2 5 (by decide), hNe 2 6 (by decide),
          hNe 2 7 (by decide), hNe 2 8 (by decide)⟩,
        ⟨hNe 9 10 (by decide), hNe 9 5 (by decide), hNe 9 6 (by decide), hNe 9 7 (by decide), hNe 9 8 (by decide)⟩,
        ⟨hNe 10 5 (by decide), hNe 10 6 (by decide), hNe 10 7 (by decide), hNe 10 8 (by decide)⟩,
        ⟨hNe 5 6 (by decide), hNe 5 7 (by decide), hNe 5 8 (by decide)⟩,
        ⟨hNe 6 7 (by decide), hNe 6 8 (by decide)⟩, hNe 7 8 (by decide)⟩
    have hSwNot0 : L.slotPtr (idx 0) ∉
        ([0, 8, 16, 24, 32, 40, 48] : List UInt64).map (fun k => u.readU64 (accs7 + k)) := by
      rw [sweepPtrs]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h | h)
      · exact absurd (hSlotFin 0 2 h) (by decide)
      · exact absurd (hSlotFin 0 9 h) (by decide)
      · exact absurd (hSlotFin 0 10 h) (by decide)
      · exact absurd (hSlotFin 0 5 h) (by decide)
      · exact absurd (hSlotFin 0 6 h) (by decide)
      · exact absurd (hSlotFin 0 7 h) (by decide)
      · exact absurd (hSlotFin 0 8 h) (by decide)
    have hSwLens (i : OriginalSlotIndex b.specs) : (u.readU64 (L.lamportsPtr i + 8)).toNat = L.origLen i := by
      have hFi := L.fits i
      have hLi := L.lamportsPtr_toNat i
      have hL8 : (L.lamportsPtr i + 8).toNat = (L.lamportsPtr i).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      have h1 : u.readU64 (L.lamportsPtr i + 8) = s1.readU64 (L.lamportsPtr i + 8) :=
        readU64_eq_of_memEqRange (by omega) fun x hx =>
          (hUMem x (by unfold inSpan at hx
                       have := L.above i
                       omega)).trans (hFeeMem x (by unfold inSpan at hx
                                                    have := L.above i
                                                    omega))
      rw [h1, hLiqLens i]
      exact hLens0 i
    have hSwKey (i : OriginalSlotIndex b.specs) :
        readPubkey u (AccountView.keyPtr (L.slotPtr i)) = readPubkey s0 (AccountView.keyPtr (L.slotPtr i)) := by
      have hFi := L.fits i
      have hKP : (AccountView.keyPtr (L.slotPtr i)).toNat = (L.slotPtr i).toNat + 8 :=
        u64_add_ofNat_toNat_noWrap (k := 8) (by omega)
      exact (readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        (hUMem x (by unfold inSpan at hx
                     have := L.above i
                     omega)).trans (hFeeMem x (by unfold inSpan at hx
                                                  have := L.above i
                                                  omega))).trans (hLiqKeys i)
    have hSw0 : u.readU64 (accs7 + 0) = L.slotPtr (idx 2) := by
      have h0 : u.readU64 (accs7 + 0) = b.slotPtr 2 := by
        have := congrArg List.head? sweepPtrs
        simpa using this
      exact h0
    have hSw8 : u.readU64 (accs7 + 8) = L.slotPtr (idx 9) := by
      have h1 : u.readU64 (accs7 + 8) = b.slotPtr 9 := by
        have := congrArg (fun l => l[1]?) sweepPtrs
        simpa using this
      exact h1
    have hF11 := L.fits (idx 11)
    obtain ⟨hSwOut, hSwOwn, hSwLen, hSwMag, hSwDex, hSwOwner, hSwCtx, hSwCap, hSwLock, _⟩ :=
      takeover_sweep_cpi_authentic (L := L) (i0 := idx 0) (i9 := idx 9)
        (sweepCfg.1.trans (feeCfg.1.trans hCpi1))
        (by omega) (by omega) ⟨L.above (idx 11), by omega⟩
        ((hSwKey (idx 11)).trans hProg0)
        hSw8 (by rw [hSw0, hSwKey (idx 2), hSwKey (idx 9)]
                 exact hDistinctKeys (idx 2) (idx 9) (by intro h
                                                         have hv := congrArg (fun z => z.val.val) h
                                                         change 2 = 9 at hv
                                                         omega))
        hSwMap hSwNd hSwNot0 hSwLens deposit
    have hPkU (off : Ptr) (hO : off.toNat + 32 ≤ PflOff.size.toNat) :
        readPubkey u (L.dataPtr (idx 9) + off) = readPubkey s2 (L.dataPtr (idx 9) + off) := by
      have : PflOff.size.toNat = 976 := rfl
      have hAdd := u64_add_toNat_noWrap (a := L.dataPtr (idx 9)) (b := off) (by omega)
      exact readPubkey_eq_of_memEqRange (by omega) fun x hx =>
        hUMem x (by unfold inSpan at hx
                    omega)
    have hUU64 (off : Ptr) (hO : off.toNat + 8 ≤ PflOff.size.toNat) :
        u.readU64 (L.dataPtr (idx 9) + off) = s2.readU64 (L.dataPtr (idx 9) + off) := by
      have : PflOff.size.toNat = 976 := rfl
      have hAdd := u64_add_toNat_noWrap (a := L.dataPtr (idx 9)) (b := off) (by omega)
      exact readU64_eq_of_memEqRange (by omega) fun x hx => hUMem x (by unfold inSpan at hx
                                                                        omega)
    refine ⟨fun x hx => by
        have hx' : (L.slotPtr (idx 0)).toNat ≤ x.toNat ∧
            x.toNat < (L.slotPtr (idx 0)).toNat + (88 + L.origLen (idx 0)) := hx
        exact (hSwOut x hx'.1 (by omega)).trans
          ((hUMem x (by omega)).trans ((hFeeMem x (by omega)).trans (hLiq0 x hx))),
      hSwOwn, hSwLen,
      hSwMag.trans ((readU32_eq_of_memEqRange (by rw [show PflOff.magic = 0 from rfl, u64_add_0]
                                                  omega) fun x hx =>
        hUMem x (by unfold inSpan at hx
                    rw [show PflOff.magic = 0 from rfl, u64_add_0] at hx
                    omega)).trans hS2Mag),
      hSwDex.trans ((hPkU PflOff.dex (by decide)).trans hS2Dex),
      hSwOwner.trans ((hPkU PflOff.owner (by decide)).trans hS2Owner),
      hSwCtx.trans ((hPkU PflOff.matcherCtx (by decide)).trans hS2Ctx),
      by change (s1.readU64 (L.dataPtr (idx 9) + PflOff.capital)).toNat ≤ _
         rw [← hS2Cap, ← hUU64 PflOff.capital (by decide)]
         exact hSwCap,
      hSwLock.trans ((hUU64 PflOff.totalLockedMm (by decide)).trans hS2Lock)⟩
  · exact ⟨fun x hx => by
      have hx' : (L.slotPtr (idx 0)).toNat ≤ x.toNat ∧
          x.toNat < (L.slotPtr (idx 0)).toNat + (88 + L.origLen (idx 0)) := hx
      exact (hFeeMem x (by omega)).trans (hLiq0 x hx),
      hS2Own, hS2Len, hS2Mag, hS2Dex, hS2Owner, hS2Ctx, by
        change (s1.readU64 (L.dataPtr (idx 9) + PflOff.capital)).toNat ≤
          (s3.readU64 (L.dataPtr (idx 9) + PflOff.capital)).toNat
        rw [hS2Cap]
        exact Nat.le_refl _, hS2Lock⟩

end Percolator.Verify.TypedVaultQueueCpiTakeoverMid

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiTakeoverMid."
