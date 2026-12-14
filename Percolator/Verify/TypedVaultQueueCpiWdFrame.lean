import Percolator.Verify.TypedSameSlotPoolVaultWdPre
import Percolator.Verify.TypedVaultQueueNiWithdrawAux
import LeanSVM.Verify.Hygiene

/-!
Pre-CPI frame & cursor lemmas for `PercolatorVault.dispatch` Op 3 (`WithdrawVault`):
slot-0 `[0..240)` & `totalShares` frame preservation, trailing market cursor binding,
instruction-data position above slot 3, and slot-5 capital+lockedMm no-wrap helper.
-/

namespace Percolator.Verify.TypedVaultQueueCpiWdFrame

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.TxCommitFrame
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedShareLedgerTrace Percolator.Verify.TypedShareLedgerVaultWithdraw
open Percolator.Verify.TypedShareLedgerVaultWithdrawCommit
open Percolator.Verify.TypedSameSlotPoolVaultWdPre
open Percolator.Verify.TypedVaultDepositNoDilution
open Percolator.Verify.TypedVaultQueueNiWithdrawAux

/-- Slot-0 preservation on `[0..240)` (`header + magic + percProg + vaultPortfolio`),
`withdrawFootprint` containment, and `totalShares` readback across `hwNav → hwB1 → hwB2`. -/
theorem wd_slot0_240_and_tot {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {cnt : UInt64} {slice : LeanSVM.ByteSlice} {b : TxSlotBundle c metas sg ix progId 11}
    {aligned uB1 uB2 : SvmState}
    (pb : WdPreBundle a cnt slice b)
    (hAlFr0 : MemStackOr b.sPre aligned (inSpan (b.dataPtr 0 + PvOff.totalPendingShares) 8))
    (hB1Fr : MemStackOr aligned uB1 (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (hAppFr : MemStackOr uB1 uB2 (fun x => inSpan a.receipt.dataPtr PvRecOff.size x ∨
      inSpan (a.receipt + ABI.accLamportsOffset) 8 x ∨
      inSpan (a.owner + ABI.accLamportsOffset) 8 x)) :
    MemStackOr b.sPre uB2 (withdrawFootprint b) ∧
    AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 240 ∧
    uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      uB1.readU64 (b.dataPtr 0 + PvOff.totalShares) := by
  have hFrB2 : MemStackOr b.sPre uB2 (withdrawFootprint b) := by
    have h0 := hAlFr0.weaken (fun _ h => wd_dirty_mem b pb.nd (i := 0) (by decide)
      (by rw [pb.poolSz]
          decide) h)
    have h1 := hB1Fr.weaken (fun _ h => h.elim
      (fun hW => wd_dirty_mem b pb.nd (i := 0) (by decide) (by rw [pb.poolSz]
                                                               decide) (pb.ev ▸ hW))
      (fun hW => wd_dirty_mem b pb.nd (i := 1) (by decide) (by rw [pb.recSz]
                                                               decide) (pb.er ▸ hW)))
    have h2 : MemStackOr uB1 uB2 (withdrawFootprint b) := hAppFr.weaken (fun x h => by
      rcases h with hD | hR | hO
      · exact wd_dirty_mem b pb.nd (i := 1) (off := 0) (len := PvRecOff.size) (by decide)
          (by rw [pb.recSz]
              decide) (by rw [u64_add_0]
                          rw [pb.er] at hD
                          exact hD)
      · exact Or.inr (Or.inl (pb.er ▸ hR))
      · exact Or.inr (Or.inr (pb.eo ▸ hO)))
    exact ((h0.trans_union h1).weaken (fun _ h => h.elim id id) |>.trans_union h2).weaken
      (fun _ h => h.elim id id)
  have hLo0 : ACC_MEM_LO.toNat ≤ (b.slotPtr 0).toNat := (b.slot_info (pb.nd 0)).1
  have hHi0 : (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 < 2 ^ 64 := (b.slot_info (pb.nd 0)).2.1
  have hHi1 : (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 < 2 ^ 64 := (b.slot_info (pb.nd 1)).2.1
  have hHi2 : (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 < 2 ^ 64 := (b.slot_info (pb.nd 2)).2.1
  have hDP0 : (b.dataPtr 0).toNat = (b.slotPtr 0).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 0) (by omega)
  have hDP1 : (b.dataPtr 1).toNat = (b.slotPtr 1).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 1) (by omega)
  have hL1 : (b.slotPtr 1 + ABI.accLamportsOffset).toNat = (b.slotPtr 1).toNat + 72 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 1).toNat + 72 < 2 ^ 64
                             omega)
  have hL2 : (b.slotPtr 2 + ABI.accLamportsOffset).toNat = (b.slotPtr 2).toNat + 72 :=
    u64_add_toNat_noWrap (by change (b.slotPtr 2).toNat + 72 < 2 ^ 64
                             omega)
  have hD01 : (b.slotPtr 0).toNat + 88 + 304 + 10240 ≤ (b.slotPtr 1).toNat ∨
      (b.slotPtr 1).toNat + 88 + 152 + 10240 ≤ (b.slotPtr 0).toNat := by
    have h := slotDisjoint (b := b) (i := 0) (j := 1) (by decide) (pb.nd 0) (pb.nd 1)
    change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 1).toNat ∨
      (b.slotPtr 1).toNat + 88 + (b.acct 1).data.size + 10240 ≤ (b.slotPtr 0).toNat at h
    rw [pb.poolSz, pb.recSz] at h
    exact h
  have hD02 : (b.slotPtr 0).toNat + 88 + 304 + 10240 ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 0).toNat := by
    have h := slotDisjoint (b := b) (i := 0) (j := 2) (by decide) (pb.nd 0) (pb.nd 2)
    change (b.slotPtr 0).toNat + 88 + (b.acct 0).data.size + 10240 ≤ (b.slotPtr 2).toNat ∨
      (b.slotPtr 2).toNat + 88 + (b.acct 2).data.size + 10240 ≤ (b.slotPtr 0).toNat at h
    rw [pb.poolSz] at h
    exact h
  have hStkHi : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hF152 : (b.dataPtr 0 + PvOff.totalShares).toNat = (b.dataPtr 0).toNat + 152 :=
    ((pb.ev ▸ pb.vspan).field_noWrap (by decide : PvOff.totalShares.toNat + 8 ≤ PvOff.size.toNat)).1
  have hF296 : (b.dataPtr 0 + PvOff.totalPendingShares).toNat = (b.dataPtr 0).toNat + 296 :=
    ((pb.ev ▸ pb.vspan).field_noWrap (by decide : PvOff.totalPendingShares.toNat + 8 ≤ PvOff.size.toNat)).1
  have hFC : (b.dataPtr 1 + PvRecOff.cumShareSlots).toNat =
      (b.dataPtr 1).toNat + PvRecOff.cumShareSlots.toNat :=
    ((pb.er ▸ pb.rspan).field_noWrap (by decide : PvRecOff.cumShareSlots.toNat + 16 ≤ PvRecOff.size.toNat)).1
  have hFCLt : PvRecOff.cumShareSlots.toNat + 16 ≤ 152 := by decide
  have h240 : (240 : UInt64).toNat = 240 := rfl
  have hRecSz : PvRecOff.size.toNat = 152 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have hS0240 : AccMemUnchanged b.sPre uB2 (b.slotPtr 0) 240 := by
    intro x hx
    unfold inSpan at hx
    have hE1 : uB2.mem x = uB1.mem x := hAppFr x (by
      rintro (hs | hD | hr | ho)
      · omega
      · rw [pb.er] at hD
        unfold inSpan at hD
        change (b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1).toNat + PvRecOff.size.toNat at hD
        omega
      · rw [pb.er] at hr
        unfold inSpan at hr
        omega
      · rw [pb.eo] at ho
        unfold inSpan at ho
        omega)
    have hE2 : uB1.mem x = aligned.mem x := hB1Fr x (by
      rintro (hs | (hv | hr))
      · omega
      · rw [pb.ev] at hv
        unfold inSpan at hv
        change (b.dataPtr 0 + PvOff.totalShares).toNat ≤ x.toNat ∧ _ at hv
        omega
      · rw [pb.er] at hr
        unfold inSpan at hr
        change (b.dataPtr 1 + PvRecOff.cumShareSlots).toNat ≤ x.toNat ∧
          x.toNat < (b.dataPtr 1 + PvRecOff.cumShareSlots).toNat + (16 : UInt64).toNat at hr
        omega)
    have hE3 : aligned.mem x = b.sPre.mem x := hAlFr0 x (by
      rintro (hs | hp)
      · omega
      · unfold inSpan at hp
        omega)
    exact (hE1.trans (hE2.trans hE3)).symm
  have hTotRd : uB2.readU64 (b.dataPtr 0 + PvOff.totalShares) =
      uB1.readU64 (b.dataPtr 0 + PvOff.totalShares) :=
    hAppFr.readU64_outside (pb.ev ▸ pb.vspan) (by decide) (fun x hx hw => by
      unfold inSpan at hx
      rcases hw with hD | hr | ho
      · rw [pb.er] at hD
        unfold inSpan at hD
        change (b.dataPtr 1).toNat ≤ x.toNat ∧ x.toNat < (b.dataPtr 1).toNat + PvRecOff.size.toNat at hD
        omega
      · rw [pb.er] at hr
        unfold inSpan at hr
        omega
      · rw [pb.eo] at ho
        unfold inSpan at ho
        omega)
  exact ⟨hFrB2, hS0240, hTotRd⟩

private theorem nextCursor_of_hdr_eq {v next : AccountView} {s1 s2 : SvmState}
    (hM0 : s2.readU8 v = s1.readU8 v)
    (hDL : s2.readU64 (v + ABI.accDataLenOffset) = s1.readU64 (v + ABI.accDataLenOffset))
    (h : AccountView.nextCursor v s1 = .ok next s1) : AccountView.nextCursor v s2 = .ok next s2 := by
  unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at h ⊢
  obtain ⟨d, u1, h1, h⟩ := (bind_ok_iff ..).mp h
  cases h1
  rw [bind_ok_iff]
  refine ⟨s1.readU8 v, s2, by rw [hM0], ?_⟩
  by_cases hD : (s1.readU8 v == ABI.nonDupMarker) = true
  · simp only [hD, ↓reduceIte] at h ⊢
    obtain ⟨dl, u2, h2, h⟩ := (bind_ok_iff ..).mp h
    cases h2
    rw [bind_ok_iff]
    exact ⟨s1.readU64 (v + ABI.accDataLenOffset), s2, by rw [hDL], by cases h
                                                                      rfl⟩
  · rw [ite_eq_right hD] at h ⊢
    cases h
    rfl

/-- Resolves `mkt = b.slotPtr 11` from `nextCursor` on a `BelowSlot3` frame when `0 < nm`. -/
theorem wd_nextCursor_11 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {b : TxSlotBundle c metas sg ix progId 11}
    {w : SvmState} {mkt nm : UInt64} (hNd : ∀ i, b.nonDup i = true)
    (hB3 : MemStackOr b.sPre w (BelowSlot3 b)) (hFit : 11 + nm.toNat ≤ metas.length)
    (hPos : 0 < nm) (hCurW : AccountView.nextCursor (b.slotPtr 10) w = .ok mkt w) :
    mkt = b.slotPtr 11 := by
  have h10 : 10 < metas.length := by
    have : 0 < nm.toNat := hPos
    omega
  have hCurPre : AccountView.nextCursor (b.slotPtr 10) b.sPre = .ok (b.slotPtr 11) b.sPre :=
    b.validInput.nextCursor_at (by rw [TxSlotBundle.specs, txAccSpecs_length]
                                   exact h10)
  have hGe10 : (b.slotPtr 3).toNat ≤ (b.slotPtr 10).toNat := slot_ge_three b (j := 10) (by decide)
  have hHi10 : (b.slotPtr 10).toNat + 88 + (b.acct 10).data.size + 10240 < 2 ^ 64 := (b.slot_info (hNd 10)).2.1
  have hSame := nextCursor_of_hdr_eq
    (by simp only [SvmState.readU8]
        exact belowSlot3_mem_ge b hNd hB3 hGe10)
    (by have hA : (b.slotPtr 10 + ABI.accDataLenOffset).toNat = (b.slotPtr 10).toNat + 80 :=
          u64_add_toNat_noWrap (by change (b.slotPtr 10).toNat + 80 < 2 ^ 64
                                   omega)
        exact belowSlot3_readU64 b hNd hB3 (by omega) (by omega))
    hCurPre
  exact (SvmStep.ok.inj (hCurW.symm.trans hSame)).1

/-- Instruction-data offset `+ 1` lies at or above `b.slotPtr 3` with 8 bytes in bounds. -/
theorem wd_ix_ge_3 {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {slice : LeanSVM.ByteSlice}
    (b : TxSlotBundle c metas sg ix progId 11)
    (hIxEq : slice = ⟨afterAccsPtr ACC_MEM_LO b.specs + 8, UInt64.ofNat ix.size⟩) :
    (b.slotPtr 3).toNat ≤ (slice.ptr + 1).toNat ∧ (slice.ptr + 1).toNat + 8 ≤ 2 ^ 64 := by
  have hNW : ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 + ix.size + 32 < 2 ^ 64 := b.hB.2.2
  have hEnd : (afterAccsPtr ACC_MEM_LO b.specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs :=
    b.validInput.accPtr_toNat (Nat.le_refl b.specs.length)
  have hPtrEq : slice.ptr = afterAccsPtr ACC_MEM_LO b.specs + 8 := congrArg ByteSlice.ptr hIxEq
  have hPtrNat : slice.ptr.toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes b.specs + 8 := by
    rw [hPtrEq, u64_add_toNat_noWrap (by change _ + 8 < 2 ^ 64
                                         rw [hEnd]
                                         omega)]
    change _ + 8 = _
    rw [hEnd]
  have hS3 : (b.slotPtr 3).toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs).toNat := by
    have hL : 11 ≤ b.specs.length := by
      simpa only [TxSlotBundle.specs, txAccSpecs_length] using b.hLen
    change (accPtr ACC_MEM_LO b.specs 3).toNat ≤ (afterAccsPtr ACC_MEM_LO b.specs).toNat
    rw [b.validInput.accPtr_toNat (by omega), hEnd]
    have := accOffsetNat_mono (accs := b.specs) (by omega : 3 ≤ b.specs.length) (Nat.le_refl _)
    exact Nat.add_le_add_left this _
  have hAdd1 : (slice.ptr + 1).toNat = slice.ptr.toNat + 1 :=
    u64_add_ofNat_toNat_noWrap (by change _ + 1 < 2 ^ 64
                                   omega)
  omega

/-- Slot 5 `capital + totalLockedMm < 2^64` is preserved across `pvApplyWithdrawReceipt`. -/
theorem wd_cap_noWrap {progId : Pubkey} {c : Chain} {metas : List TxAccMeta}
    {sg : List Pubkey} {ix : ByteArray} {a : Percolator.Verify.TypedVaultWithdrawExists.Accs}
    {cnt : UInt64} {slice : LeanSVM.ByteSlice} {b : TxSlotBundle c metas sg ix progId 11}
    {aligned uB1 u : SvmState} {rem burn cap : UInt64}
    (pb : WdPreBundle a cnt slice b) (hAlB3 : MemStackOr b.sPre aligned (BelowSlot3 b))
    (hB1Fr : MemStackOr aligned uB1 (fun x => inSpan (a.vault.dataPtr + PvOff.totalShares) 8 x ∨
      inSpan (a.receipt.dataPtr + PvRecOff.cumShareSlots) 16 x))
    (hPflSpan : SpanValid (b.dataPtr 5) PflOff.size)
    (hNavCap : vaultNavNat b.sPre (b.slotPtr 5) = cap.toNat)
    (hRoom : 8 ≤ uB1.stackSp.toNat) (hHi : uB1.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hAppU : pvApplyWithdrawReceipt a.receipt a.owner rem burn uB1 = .ok () u) :
    (u.readU64 (a.vaultPfl.dataPtr + PflOff.capital)).toNat +
      (u.readU64 (a.vaultPfl.dataPtr + PflOff.totalLockedMm)).toNat < 2 ^ 64 := by
  have hB3U : MemStackOr b.sPre u (BelowSlot3 b) := by
    have h1 := hB1Fr.weaken (fun _ h => h.elim
      (fun hW => data_belowSlot3 b pb.nd (j := 0) (by decide) (by rw [pb.poolSz]
                                                                  decide) (pb.ev ▸ hW))
      (fun hW => data_belowSlot3 b pb.nd (j := 1) (by decide) (by rw [pb.recSz]
                                                                  decide) (pb.er ▸ hW)))
    have h2 := (applyWithdraw_frame pb.rFull pb.oSpan pb.disjRO hRoom hHi hAppU).weaken
      (fun _ h => h.elim
        (fun hR => slot_prefix_belowSlot3 b pb.nd (j := 1) (by decide) (by rw [pb.recSz]
                                                                           decide) (pb.er ▸ hR))
        (fun hO => slot_prefix_belowSlot3 b pb.nd (j := 2) (by decide)
          (by change 88 ≤ 88 + (b.acct 2).data.size
              omega) (pb.eo ▸ hO)))
    exact ((hAlB3.trans_union h1).weaken (fun _ h => h.elim id id) |>.trans_union h2).weaken
      (fun _ h => h.elim id id)
  have hGe35 : (b.slotPtr 3).toNat ≤ (b.slotPtr 5).toNat := slot_ge_three b (j := 5) (by decide)
  have hHi5 : (b.slotPtr 5).toNat + 88 + (b.acct 5).data.size + 10240 < 2 ^ 64 := (b.slot_info (pb.nd 5)).2.1
  have hDP5 : (b.dataPtr 5).toNat = (b.slotPtr 5).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr 5) (by omega)
  have hRd (off : UInt64) (hFit : off.toNat + 8 ≤ PflOff.size.toNat) :
      u.readU64 (b.dataPtr 5 + off) = b.sPre.readU64 (b.dataPtr 5 + off) := by
    have hSub := hPflSpan.field_noWrap hFit
    exact belowSlot3_readU64 b pb.nd hB3U (p := b.dataPtr 5 + off) (by omega) (by omega)
  rw [pb.epfl]
  change (u.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
    (u.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat < 2 ^ 64
  rw [hRd PflOff.capital (by decide), hRd PflOff.totalLockedMm (by decide)]
  change (b.sPre.readU64 (b.dataPtr 5 + PflOff.capital)).toNat +
    (b.sPre.readU64 (b.dataPtr 5 + PflOff.totalLockedMm)).toNat = cap.toNat at hNavCap
  have hLt : cap.toNat < 2 ^ 64 := cap.toNat_lt
  omega

#print axioms wd_slot0_240_and_tot
#print axioms wd_nextCursor_11
#print axioms wd_ix_ge_3
#print axioms wd_cap_noWrap

end Percolator.Verify.TypedVaultQueueCpiWdFrame

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiWdFrame."
