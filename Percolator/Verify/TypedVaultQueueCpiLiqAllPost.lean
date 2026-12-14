import Percolator.Verify.TypedVaultQueueCpiLiqAllLens
import LeanSVM.Verify.Hygiene

/-!
Preservation of `accDataLenOffset` (bytes `80..88`) across compiled `Core.dispatch` Op 12
(`handleLiquidate`) under `cs.cpiHandler = defaultCpiHandler` for EVERY non-duplicate slot
`k < specs.length` (both `mode = 1` and `mode = 0`).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiLiqAllPost

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedTradeWire1
open Percolator.Verify.TypedKernelInvPfl Percolator.Verify.TypedLiqPhases
open Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqId
open Percolator.Verify.TypedVaultLpMode1Pres Percolator.Verify.TypedVaultQueueCpiLiqVm
open Percolator.Verify.TypedVaultQueueCpiLiqGeom Percolator.Verify.TypedVaultQueueCpiLiqPost
open Percolator.Verify.TypedVaultQueueCpiLiqAllLens

private theorem pflFoot_avoids_any_len {cs s : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    (hLen : 7 ≤ specs.length) (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hSz012 : (specs[0]'(by omega)).dataLen = DexOff.size ∧
      (specs[1]'(by omega)).dataLen = MktOff.size ∧
      (specs[2]'(by omega)).dataLen = PflOff.size)
    (hMem : MemStackOr cs s (PflFoot (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)))) :
    ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ off < 8, s.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) =
        cs.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) := by
  obtain ⟨s0, d0, b0⟩ := dataPtr_bounds_of_valid hv (k := 0) (by omega) (hNd ⟨0, by decide⟩) hSz012.1
  obtain ⟨s1, d1, b1⟩ := dataPtr_bounds_of_valid hv (k := 1) (by omega) (hNd ⟨1, by decide⟩) hSz012.2.1
  obtain ⟨_, d2, b2⟩ := dataPtr_bounds_of_valid hv (k := 2) (by omega) (hNd ⟨2, by decide⟩) hSz012.2.2
  have hD : Dex.size.toNat = DexOff.size.toNat := rfl
  have hM : Market.size.toNat = MktOff.size.toNat := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  intro k hk hNdK off hOff
  have hBk := nonDup_slot_bounds hv hk hNdK
  have hX : (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO specs k).toNat + 80 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h80]
                                       omega), u64_add_toNat_noWrap (by omega), h80]
  have hNotSlot (j : Nat) (hj : j < specs.length) (p : Ptr) (w : UInt64)
      (hp : p.toNat = (accPtr ACC_MEM_LO specs j).toNat + 88)
      (hw : (accPtr ACC_MEM_LO specs j).toNat + 88 + w.toNat ≤
        (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'hj).stride.toNat) :
      ¬ inSpan p w (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) := by
    intro hIn
    unfold inSpan at hIn
    by_cases hEq : j = k
    · subst hEq
      omega
    · have hDisj := slot_disj_other hv hj hk hEq
      omega
  refine hMem _ ?_
  rintro (hLo | h0 | h1 | h2)
  · omega
  · exact hNotSlot 0 (by omega) _ _ d0 (by omega) (inFieldSpans_inSpan s0 (by decide) h0)
  · exact hNotSlot 1 (by omega) _ _ d1 (by omega) (inFieldSpans_inSpan s1 (by decide) h1)
  · exact hNotSlot 2 (by omega) _ _ d2 (by omega) h2

/-- Compiled `Core.dispatch` Op 12 (`handleLiquidate`) under `cs.cpiHandler = defaultCpiHandler`
preserves every non-duplicate slot's 8-byte `accDataLenOffset` header. -/
theorem core_liquidate_all_lens_pres {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10)
    (hSp : cs.stackSp = STACK_MEM_HI)
    (hDef : cs.cpiHandler = defaultCpiHandler)
    (hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.liquidate)
    (hLen9 : 9 ≤ specs.length)
    (hNd7' : (specs[7]'(by omega)).isDup = false)
    (hSz7 : (specs[7]'(by omega)).dataLen = PflOff.size)
    (hDisp : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    ∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ off < 8, cs'.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) =
        cs.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) := by
  have hLiq := dispatch_liquidate_op hv hIx0 hDisp
  have hSp0 : StackRoom cs 2048 := ⟨by rw [hSp]
                                       decide, by rw [hSp]
                                                  exact Nat.le_refl _⟩
  obtain ⟨dex, mkt, vic, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, sf, freshCtx, sIn, sSettle, sFresh, hPref⟩ :=
    liq_prefix_state hSp0
      (fun dex mkt vic liqTok mint vault tokProg slice pid hU hDMP _ _ => by
        obtain ⟨hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd7⟩ := liq_unpack_valid hv hU
        have hSz := dmp_sizes_of_valid hv hLen7 hNd7 hDMP
        exact pframe_of_valid hv hLen7 hNd7 hSz.1 hSz.2.1 hSz.2.2) hLiq
  obtain ⟨hU, _, hDMP, _, _, _, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, _,
    liqFee, sFeeIn, sFee, hSt, hMeta, hLe, _, hFeeBlk, hTail⟩ := hPref
  obtain ⟨hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd7⟩ := liq_unpack_valid hv hU
  have hSz012 := dmp_sizes_of_valid hv hLen7 hNd7 hDMP
  have pf := pframe_of_valid hv hLen7 hNd7 hSz012.1 hSz012.2.1 hSz012.2.2
  have hSpIn : StackRoom sIn 56 := StackStep.room_after (need := 56) (k := 40) (hSp0.mono (by omega)) hIn.2
  have hA := (findLegLoop_spec (h := hLoc)).2.elim (·.2.2.1.1) fun h => absurd (h.1 ▸ hi) (by decide)
  obtain ⟨c2, _, _⟩ := o13_settle_cert pf hi hSpIn hA hSettle
  have hMemPre : MemStackOr cs sFeeIn (PflFoot (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))) :=
    ((hIn.1.weaken (fun _ h => h.elim)).trans_same c2.1).trans_same
      ((hFr.1.trans_same hSt.2.1).weaken (fun _ h => h.elim))
  have hRoomFeeIn : StackRoom sFeeIn 904 :=
    StackStep.room_after (need := 904) (k := 336 + 56) (hSp0.mono (by omega)) (hStAll.trans hSt.1)
  have hHdr := pfl_read_frame pf (hFr.1.trans_same hSt.2.1) (fun _ _ bad => bad)
  have hDefIn : sFeeIn.cpiHandler = defaultCpiHandler := hMeta.cpi.trans hDef
  have hFeeParts : (∀ (k : Nat) (hk : k < specs.length), (specs[k]'hk).isDup = false →
        ∀ off < 8, sFee.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) =
          cs.mem (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off)) ∧
      (∀ x : Ptr, (accPtr ACC_MEM_LO specs 6).toNat ≤ x.toNat → sFee.mem x = cs.mem x) ∧
      StackRoom sFee 456 := by
    obtain hZ | ⟨_, sD, _, _, hCtxD, _, _, _, _, _, _, _, _, hMetaD, hSpD, hXfer⟩ :=
      liqFeeBlock_readback pf hi _ _ _ _ _ _ _ _ (congrArg PortfolioHeader.capital hHdr.1)
        (congrArg Leg.lockedMm (hHdr.2 slotIdx hi)) hLe hFeeBlk
    · rw [hZ.2]
      exact ⟨pflFoot_avoids_any_len hv hLen7 hNd7 hSz012 hMemPre,
        fun x hx => (pflFoot_avoids_hdr_or_above hv hLen7 hNd7 hSz012 hMemPre).1 x
          (Nat.le_trans (Nat.le_of_lt
            (TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 3 < 6) (by omega))) hx),
        hRoomFeeIn.mono (by omega)⟩
    · have hMemD := hMemPre.trans_same (hCtxD.w.weaken (fun _ h => wall_pflFoot pf hi h))
      have hAvD := pflFoot_avoids_hdr_or_above hv hLen7 hNd7 hSz012 hMemD
      have hLenD := pflFoot_avoids_any_len hv hLen7 hNd7 hSz012 hMemD
      have hDefD : sD.cpiHandler = defaultCpiHandler := hMetaD.cpi.trans hDefIn
      have hX6 := tokenTransferSigned_preserves_above6 hv hLen7 hNd7 hAvD.2
        ⟨by rw [hSpD]
            have := hRoomFeeIn.1
            omega, by rw [hSpD]
                      exact hRoomFeeIn.2⟩ hXfer
      have hXL := tokenTransferSigned_all_lens hv hLen7 hNd7 hDefD hAvD.2
        ⟨by rw [hSpD]
            have := hRoomFeeIn.1
            omega, by rw [hSpD]
                      exact hRoomFeeIn.2⟩ hXfer
      refine ⟨fun k hk hNdK off hOff => (hXL k hk hNdK off hOff).trans (hLenD k hk hNdK off hOff),
        fun x hx => (hX6.1 x hx).trans (hAvD.1 x
          (Nat.le_trans (Nat.le_of_lt
            (TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 3 < 6) (by omega))) hx)),
        ⟨by have h1 := hX6.2.1
            have h2 := hRoomFeeIn.1
            rw [hSpD] at h1
            omega, Nat.le_trans hX6.2.2 (hSpD ▸ hRoomFeeIn.2)⟩⟩
  obtain ⟨hFeeLen, hAgree6, hRoomFee⟩ := hFeeParts
  obtain ⟨s0, d0, b0⟩ := dataPtr_bounds_of_valid hv (k := 0) (by omega) (hNd7 ⟨0, by decide⟩) hSz012.1
  obtain ⟨s1, d1, b1⟩ := dataPtr_bounds_of_valid hv (k := 1) (by omega) (hNd7 ⟨1, by decide⟩) hSz012.2.1
  obtain ⟨_, d2, b2⟩ := dataPtr_bounds_of_valid hv (k := 2) (by omega) (hNd7 ⟨2, by decide⟩) hSz012.2.2
  obtain ⟨_, d7, b7⟩ := dataPtr_bounds_of_valid hv (k := 7) (by omega) hNd7' hSz7
  have hD : Dex.size.toNat = DexOff.size.toNat := rfl
  have hM : Market.size.toNat = MktOff.size.toNat := rfl
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  intro k hk hNdK off hOff
  have hBk := nonDup_slot_bounds hv hk hNdK
  have hX : (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off).toNat =
      (accPtr ACC_MEM_LO specs k).toNat + 80 + off := by
    rw [u64_add_ofNat_toNat_noWrap (by rw [u64_add_toNat_noWrap (by omega), h80]
                                       omega), u64_add_toNat_noWrap (by omega), h80]
  have hNotSlot (j : Nat) (hj : j < specs.length) (p : Ptr) (w : UInt64)
      (hp : p.toNat = (accPtr ACC_MEM_LO specs j).toNat + 88)
      (hw : (accPtr ACC_MEM_LO specs j).toNat + 88 + w.toNat ≤
        (accPtr ACC_MEM_LO specs j).toNat + (specs[j]'hj).stride.toNat) :
      ¬ inSpan p w (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset + UInt64.ofNat off) := by
    intro hIn
    unfold inSpan at hIn
    by_cases hEq : j = k
    · subst hEq
      omega
    · have hDisj := slot_disj_other hv hj hk hEq
      omega
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨_, lq, _, hC7, _, _, _, hM1⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have hLqEq : lq = accPtr ACC_MEM_LO specs 7 := by
      have hPrev := hv.nextCursor_at (k := 6) (by omega)
      have hB0 : sFee.readU8 (accPtr ACC_MEM_LO specs 6) = cs.readU8 (accPtr ACC_MEM_LO specs 6) :=
        hAgree6 _ (Nat.le_refl _)
      have hB6 := nonDup_slot_bounds hv (k := 6) (by omega) (hNd7 ⟨6, by decide⟩)
      have hL : sFee.readU64 (accPtr ACC_MEM_LO specs 6 + ABI.accDataLenOffset) =
          cs.readU64 (accPtr ACC_MEM_LO specs 6 + ABI.accDataLenOffset) :=
        readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), h80]
                                     omega) fun y hy => hAgree6 y (by
          unfold inSpan at hy
          rw [u64_add_toNat_noWrap (by omega), h80] at hy
          omega)
      unfold AccountView.nextCursor rawLoadU8 rawLoadU64 at hPrev hC7
      dsimp only [Bind.bind, SolanaM.bind] at hC7 hPrev
      rw [hB0] at hC7
      split at hC7
      · rename_i hCond
        simp only [hCond, ↓reduceIte, SolanaM.bind, Pure.pure, SolanaM.pure, SvmStep.ok.injEq, and_true] at hPrev hC7
        rw [hL] at hC7
        exact hC7.symm.trans hPrev
      · rename_i hCond
        simp only [hCond, Bool.false_eq_true, ↓reduceIte, Pure.pure, SolanaM.pure,
          SvmStep.ok.injEq, and_true] at hPrev hC7
        exact hC7.symm.trans hPrev
    subst hLqEq
    have tf := takerFrame_of_valid hv hLen9 (hNd7 ⟨0, by decide⟩) (hNd7 ⟨1, by decide⟩)
      (hNd7 ⟨2, by decide⟩) hNd7' hSz012.1 hSz012.2.1 hSz012.2.2 hSz7
    have hU2 := mode1_rest pf hi tf (hRoomFee.mono (by omega)) hM1
    refine (hU2.1.2.2.2 _ ?_).trans (hFeeLen k hk hNdK off hOff)
    rintro (hLo | ((h0 | h1 | h2) | (h0 | h1 | h7)))
    · omega
    · exact hNotSlot 0 (by omega) _ _ d0 (by omega) (inFieldSpans_inSpan s0 (by decide) h0)
    · exact hNotSlot 1 (by omega) _ _ d1 (by omega) (inFieldSpans_inSpan s1 (by decide) h1)
    · exact hNotSlot 2 (by omega) _ _ d2 (by omega) h2
    · exact hNotSlot 0 (by omega) _ _ d0 (by omega) (inFieldSpans_inSpan s0 (by decide) h0)
    · exact hNotSlot 1 (by omega) _ _ d1 (by omega) (inFieldSpans_inSpan s1 (by decide) h1)
    · exact hNotSlot 7 (by omega) _ _ d7 (by omega) h7
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨_, _, tMem, _, _⟩ := mode0_id_frame_gsum pf hi _ _ _ (hRoomFee.mono (by omega)) hTail
    refine (tMem _ ?_).trans (hFeeLen k hk hNdK off hOff)
    rintro (hS | (h0 | h1 | h2))
    · omega
    · exact hNotSlot 0 (by omega) _ _ d0 (by omega) (inFieldSpans_inSpan s0 (by decide) h0)
    · exact hNotSlot 1 (by omega) _ _ d1 (by omega) (inFieldSpans_inSpan s1 (by decide) h1)
    · exact hNotSlot 2 (by omega) _ _ d2 (by omega) h2

#print axioms core_liquidate_all_lens_pres

end Percolator.Verify.TypedVaultQueueCpiLiqAllPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiLiqAllPost."
