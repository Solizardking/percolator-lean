import Percolator.Verify.TypedVaultQueueCpiLiqGeom
import LeanSVM.Verify.Hygiene

/-!
VM-level slot-7 keeper portfolio preservation for compiled Core Op 12 (`handleLiquidate`)
on any `ValidSerializedInput cs ACC_MEM_LO specs 10` state with `cs.stackSp = STACK_MEM_HI`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiLiqPost

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId
open Percolator.Verify.AbstractVaultLpMode1Pres Percolator.Verify.TypedVaultQueueCpiLiqVm
open Percolator.Verify.TypedVaultQueueCpiLiqGeom

/-- Compiled Core Op 12 (`handleLiquidate`) takeover execution certificate extracted directly from
`core_liquidate_slot7_pres`: witnesses marshaled CPI callee execution `cs → cs'`, `LiqPrefix`
(victim `settleAndRefreshLeg`, `liqFee` bound, `mode = 1 ∨ 0 < shortfall`), keeper slot-7
`matcherCtx` preservation, and keeper post-takeover IM check when `mode = 1`. -/
inductive CoreOp12TakeoverCert (cs cs' : SvmState) (specs : List SerializedAccSpec) : Prop where
  | mk (dex mkt vic liqTok mint vault tokProg : AccountView) (slice : LeanSVM.ByteSlice)
      (pid : Ptr) (mode side : UInt8) (n reqQty rawB slotIdx curSlot mid sf freshCtx : UInt64)
      (sIn sSettle sFresh : SvmState)
      (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs')
      (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.liquidate)
      (hPref : LiqPrefix ACC_MEM_LO cs cs' dex mkt vic liqTok mint vault tokProg slice pid mode side
        n reqQty rawB slotIdx curSlot mid sf freshCtx sIn sSettle sFresh)
      (matcherKept : readPubkey cs' (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx) =
        readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx))
      (postImMode1 : mode = 1 →
        (PortfolioHeader.read cs' (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7))).totalIm.toNat ≤
          (PortfolioHeader.read cs' (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7))).capital.toNat +
          (PortfolioHeader.read cs' (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7))).totalLockedMm.toNat)

/-- VM-level slot-7 keeper portfolio preservation and Core Op 12 takeover certificate for compiled
Core Op 12 (`handleLiquidate`) on any `ValidSerializedInput cs ACC_MEM_LO specs 10` state. -/
theorem core_liquidate_slot7_pres {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10)
    (hSp : cs.stackSp = STACK_MEM_HI)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.liquidate)
    (hLen9 : 9 ≤ specs.length)
    (hNd7' : (specs[7]'(by omega)).isDup = false)
    (hSz7 : (specs[7]'(by omega)).dataLen = PflOff.size)
    (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    (∀ x : Ptr, inSpan (accPtr ACC_MEM_LO specs 7) 88 x → cs'.mem x = cs.mem x) ∧
    let f7 := AccountView.dataPtr (accPtr ACC_MEM_LO specs 7)
    cs'.readU32 (f7 + PflOff.magic) = cs.readU32 (f7 + PflOff.magic) ∧
    readPubkey cs' (f7 + PflOff.dex) = readPubkey cs (f7 + PflOff.dex) ∧
    readPubkey cs' (f7 + PflOff.owner) = readPubkey cs (f7 + PflOff.owner) ∧
    readPubkey cs' (f7 + PflOff.matcherCtx) = readPubkey cs (f7 + PflOff.matcherCtx) ∧
    CoreOp12TakeoverCert cs cs' specs := by
  have hLiq := dispatch_liquidate_op hv hOp hRun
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
  have hPref0 := hPref
  obtain ⟨hU, _, hDMP, _, _, _, _, _, hi, _, _, _, hIn, hLoc, hSettle, hFr, hStAll, _,
    liqFee, sFeeIn, sFee, hSt, _, hLe, _, hFeeBlk, hTail⟩ := hPref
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
  have hFeeParts : (∀ x : Ptr, (accPtr ACC_MEM_LO specs 6).toNat ≤ x.toNat → sFee.mem x = cs.mem x) ∧
      StackRoom sFee 456 := by
    obtain hZ | ⟨_, sD, _, _, hCtxD, _, _, _, _, _, _, _, _, _, hSpD, hXfer⟩ :=
      liqFeeBlock_readback pf hi _ _ _ _ _ _ _ _ (congrArg PortfolioHeader.capital hHdr.1)
        (congrArg Leg.lockedMm (hHdr.2 slotIdx hi)) hLe hFeeBlk
    · rw [hZ.2]
      exact ⟨fun x hx => (pflFoot_avoids_hdr_or_above hv hLen7 hNd7 hSz012 hMemPre).1 x
        (Nat.le_trans (Nat.le_of_lt (TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 3 < 6) (by omega))) hx),
        hRoomFeeIn.mono (by omega)⟩
    · have hMemD := hMemPre.trans_same (hCtxD.w.weaken (fun _ h => wall_pflFoot pf hi h))
      have hAvD := pflFoot_avoids_hdr_or_above hv hLen7 hNd7 hSz012 hMemD
      have hX := tokenTransferSigned_preserves_above6 hv hLen7 hNd7 hAvD.2
        ⟨by rw [hSpD]
            have := hRoomFeeIn.1
            omega, by rw [hSpD]
                      exact hRoomFeeIn.2⟩ hXfer
      refine ⟨fun x hx => (hX.1 x hx).trans (hAvD.1 x
        (Nat.le_trans (Nat.le_of_lt (TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 3 < 6) (by omega))) hx)),
        ⟨by have h1 := hX.2.1
            have h2 := hRoomFeeIn.1
            rw [hSpD] at h1
            omega, Nat.le_trans hX.2.2 (hSpD ▸ hRoomFeeIn.2)⟩⟩
  obtain ⟨hAgree6, hRoomFee⟩ := hFeeParts
  have hLt67 := TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 6 < 7) (by omega)
  have hB7 := nonDup_slot_bounds hv (k := 7) (by omega) hNd7'
  have hHdr7Eq : ∀ x : Ptr, inSpan (accPtr ACC_MEM_LO specs 7) 88 x → sFee.mem x = cs.mem x :=
    fun x hx => hAgree6 x (Nat.le_trans (Nat.le_of_lt hLt67) hx.1)
  obtain ⟨s0, d0, b0⟩ := dataPtr_bounds_of_valid hv (k := 0) (by omega) (hNd7 ⟨0, by decide⟩) hSz012.1
  obtain ⟨s1, d1, b1⟩ := dataPtr_bounds_of_valid hv (k := 1) (by omega) (hNd7 ⟨1, by decide⟩) hSz012.2.1
  obtain ⟨_, d2, b2⟩ := dataPtr_bounds_of_valid hv (k := 2) (by omega) (hNd7 ⟨2, by decide⟩) hSz012.2.2
  obtain ⟨s7, d7, b7⟩ := dataPtr_bounds_of_valid hv (k := 7) (by omega) hNd7' hSz7
  have hd07 := slot_disj_other hv (i := 0) (j := 7) (by omega) (by omega) (by decide)
  have hd17 := slot_disj_other hv (i := 1) (j := 7) (by omega) (by omega) (by decide)
  have hd27 := slot_disj_other hv (i := 2) (j := 7) (by omega) (by omega) (by decide)
  have hD : Dex.size.toNat = DexOff.size.toNat := rfl
  have hM : Market.size.toNat = MktOff.size.toNat := rfl
  have h88u : (88 : UInt64).toNat = 88 := rfl
  have hPflS : PflOff.size.toNat = 976 := rfl
  have hDexO : PflOff.dex.toNat = 24 := rfl
  have hOwnO : PflOff.owner.toNat = 56 := rfl
  have hS72 := s7.2
  have hMagPre : sFee.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.magic) =
      cs.readU32 (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.magic) :=
    readU32_eq_of_memEqRange (by rw [show PflOff.magic = 0 from rfl, u64_add_0]
                                 omega) fun y hy => hAgree6 y (by
      unfold inSpan at hy
      rw [show PflOff.magic = 0 from rfl, u64_add_0] at hy
      omega)
  have hDexPre : readPubkey sFee (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.dex) =
      readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.dex) :=
    readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                    omega) fun y hy => hAgree6 y (by
      unfold inSpan at hy
      rw [u64_add_toNat_noWrap (by omega)] at hy
      omega)
  have hOwnPre : readPubkey sFee (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.owner) =
      readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.owner) :=
    readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                    omega) fun y hy => hAgree6 y (by
      unfold inSpan at hy
      rw [u64_add_toNat_noWrap (by omega)] at hy
      omega)
  have hCtxO : PflOff.matcherCtx.toNat = 112 := rfl
  have hCtxPre : readPubkey sFee (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx) =
      readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx) :=
    readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                    omega) fun y hy => hAgree6 y (by
      unfold inSpan at hy
      rw [u64_add_toNat_noWrap (by omega)] at hy
      omega)
  by_cases hm1 : mode = 1
  · subst hm1
    obtain ⟨_, lq, _, hC7, _, _, _, hM1⟩ := liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
    have hLqEq : lq = accPtr ACC_MEM_LO specs 7 := by
      have hPrev := hv.nextCursor_at (k := 6) (by omega)
      have hB0 : sFee.readU8 (accPtr ACC_MEM_LO specs 6) = cs.readU8 (accPtr ACC_MEM_LO specs 6) :=
        hAgree6 _ (Nat.le_refl _)
      have hB6 := nonDup_slot_bounds hv (k := 6) (by omega) (hNd7 ⟨6, by decide⟩)
      have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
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
    obtain ⟨hU2, _, _, _, _⟩ := mode1_rest pf hi tf hRoomFee hM1
    obtain ⟨hK7, hIm7⟩ := mode1Rest_keeper_owner_matcher_im pf hi tf hRoomFee hM1
    have hCtx7 : readPubkey cs' (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx) =
        readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx) :=
      hK7.2.trans hCtxPre
    refine ⟨fun x hx => (hU2.2.2.2 x (by
      unfold inSpan at hx
      rintro (hLo | ((h0 | h1 | h2) | (h0 | h1 | h7)))
      · omega
      · have h0' := inFieldSpans_inSpan s0 (by decide) h0
        unfold inSpan at h0'
        omega
      · have h1' := inFieldSpans_inSpan s1 (by decide) h1
        unfold inSpan at h1'
        omega
      · unfold inSpan at h2
        omega
      · have h0' := inFieldSpans_inSpan s0 (by decide) h0
        unfold inSpan at h0'
        omega
      · have h1' := inFieldSpans_inSpan s1 (by decide) h1
        unfold inSpan at h1'
        omega
      · unfold inSpan at h7
        omega)).trans (hHdr7Eq x hx),
      (hU2.2.1.2.2.2.1).trans hMagPre,
      (hU2.2.1.2.2.2.2).trans hDexPre,
      hK7.1.trans hOwnPre, hCtx7,
      .mk _ _ _ _ _ _ _ _ _ 1 side n reqQty rawB slotIdx curSlot mid
        sf freshCtx sIn sSettle sFresh hRun hOp hPref0 hCtx7 (fun _ => hIm7)⟩
  · rw [liqTail_mode0 _ _ _ _ _ _ _ mode _ _ _ _ _ slotIdx hm1] at hTail
    obtain ⟨_, _, tMem, _, _⟩ := mode0_id_frame_gsum pf hi side _ curSlot (hRoomFee.mono (by omega)) hTail
    have hSlot7All : ∀ x : Ptr, (accPtr ACC_MEM_LO specs 7).toNat ≤ x.toNat →
        x.toNat < (accPtr ACC_MEM_LO specs 7).toNat + (specs[7]'(by omega)).stride.toNat →
        cs'.mem x = cs.mem x := fun x hLo hHi => (tMem x (by
      rintro (hS | (h0 | h1 | h2))
      · omega
      · have h0' := inFieldSpans_inSpan s0 (by decide) h0
        unfold inSpan at h0'
        omega
      · have h1' := inFieldSpans_inSpan s1 (by decide) h1
        unfold inSpan at h1'
        omega
      · unfold inSpan at h2
        omega)).trans (hAgree6 x (by omega))
    have hCtx0 : readPubkey cs' (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx) =
        readPubkey cs (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7) + PflOff.matcherCtx) :=
      readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                      omega) fun y hy => hSlot7All y (by
        unfold inSpan at hy
        rw [u64_add_toNat_noWrap (by omega)] at hy
        omega) (by
        unfold inSpan at hy
        rw [u64_add_toNat_noWrap (by omega)] at hy
        have : (32 : UInt64).toNat = 32 := rfl
        omega)
    refine ⟨fun x hx => hSlot7All x hx.1 (by unfold inSpan at hx
                                             omega),
      readU32_eq_of_memEqRange (by rw [show PflOff.magic = 0 from rfl, u64_add_0]
                                   omega) fun y hy => hSlot7All y (by
        unfold inSpan at hy
        rw [show PflOff.magic = 0 from rfl, u64_add_0] at hy
        omega) (by
        unfold inSpan at hy
        rw [show PflOff.magic = 0 from rfl, u64_add_0] at hy
        have : (4 : UInt64).toNat = 4 := rfl
        omega),
      readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                      omega) fun y hy => hSlot7All y (by
        unfold inSpan at hy
        rw [u64_add_toNat_noWrap (by omega)] at hy
        omega) (by
        unfold inSpan at hy
        rw [u64_add_toNat_noWrap (by omega)] at hy
        have : (32 : UInt64).toNat = 32 := rfl
        omega),
      readPubkey_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega)]
                                      omega) fun y hy => hSlot7All y (by
        unfold inSpan at hy
        rw [u64_add_toNat_noWrap (by omega)] at hy
        omega) (by
        unfold inSpan at hy
        rw [u64_add_toNat_noWrap (by omega)] at hy
        have : (32 : UInt64).toNat = 32 := rfl
        omega),
      hCtx0,
      .mk _ _ _ _ _ _ _ _ _ mode side n reqQty rawB slotIdx curSlot mid
        sf freshCtx sIn sSettle sFresh hRun hOp hPref0 hCtx0 (fun h => absurd h hm1)⟩

#print axioms core_liquidate_slot7_pres

end Percolator.Verify.TypedVaultQueueCpiLiqPost

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiLiqPost."
