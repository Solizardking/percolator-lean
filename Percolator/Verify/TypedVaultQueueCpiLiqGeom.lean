import Percolator.Verify.TypedVaultQueueCpiLiqVm
import LeanSVM.Verify.Hygiene

/-!
Geometry and frame helpers for `TypedVaultQueueCpiLiqPost` (Core Op 12 `mode = 1` VM postcondition).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultQueueCpiLiqGeom

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedTradeWire1 Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.AbstractLiqMode1Base Percolator.Verify.TypedLiqId

theorem dispatch_liquidate_op {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.liquidate)
    (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    handleLiquidate ACC_MEM_LO cs = .ok () cs' := by
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases hv.parseIxOnly_valid.symm.trans hparse
  simp only [u64_add_0] at hRun
  have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 12 := hOp
  rw [hEq] at hRun
  simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
    IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.trade, IxOp.refreshLeg,
    IxOp.startWindDown, IxOp.resolveMarket, IxOp.depositInsurance, IxOp.withdrawInsurance,
    IxOp.liquidate] using hRun

theorem liq_unpack_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {dex mkt vic liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    (hU : LiquidateBaseAccs.unpack ACC_MEM_LO cs =
      .ok (dex, mkt, vic, liqTok, mint, vault, tokProg, slice, pid) cs) :
    ∃ (hLen : 7 ≤ specs.length),
      dex = accPtr ACC_MEM_LO specs 0 ∧ mkt = accPtr ACC_MEM_LO specs 1 ∧
      vic = accPtr ACC_MEM_LO specs 2 ∧ liqTok = accPtr ACC_MEM_LO specs 3 ∧
      mint = accPtr ACC_MEM_LO specs 4 ∧ vault = accPtr ACC_MEM_LO specs 5 ∧
      tokProg = accPtr ACC_MEM_LO specs 6 ∧
      slice = ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩ ∧
      pid = afterAccsPtr ACC_MEM_LO specs + 8 + ixLen ∧
      ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false := by
  have hV : VaultOps.VaultTransferAccs.unpack ACC_MEM_LO cs =
      .ok (dex, mkt, vic, liqTok, mint, vault, tokProg, slice, pid) cs := hU
  obtain ⟨_, hLen, hEq, hNd⟩ := TypedAuthenticCorePoolHelpers.unpack7_valid hv hV
  cases hEq
  exact ⟨hLen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd⟩

theorem dataPtr_bounds_of_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hNd : (specs[k]'hk).isDup = false) {sz : UInt64} (hSz : (specs[k]'hk).dataLen = sz) :
    SpanValid (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)) sz ∧
    (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 ∧
    (accPtr ACC_MEM_LO specs k).toNat + 88 + sz.toNat ≤
      (accPtr ACC_MEM_LO specs k).toNat + (specs[k]'hk).stride.toNat := by
  have hb := nonDup_slot_bounds hv (k := k) hk hNd
  dsimp only at hb
  rw [hb.2.2.1, hSz] at hb
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hD : (AccountView.dataPtr (accPtr ACC_MEM_LO specs k)).toNat = (accPtr ACC_MEM_LO specs k).toNat + 88 := by
    rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
  exact ⟨⟨by omega, by omega⟩, hD, by omega⟩

theorem pframe_of_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hSz0 : (specs[0]'(by omega)).dataLen = DexOff.size)
    (hSz1 : (specs[1]'(by omega)).dataLen = MktOff.size)
    (hSz2 : (specs[2]'(by omega)).dataLen = PflOff.size) :
    PFrame (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) := by
  obtain ⟨s0, d0, b0⟩ := dataPtr_bounds_of_valid hv (k := 0) (by omega) (hNd ⟨0, by decide⟩) hSz0
  obtain ⟨s1, d1, b1⟩ := dataPtr_bounds_of_valid hv (k := 1) (by omega) (hNd ⟨1, by decide⟩) hSz1
  obtain ⟨s2, d2, b2⟩ := dataPtr_bounds_of_valid hv (k := 2) (by omega) (hNd ⟨2, by decide⟩) hSz2
  have hd01 := slot_disj_other hv (i := 0) (j := 1) (by omega) (by omega) (by decide)
  have hd02 := slot_disj_other hv (i := 0) (j := 2) (by omega) (by omega) (by decide)
  have hd12 := slot_disj_other hv (i := 1) (j := 2) (by omega) (by omega) (by decide)
  have hD : Dex.size.toNat = DexOff.size.toNat := rfl
  have hM : Market.size.toNat = MktOff.size.toNat := rfl
  refine ⟨s0, s1, s2, ?_, ?_, ?_⟩
  all_goals unfold spansDisjoint
  all_goals omega

theorem takerFrame_of_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 9 ≤ specs.length)
    (hNd0 : (specs[0]'(by omega)).isDup = false) (hNd1 : (specs[1]'(by omega)).isDup = false)
    (hNd2 : (specs[2]'(by omega)).isDup = false) (hNd7 : (specs[7]'(by omega)).isDup = false)
    (hSz0 : (specs[0]'(by omega)).dataLen = DexOff.size)
    (hSz1 : (specs[1]'(by omega)).dataLen = MktOff.size)
    (hSz2 : (specs[2]'(by omega)).dataLen = PflOff.size)
    (hSz7 : (specs[7]'(by omega)).dataLen = PflOff.size) :
    TakerFrameU (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7))
      (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)) := by
  obtain ⟨s0, d0, b0⟩ := dataPtr_bounds_of_valid hv (k := 0) (by omega) hNd0 hSz0
  obtain ⟨s1, d1, b1⟩ := dataPtr_bounds_of_valid hv (k := 1) (by omega) hNd1 hSz1
  obtain ⟨s2, d2, b2⟩ := dataPtr_bounds_of_valid hv (k := 2) (by omega) hNd2 hSz2
  obtain ⟨s7, d7, b7⟩ := dataPtr_bounds_of_valid hv (k := 7) (by omega) hNd7 hSz7
  have hb1 := nonDup_slot_bounds hv (k := 1) (by omega) hNd1
  have h8k : ABI.accKeyOffset.toNat = 8 := rfl
  have hK1 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 1)).toNat = (accPtr ACC_MEM_LO specs 1).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8k]
  have hd01 := slot_disj_other hv (i := 0) (j := 1) (by omega) (by omega) (by decide)
  have hd07 := slot_disj_other hv (i := 0) (j := 7) (by omega) (by omega) (by decide)
  have hd17 := slot_disj_other hv (i := 1) (j := 7) (by omega) (by omega) (by decide)
  have hd27 := slot_disj_other hv (i := 2) (j := 7) (by omega) (by omega) (by decide)
  have hD : Dex.size.toNat = DexOff.size.toNat := rfl
  have hM : Market.size.toNat = MktOff.size.toNat := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨⟨s0, s1, s7, ?_, ?_, ?_⟩, ?_, ?_, by omega⟩
  all_goals unfold spansDisjoint
  all_goals omega

theorem dmp_sizes_of_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false) {pid : Ptr}
    (hDMP : checkDMP (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 1)
      (accPtr ACC_MEM_LO specs 2) pid cs = .ok () cs) :
    (specs[0]'(by omega)).dataLen = DexOff.size ∧
    (specs[1]'(by omega)).dataLen = MktOff.size ∧
    (specs[2]'(by omega)).dataLen = PflOff.size := by
  unfold checkDMP DMPChecks at hDMP
  obtain ⟨_, hDMP⟩ := PeelFrameAuto.bind_checkWritable_ok hDMP
  obtain ⟨_, hDMP⟩ := PeelFrameAuto.bind_checkWritable_ok hDMP
  obtain ⟨_, hDMP⟩ := PeelFrameAuto.bind_checkWritable_ok hDMP
  obtain ⟨⟨_, hSz0, _⟩, hDMP⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hDMP
  obtain ⟨⟨_, hSz1, _⟩, hDMP⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok hDMP
  obtain ⟨⟨_, hSz2, _⟩, _⟩ := PeelFrameAuto.bind_checkOwnedMagic_ok (f := fun _ => pure ())
    (show (checkOwnedMagic (accPtr ACC_MEM_LO specs 2) pid PflOff.size MAGIC_PORTFOLIO PErr.invalidMagic >>=
      fun _ => pure ()) cs = .ok () cs by simp only [Bind.bind, SolanaM.bind, hDMP, Pure.pure, SolanaM.pure])
  have h0 := hv.slotsValid 0 (by omega)
  have h1 := hv.slotsValid 1 (by omega)
  have h2 := hv.slotsValid 2 (by omega)
  simp only [ValidAccSlot, hNd ⟨0, by decide⟩, hNd ⟨1, by decide⟩, hNd ⟨2, by decide⟩,
    Bool.false_eq_true, ↓reduceIte] at h0 h1 h2
  exact ⟨h0.2.2.2.2.2.2.2.1.symm.trans hSz0, h1.2.2.2.2.2.2.2.1.symm.trans hSz1,
    h2.2.2.2.2.2.2.2.1.symm.trans hSz2⟩

theorem pflFoot_avoids_hdr_or_above {cs s : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false)
    (hSz : (specs[0]'(by omega)).dataLen = DexOff.size ∧
      (specs[1]'(by omega)).dataLen = MktOff.size ∧ (specs[2]'(by omega)).dataLen = PflOff.size)
    (hF : MemStackOr cs s (PflFoot (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)))) :
    (∀ x : Ptr, (accPtr ACC_MEM_LO specs 3).toNat ≤ x.toNat → s.mem x = cs.mem x) ∧
    (∀ k : Fin 7, k.val < 6 →
      s.readU64 (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset) = (specs[k.val]'(by omega)).dataLen) := by
  obtain ⟨s0, d0, b0⟩ := dataPtr_bounds_of_valid hv (k := 0) (by omega) (hNd ⟨0, by decide⟩) hSz.1
  obtain ⟨s1, d1, b1⟩ := dataPtr_bounds_of_valid hv (k := 1) (by omega) (hNd ⟨1, by decide⟩) hSz.2.1
  obtain ⟨_, d2, b2⟩ := dataPtr_bounds_of_valid hv (k := 2) (by omega) (hNd ⟨2, by decide⟩) hSz.2.2
  have hB3 := nonDup_slot_bounds hv (k := 3) (by omega) (hNd ⟨3, by decide⟩)
  have hLt0 := TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 0 < 3) (by omega)
  have hLt1 := TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 1 < 3) (by omega)
  have hLt2 := TypedVaultQueueCpiWdTrail.accPtr_lt_of_lt hv (by decide : 2 < 3) (by omega)
  have hD03 := slot_disj_other hv (i := 0) (j := 3) (by omega) (by omega) (by decide)
  have hD13 := slot_disj_other hv (i := 1) (j := 3) (by omega) (by omega) (by decide)
  have hD23 := slot_disj_other hv (i := 2) (j := 3) (by omega) (by omega) (by decide)
  have hD : Dex.size.toNat = DexOff.size.toNat := rfl
  have hM : Market.size.toNat = MktOff.size.toNat := rfl
  refine ⟨fun x hx => hF x fun h => by
      rcases h with hLo | (h0 | h1 | h2)
      · omega
      · have h0' := inFieldSpans_inSpan s0 (by decide) h0
        unfold inSpan at h0'
        omega
      · have h1' := inFieldSpans_inSpan s1 (by decide) h1
        unfold inSpan at h1'
        omega
      · unfold inSpan at h2
        omega, fun k hk => ?_⟩
  have hSk := hv.slotsValid k.val (by omega)
  simp only [ValidAccSlot, hNd k, Bool.false_eq_true, ↓reduceIte] at hSk
  rw [← hSk.2.2.2.2.2.2.2.1]
  have hBk := nonDup_slot_bounds hv (k := k.val) (by omega) (hNd k)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hnw : (accPtr ACC_MEM_LO specs k.val + ABI.accDataLenOffset).toNat + 8 ≤ 2 ^ 64 := by
    rw [u64_add_toNat_noWrap (by omega), h80]
    omega
  refine readU64_eq_of_memEqRange hnw fun y hy => hF y fun hBad => ?_
  unfold inSpan at hy
  rw [u64_add_toNat_noWrap (by omega), h80] at hy
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rcases hBad with hLo | (h0 | h1 | h2)
  · omega
  · have h0' := inFieldSpans_inSpan s0 (by decide) h0
    unfold inSpan at h0'
    by_cases hk0 : k.val = 0
    · rw [hk0] at hy
      omega
    · have hd := slot_disj_other hv (i := 0) (j := k.val) (by omega) (by omega) (fun e => hk0 e.symm)
      omega
  · have h1' := inFieldSpans_inSpan s1 (by decide) h1
    unfold inSpan at h1'
    by_cases hk1 : k.val = 1
    · rw [hk1] at hy
      omega
    · have hd := slot_disj_other hv (i := 1) (j := k.val) (by omega) (by omega) (fun e => hk1 e.symm)
      omega
  · unfold inSpan at h2
    by_cases hk2 : k.val = 2
    · rw [hk2] at hy
      omega
    · have hd := slot_disj_other hv (i := 2) (j := k.val) (by omega) (by omega) (fun e => hk2 e.symm)
      omega

theorem reqNonDup_mk {a : AccountView} {err : UInt64} {s : SvmState}
    (h : AccountView.requireNonDup a err s = .ok () s) : s.mem a = ABI.nonDupMarker := by
  unfold AccountView.requireNonDup at h
  simp only [rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require] at h
  split at h
  · rename_i hEq
    exact beq_iff_eq.mp hEq
  · cases h

theorem reqWritable_ne {a : AccountView} {err : UInt64} {s : SvmState}
    (h : requireWritable a err s = .ok () s) : s.mem (a + ABI.accIsWritableOffset) ≠ 0 :=
  (PeelFrameAuto.bind_checkWritable_ok (f := fun _ => pure ())
    (show (requireWritable a err >>= fun _ => pure ()) s = .ok () s by
      simp only [Bind.bind, SolanaM.bind, h, Pure.pure, SolanaM.pure])).1

theorem checkOwnedMagic_parts {a : AccountView} {pid sz : UInt64} {mag : UInt32}
    {err : UInt64} {s : SvmState}
    (h : checkOwnedMagic a pid sz mag err s = .ok () s) :
    readPubkey s (AccountView.ownerPtr a) = readPubkey s pid ∧
    s.readU64 (a + ABI.accDataLenOffset) = sz := by
  have hP := (PeelFrameAuto.bind_checkOwnedMagic_ok (f := fun _ => pure ())
    (show (checkOwnedMagic a pid sz mag err >>= fun _ => pure ()) s = .ok () s by
      simp only [Bind.bind, SolanaM.bind, h, Pure.pure, SolanaM.pure])).1
  exact ⟨hP.1, hP.2.1⟩

private theorem accOffsetNat_le_total (specs : List SerializedAccSpec) (k : Nat) (hk : k ≤ specs.length) :
    accOffsetNat specs k ≤ totalAccsBytes specs := by
  induction specs generalizing k with
  | nil =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ _ => cases hk
  | cons a rest ih =>
    cases k with
    | zero => exact Nat.zero_le _
    | succ k' =>
      simp only [accOffsetNat, totalAccsBytes]
      exact Nat.add_le_add_left (ih k' (Nat.le_of_succ_le_succ hk)) _

private theorem accOffsetNat_length (specs : List SerializedAccSpec) :
    accOffsetNat specs specs.length = totalAccsBytes specs := by
  induction specs with
  | nil => rfl
  | cons a rest ih =>
    change a.stride.toNat + accOffsetNat rest rest.length = a.stride.toNat + totalAccsBytes rest
    rw [ih]

theorem accPtr_le_afterAccs {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length) :
    (accPtr ACC_MEM_LO specs k).toNat ≤ (afterAccsPtr ACC_MEM_LO specs).toNat ∧
    (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := by
  have hLe := accOffsetNat_le_total specs k (Nat.le_of_lt hk)
  have h1 := hv.accPtr_toNat (Nat.le_of_lt hk)
  have h2 : (afterAccsPtr ACC_MEM_LO specs).toNat = ACC_MEM_LO.toNat + 8 + totalAccsBytes specs := by
    unfold afterAccsPtr
    rw [hv.accPtr_toNat (Nat.le_refl _), accOffsetNat_length]
  exact ⟨by omega, h2⟩

end Percolator.Verify.TypedVaultQueueCpiLiqGeom

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiLiqGeom."
