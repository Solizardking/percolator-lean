import Percolator.Verify.TypedVaultLpTakeoverLiqStep
import LeanSVM.Verify.Hygiene

/-!
Unconditional `MemStackOr s t (PflFoot d m p)` frame for `mode0Phase` (Core Op 12 `mode ≠ 1`)
without assuming `MktGlobalInv` or `DexBucketsConserved` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverLiqMode0

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1 Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedVaultLpTakeoverLiqAux Percolator.Verify.TypedVaultLpTakeoverLiqStep

private theorem mktWrite_memStackOr {d m p : Ptr} {offs : List FieldSpan} {s s' : SvmState}
    (hSub : ∀ o ∈ offs, o ∈ Market.fieldSpans) (hW : StructMemWrites m offs s s') :
    MemStackOr s s' (PflFoot d m p) :=
  MemStackOr.weaken (fun _ h => Or.inr (Or.inl h)) (hW.weaken hSub)

private theorem adlActive_frame {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose : UInt64) {s s' : SvmState}
    (hSp : StackRoom s 48) (h : adlActive m side rawClose s = .ok () s') :
    MemStackOr s s' (PflFoot d m p) ∧ StackStep s s' 40 := by
  have f := pf.leg hi
  have c : Ctx s s d m p (legPtrAt p slotIdx) _ _ _ _ := Ctx.init
  unfold adlActive at h
  svm_symexec h
  obtain ⟨effProp, sP, hP, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, hPStk, hPMem, -⟩ := proportionalOiForRawU64_spec (hSp.mono (by omega)) hP
  svm_symexec h
  obtain ⟨a1, sA1, hA1, h⟩ := (bind_ok_iff ..).mp h
  obtain ⟨-, -, hstA1⟩ := deriveAdlU64_spec (hPStk.room_after (need := 8) (hSp.mono (by omega))) hA1
  obtain ⟨a2, sA2, hA2, h⟩ := (bind_ok_iff ..).mp h
  have hstPA1 := hPStk.trans hstA1.1
  obtain ⟨-, -, hstA2⟩ := deriveAdlU64_spec (hstPA1.room_after (need := 8) (hSp.mono (by omega))) hA2
  have hstack : StackStep s sA2 24 := (hstPA1.trans hstA2.1).mono (by omega)
  have c := ((c.stackOnly f hPMem).stackOnly f hstA1.2.1).stackOnly f hstA2.2.1
  have hSp16 : StackRoom sA2 16 := hstack.room_after (hSp.mono (by omega))
  rcases TypedTradeAndLiqSpecs.ifRun h with ⟨-, h⟩ | ⟨-, h⟩
  · obtain ⟨_, u, hk, h⟩ := (bind_ok_iff ..).mp h
    have hW := (Market.read_after_set_status _ _ _ _ pf.vm hk).2
    have hsp := storeU8_sp hk
    have hSp16' := hSp16.of_sp_eq hsp
    have hCl : MemStackOr u s' (PflFoot d m p) ∧ StackStep u s' 16 := by
      split at h
      · have hF := TypedTradeWire1.closeSingleLegSide_frame pf true rawClose true hSp16' h
        exact ⟨hF.1.weaken fun _ hx => Or.inr (Or.inl hx), hF.2⟩
      · have hF := TypedTradeWire1.closeSingleLegSide_frame pf false rawClose true hSp16' h
        exact ⟨hF.1.weaken fun _ hx => Or.inr (Or.inl hx), hF.2⟩
    have hM1 : MemStackOr s u (PflFoot d m p) :=
      (c.w.weaken fun _ hx => wall_pflFoot pf hi hx).trans_same
        (mktWrite_memStackOr (by decide) hW)
    exact ⟨hM1.trans_same hCl.1, (StackStep.of_sp hstack hsp).trans hCl.2⟩
  · obtain ⟨-, h⟩ := LeanSVM.Verify.bind_require_ok h
    obtain ⟨_, s1, h1, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s2, h2, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s3, h3, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s4, h4, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s5, h5, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s6, h6, h⟩ := (bind_ok_iff ..).mp h
    obtain ⟨_, s7, h7, h⟩ := (bind_ok_iff ..).mp h
    have hst := StackStep.of_sp (StackStep.of_sp (StackStep.of_sp (StackStep.of_sp hstack
      (storeU64_sp h1)) (storeU64_sp h2)) (storeU64_sp h3)) (storeU64_sp h4)
    obtain ⟨-, -, hst1⟩ := deriveAdlU64_spec (hst.room_after (need := 8) (hSp.mono (by omega))) h5
    have hst' := StackStep.of_sp (hst.trans hst1.1) (storeU64_sp h6)
    obtain ⟨-, -, hst2⟩ := deriveAdlU64_spec (hst'.room_after (need := 8) (hSp.mono (by omega))) h7
    have hM : MemStackOr s s' (PflFoot d m p) :=
      (c.w.weaken fun _ hx => wall_pflFoot pf hi hx).trans_same
      ((mktWrite_memStackOr (by decide) (Market.read_after_set_oiLong _ _ _ _ pf.vm h1).2).trans_same
      ((mktWrite_memStackOr (by decide) (Market.read_after_set_oiShort _ _ _ _ pf.vm h2).2).trans_same
      ((mktWrite_memStackOr (by decide) (Market.read_after_set_rawBasisLong _ _ _ _ pf.vm h3).2).trans_same
      ((mktWrite_memStackOr (by decide) (Market.read_after_set_rawBasisShort _ _ _ _ pf.vm h4).2).trans_same
      ((hst1.2.1.weaken fun _ h => h.elim).trans_same
      ((mktWrite_memStackOr (by decide) (Market.read_after_set_adlLong _ _ _ _ pf.vm h6).2).trans_same
      ((hst2.2.1.weaken fun _ h => h.elim).trans_same
      (mktWrite_memStackOr (by decide) (Market.read_after_set_adlShort _ _ _ _ pf.vm h).2))))))))
    exact ⟨hM, (StackStep.of_sp (hst'.trans hst2.1) (storeU64_sp h)).mono (by omega)⟩

theorem mode0Phase_frame {d m p : Ptr} (pf : PFrame d m p) {slotIdx : UInt64}
    (hi : slotIdx.toNat < 8) (side : UInt8) (rawClose curSlot : UInt64) {s t : SvmState}
    (room : StackRoom s 128) (run : mode0Phase m p slotIdx side rawClose curSlot s = .ok () t) :
    MemStackOr s t (PflFoot d m p) := by
  unfold mode0Phase Market.get_status at run
  replace run := bind_loadU8_ok run
  rw [← ite_bind_solana, ← ite_bind_solana] at run
  obtain ⟨_, mid, close, tail⟩ := (bind_ok_iff ..).mp run
  obtain ⟨_, stop, debit, free⟩ := (bind_ok_iff ..).mp tail
  have hMid : MemStackOr s mid (PflFoot d m p) ∧ StackStep s mid 40 := by
    split at close
    · split at close
      · have hF := TypedTradeWire1.closeSingleLegSide_frame pf true rawClose true (room.mono (by omega)) close
        exact ⟨hF.1.weaken fun _ hx => Or.inr (Or.inl hx), hF.2.mono (by omega)⟩
      · have hF := TypedTradeWire1.closeSingleLegSide_frame pf false rawClose true (room.mono (by omega)) close
        exact ⟨hF.1.weaken fun _ hx => Or.inr (Or.inl hx), hF.2.mono (by omega)⟩
    · exact adlActive_frame pf hi side rawClose (room.mono (by omega)) close
  obtain ⟨-, -, -, -, -, -, fw⟩ := freeLegIfEmpty_preserves_lockedMm pf hi stop t free
  have db := debitLegRaw_preserves_inv pf hi mid stop (hMid.2.room_after (need := 40) (room.mono (by omega))) debit
  exact (hMid.1.trans_same db.2.2.2).trans_same
    (fw.weaken fun _ h => Or.inr (Or.inr (TypedTradeWire3.legPtrAt_inSpan_pfl pf hi h)))

theorem liqTail_any_hdrs {cs sFee cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10) (hL7 : 7 ≤ specs.length)
    (n0 : (specs[0]'(by omega)).isDup = false) (n1 : (specs[1]'(by omega)).isDup = false)
    (n2 : (specs[2]'(by omega)).isDup = false) (n6 : (specs[6]'(by omega)).isDup = false)
    (hNd7 : ∀ h7 : 7 < specs.length, (specs[7]'h7).isDup = false)
    (s0 : (specs[0]'(by omega)).dataLen = Dex.size) (s1 : (specs[1]'(by omega)).dataLen = Market.size)
    (s2 : (specs[2]'(by omega)).dataLen = PflOff.size)
    (pfV : PFrame (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)))
    {pid n sf rawClose curSlot mid freshCtx slotIdx : UInt64} {mode side : UInt8}
    (hiV : slotIdx.toNat < 8) (hNum : Input.numAccounts ACC_MEM_LO cs = .ok n cs)
    (hRmFee : StackRoom sFee 600)
    (hHdrFee : ∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → sFee.mem x = cs.mem x)
    (hTailRun : liqTail (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 1)
      (accPtr ACC_MEM_LO specs 2) (accPtr ACC_MEM_LO specs 6) pid n sf mode side
      rawClose curSlot mid freshCtx slotIdx sFee = .ok () cs') :
    ∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → cs'.mem x = cs.mem x := by
  have z0 : Dex.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s0).symm
  have z1 : Market.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s1).symm
  have z2 : PflOff.size.toNat ≤ (specs[2]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s2).symm
  by_cases hMode : mode = 1
  · subst hMode
    obtain ⟨hNine, lq, lo, hCur6, _, hGuards, oiSide, hMode1Run⟩ :=
      liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTailRun
    have hLen9 : 9 ≤ specs.length := by
      have hEqN : n = UInt64.ofNat specs.length := by
        unfold Input.numAccounts rawLoadU64 at hNum
        exact (SvmStep.ok.inj hNum).1.symm.trans hv.numAccsEq
      subst hEqN
      have hN := UInt64.le_iff_toNat_le.mp hNine
      rw [UInt64.toNat_ofNat_of_lt' hv.lenLt64] at hN
      exact hN
    have h80Eq (k : Nat) (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false) :
        sFee.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) =
          cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) := by
      have hb := nonDup_slot_bounds hv hk hNdK
      dsimp only at hb
      have hOff : ABI.accDataLenOffset.toNat = 80 := rfl
      exact readU64_eq_of_memEqRange (by rw [u64_add_toNat_noWrap (by omega), hOff]
                                         omega) fun y hy => hHdrFee k hk hNdK y (Or.inr (Or.inr hy))
    have hLqEq : lq = accPtr ACC_MEM_LO specs 7 := by
      have h6b := nonDup_slot_bounds hv (k := 6) (by omega) n6
      dsimp only at h6b
      have h0 : sFee.readU8 (accPtr ACC_MEM_LO specs 6) = cs.readU8 (accPtr ACC_MEM_LO specs 6) :=
        hHdrFee 6 (by omega) n6 _ (Or.inl ⟨Nat.le_refl _, by change _ < _ + (1 : Nat)
                                                             omega⟩)
      have hCurCs : AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) cs = .ok lq cs := by
        obtain ⟨_, hRes⟩ := (nextCursor_ok_iff _ _ _ _).mp hCur6
        refine (nextCursor_ok_iff _ _ _ _).mpr ⟨rfl, ?_⟩
        rwa [h0, h80Eq 6 (by omega) n6] at hRes
      exact (SvmStep.ok.inj (hCurCs.symm.trans (nextCursor_valid_slot hv (k := 6) (by omega)))).1
    subst hLqEq
    have n7 := hNd7 (by omega)
    have s7 : (specs[7]'(by omega)).dataLen = PflOff.size := by
      have h7b := nonDup_slot_bounds hv (k := 7) (by omega) n7
      dsimp only at h7b
      have hDlFee := (PeelFrameAuto.bind_checkOwnedMagic_ok (f := fun _ => pure ())
        ((bind_ok_iff _ _ () sFee sFee).mpr ⟨(), sFee, hGuards.2.2.2.2.2.1, rfl⟩)).1.2.1
      exact h7b.2.2.1.symm.trans ((h80Eq 7 (by omega) n7).symm.trans hDlFee)
    have z7 : PflOff.size.toNat ≤ (specs[7]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s7).symm
    have pfK := pframe_of_slots hv (by omega) (by omega) (by omega) n0 n1 n7
      (by decide) (by decide) (by decide) z0 z1 z7
    have hDisjVK : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7)) PflOff.size := by
      have hb2 := nonDup_slot_bounds hv (k := 2) (by omega) n2
      have hb7 := nonDup_slot_bounds hv (k := 7) (by omega) n7
      dsimp only at hb2 hb7
      rw [hb2.2.2.1, s2] at hb2
      rw [hb7.2.2.1, s7] at hb7
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      unfold spansDisjoint
      rw [AccountView.dataPtr, AccountView.dataPtr, u64_add_toNat_noWrap (by omega),
        u64_add_toNat_noWrap (by omega), h88]
      rcases slot_disj_other hv (i := 2) (j := 7) (by omega) (by omega) (by decide) with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hM1Fr := mode1Rest_frame ⟨pfV, pfK, hDisjVK⟩ hiV hRmFee hMode1Run
    intro k hk hNdK x hx
    refine (hM1Fr x fun h => h.elim (fun hLo => by
      have := hdrSpan_ge_accLo hv hk hNdK hx
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega) (fun hF => hF.elim
        (hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk n0 n1 n2 hNdK z0 z1 z2 pfV hx)
        (hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk n0 n1 n7 hNdK z0 z1 z7 pfK hx))).trans
      (hHdrFee k hk hNdK x hx)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMode] at hTailRun
    have hM0Fr := mode0Phase_frame pfV hiV side rawClose curSlot (hRmFee.mono (by omega)) hTailRun
    intro k hk hNdK x hx
    exact (hM0Fr x fun h => h.elim (fun hLo => by
      have := hdrSpan_ge_accLo hv hk hNdK hx
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega)
      (hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk n0 n1 n2 hNdK z0 z1 z2 pfV hx)).trans
      (hHdrFee k hk hNdK x hx)

#print axioms liqTail_any_hdrs

end Percolator.Verify.TypedVaultLpTakeoverLiqMode0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverLiqMode0."
