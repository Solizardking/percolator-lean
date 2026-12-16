import Percolator.Verify.AbstractVaultLpTakeoverLiqStep
import Percolator.Verify.AbstractExactCoreSpecLiqClose
import LeanSVM.Verify.Hygiene

/-!
Unconditional `MemStackOr s t (PflFoot d m p)` frame for `mode0Phase` (Core Op 12 `mode ≠ 1`)
without assuming `MktGlobalInv` or `DexBucketsConserved` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverLiqMode0

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Core.Kernels.Specs
open Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractVaultLpTakeoverLiqAux Percolator.Verify.AbstractVaultLpTakeoverLiqStep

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
    · obtain ⟨c, -, -, -, st⟩ := AbstractExactCoreSpecLiqClose.closeSingleLegSide_exact (pf.leg hi)
        (side == SIDE_LONG) true rawClose Ctx.init (room.mono (by omega)) close
      exact ⟨c.w.weaken fun _ => wall_pflFoot pf hi, st.mono (by omega)⟩
    · obtain ⟨c, -, -, -, -, st⟩ := AbstractExactCoreSpecLiqClose.adlActive_exact (pf.leg hi)
        side rawClose Ctx.init (room.mono (by omega)) close
      exact ⟨c.w.weaken fun _ => wall_pflFoot pf hi, st⟩
  obtain ⟨-, -, -, -, -, -, fw⟩ := freeLegIfEmpty_preserves_lockedMm pf hi stop t free
  have db := debitLegRaw_preserves_inv pf hi mid stop (hMid.2.room_after (need := 40) (room.mono (by omega))) debit
  exact (hMid.1.trans_same db.2.2.2).trans_same
    (fw.weaken fun _ h => Or.inr (Or.inr (AbstractTradeWire3.legPtrAt_inSpan_pfl pf hi h)))

/-- A `MemStackOr` step whose write set misses a header byte of a non-dup slot keeps that byte. -/
theorem hdr_kept {cs s1 s2 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    {W : Ptr → Prop} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hMem : MemStackOr s1 s2 W)
    {k : Nat} (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false)
    {x : Ptr} (hx : hdrSpan specs k x) (hW : ¬ W x) : s2.mem x = s1.mem x :=
  hMem x fun h => h.elim (fun hLo => by
    have := hdrSpan_ge_accLo hv hk hNdK hx
    have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
    omega) hW

theorem liqTail_any_hdrs {cs sFee cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10) (hL7 : 7 ≤ specs.length)
    (n0 : (specs[0]'(by omega)).isDup = false) (n1 : (specs[1]'(by omega)).isDup = false)
    (n2 : (specs[2]'(by omega)).isDup = false) (n6 : (specs[6]'(by omega)).isDup = false)
    (hNd7 : ∀ h7 : 7 < specs.length, (specs[7]'h7).isDup = false)
    (z0 : Dex.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (z1 : Market.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    (z2 : PflOff.size.toNat ≤ (specs[2]'(by omega)).dataLen.toNat)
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
  have hNoV {k : Nat} (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false) {x : Ptr}
      (hx : hdrSpan specs k x) :=
    hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk n0 n1 n2 hNdK z0 z1 z2 pfV hx
  by_cases hMode : mode = 1
  · subst hMode
    obtain ⟨hNine, lq, lo, hCur6, _, hGuards, oiSide, hMode1Run⟩ :=
      liqTail_mode1_split _ _ _ _ _ _ _ _ _ _ _ _ _ hTailRun
    have hLen9 : 9 ≤ specs.length := by
      have hN := UInt64.le_iff_toNat_le.mp hNine
      rwa [((rawLoadU64_ok_iff ..).mp hNum).1.trans hv.numAccsEq, UInt64.toNat_ofNat_of_lt' hv.lenLt64] at hN
    have h80Eq (k : Nat) (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false) :
        sFee.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) =
          cs.readU64 (accPtr ACC_MEM_LO specs k + ABI.accDataLenOffset) := by
      have hb := nonDup_slot_bounds hv hk hNdK
      dsimp only at hb
      have hOff : ABI.accDataLenOffset.toNat = 80 := rfl
      refine readU64_eq_of_memEqRange ?_ fun y hy => hHdrFee k hk hNdK y (Or.inr (Or.inr hy))
      rw [u64_add_toNat_noWrap (by omega), hOff]
      omega
    have hLqEq : lq = accPtr ACC_MEM_LO specs 7 := by
      have h0 : sFee.readU8 (accPtr ACC_MEM_LO specs 6) = cs.readU8 (accPtr ACC_MEM_LO specs 6) :=
        hHdrFee 6 (by omega) n6 _ (Or.inl ⟨Nat.le_refl _, Nat.lt_succ_self _⟩)
      have hCurCs : AccountView.nextCursor (accPtr ACC_MEM_LO specs 6) cs = .ok lq cs := by
        obtain ⟨_, hRes⟩ := (nextCursor_ok_iff _ _ _ _).mp hCur6
        refine (nextCursor_ok_iff _ _ _ _).mpr ⟨rfl, ?_⟩
        rwa [h0, h80Eq 6 (by omega) n6] at hRes
      exact (SvmStep.ok.inj (hCurCs.symm.trans (nextCursor_valid_slot hv (k := 6) (by omega)))).1
    subst hLqEq
    have n7 := hNd7 (by omega)
    have hb2 := nonDup_slot_bounds hv (k := 2) (by omega) n2
    have hb7 := nonDup_slot_bounds hv (k := 7) (by omega) n7
    dsimp only at hb2 hb7
    have z7 : PflOff.size.toNat ≤ (specs[7]'(by omega)).dataLen.toNat := by
      have hDlFee := (PeelFrameAuto.bind_checkOwnedMagic_ok (f := fun _ => pure ())
        ((bind_ok_iff _ _ () sFee sFee).mpr ⟨(), sFee, hGuards.2.2.2.2.2.1, rfl⟩)).1.2.1
      rw [← hb7.2.2.1, ← h80Eq 7 (by omega) n7, hDlFee]
      exact Nat.le_refl _
    have pfK := pframe_of_slots hv (by omega) (by omega) (by omega) n0 n1 n7
      (by decide) (by decide) (by decide) z0 z1 z7
    have hDisjVK : spansDisjoint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) PflOff.size
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 7)) PflOff.size := by
      rw [hb2.2.2.1] at hb2
      rw [hb7.2.2.1] at hb7
      have h88 : ABI.accDataOffset.toNat = 88 := rfl
      unfold spansDisjoint
      rw [AccountView.dataPtr, AccountView.dataPtr, u64_add_toNat_noWrap (by omega),
        u64_add_toNat_noWrap (by omega), h88]
      rcases slot_disj_other hv (i := 2) (j := 7) (by omega) (by omega) (by decide) with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hM1Fr := mode1Rest_frame ⟨pfV, pfK, hDisjVK⟩ hiV hRmFee hMode1Run
    exact fun k hk hNdK x hx => (hdr_kept hv hM1Fr hk hNdK hx fun hF => hF.elim (hNoV hk hNdK hx)
      (hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk n0 n1 n7 hNdK z0 z1 z7 pfK hx)).trans
      (hHdrFee k hk hNdK x hx)
  · rw [liqTail_mode0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hMode] at hTailRun
    have hM0Fr := mode0Phase_frame pfV hiV side rawClose curSlot (hRmFee.mono (by omega)) hTailRun
    exact fun k hk hNdK x hx =>
      (hdr_kept hv hM0Fr hk hNdK hx (hNoV hk hNdK hx)).trans (hHdrFee k hk hNdK x hx)

#print axioms liqTail_any_hdrs

end Percolator.Verify.AbstractVaultLpTakeoverLiqMode0

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverLiqMode0."
