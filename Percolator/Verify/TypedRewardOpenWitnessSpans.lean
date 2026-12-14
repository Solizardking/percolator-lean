import Percolator.Verify.TypedRewardOpenWitnessInst

/-!
Slot span geometry, `ValidSerializedInput`, and `CallerAccount` lemmas for the concrete
real-funding `StartEpoch` witness transaction `wStartTx` on `wDb1`.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessSpans

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedRewardAccountDbTrace
open Percolator.Verify.TypedRewardLinkedDefs
open Percolator.Verify.TypedRewardOpenWitnessData
open Percolator.Verify.TypedRewardOpenWitnessTrade
open Percolator.Verify.TypedRewardOpenWitnessFixture
open Percolator.Verify.TypedRewardOpenWitnessClaim
open Percolator.Verify.TypedRewardOpenWitnessInst

private theorem validAccSlot_of_mem_eq {s1 s2 : SvmState} {p : Ptr} {spec : SerializedAccSpec}
    (hm : s1.mem = s2.mem) (h : ValidAccSlot s1 p spec) : ValidAccSlot s2 p spec := by
  have hU8 (q : Ptr) : s2.readU8 q = s1.readU8 q := by
    unfold SvmState.readU8
    rw [hm]
  have hU64 (q : Ptr) : s2.readU64 q = s1.readU64 q := by
    unfold SvmState.readU64 SvmState.readU32
    rw [hm]
  have hPk (q : Ptr) : readPubkey s2 q = readPubkey s1 q := by
    unfold readPubkey
    rw [hU64, hU64, hU64, hU64]
  unfold ValidAccSlot at h ⊢
  cases hd : spec.isDup with
  | true =>
    simp only [hd, ↓reduceIte, hU8] at h ⊢
    exact h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte, hU8, hPk, hU64] at h ⊢
    exact h

noncomputable def wBundle :
    TxSlotBundle wDb1 wStartTx.metas wStartTx.signers wStartTx.ix wProgId 10 :=
  { hB := wStart_bounds
    hLen := by decide
    hNonDup := fun i _ => wStart_nd i.isLt }

theorem wValid :
    ValidSerializedInput wS0 ACC_MEM_LO wSpecs (UInt64.ofNat wStartTx.ix.size) := by
  have hv : ValidSerializedInput wSPre ACC_MEM_LO wSpecs (UInt64.ofNat wStartTx.ix.size) :=
    serializeTx_valid_input_of_bounds wDb1 wStartTx.metas wStartTx.signers wStartTx.ix
      wProgId wStart_bounds
  exact ⟨hv.aboveAccLo, hv.noWrap, hv.lenLt64,
    (wS0_readU64 _).trans hv.numAccsEq,
    fun k hk => validAccSlot_of_mem_eq wS0_mem.symm (hv.slotsValid k hk),
    (wS0_readU64 _).trans hv.ixLenEq⟩

theorem wSlot_callerAccount {j : Nat} (hj : j < 10) : CallerAccount wS0 (wSlot j) := by
  have hI := wSlot_info (j := j) hj
  have h1 := hI.1
  have h2 := hI.2.1
  refine ⟨h1, by omega, ?_⟩
  rw [wS0_priv]
  have hP := wBundle.bundle_callerSlotPrivileges_at (i := ⟨j, hj⟩) rfl
  dsimp only [TxSlotBundle.sPre, TxSlotBundle.slotPtr, TxSlotBundle.specs, wBundle] at hP
  dsimp only [wSPre, wSlot, wSpecs]
  rw [hP]
  simp

theorem wSlot_cw {j : Nat} (hj : j < 10)
    (hw : metaIsWritable wStartTx.metas (wStartTx.metas[j]'hj).key = true) :
    SplTokenSpecs.accCallerWritable wS0 (wSlot j) = true :=
  (SplTokenSpecs.accCallerWritable_iff_metaIsWritable wDb1 wStartTx.metas wStartTx.signers
    wStartTx.ix wProgId wStart_bounds (sMid := wS0) wS0_priv hj (wStart_nd hj)).mpr hw

theorem wSlot_span_disj {i j : Nat} (hi : i < 10) (hj : j < 10) (hne : i ≠ j)
    {p : Ptr} {w : UInt64} (hInI : ∀ x, inSpan p w x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat) :
    ∀ x, inSpan p w x →
      ¬ inSpanNat (wSlot j) (88 + (wS0.readU64 (wSlot j + ABI.accDataLenOffset)).toNat) x := by
  intro x hx hJ
  have hD := wSlot_disj hi hj hne
  have hI := hInI x hx
  unfold inSpanNat at hJ
  omega

theorem wSlot_data_in {i : Nat} (hi : i < 10) {n : UInt64}
    (hL : wS0.readU64 (wSlot i + ABI.accDataLenOffset) = n) :
    ∀ x, inSpan (wSlot i).dataPtr n x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat := by
  intro x hx
  have hI := wSlot_info hi
  have h2 := hI.2.1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rw [hL]
  unfold inSpan at hx
  omega

theorem wSlot_hdr_in {i : Nat} (hi : i < 10) :
    ∀ x, inSpan (wSlot i + ABI.accDataLenOffset) 8 x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat := by
  intro x hx
  have hI := wSlot_info hi
  have h2 := hI.2.1
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hH : (wSlot i + ABI.accDataLenOffset).toNat = (wSlot i).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

theorem wSlot_field_in {i : Nat} (hi : i < 10) {off : UInt64}
    (hFit : off.toNat + 8 ≤ (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat) :
    ∀ x, inSpan ((wSlot i).dataPtr + off) 8 x →
      (wSlot i).toNat ≤ x.toNat ∧
        x.toNat < (wSlot i).toNat + 88 + (wS0.readU64 (wSlot i + ABI.accDataLenOffset)).toNat := by
  intro x hx
  have hI := wSlot_info hi
  have h2 := hI.2.1
  have hLb := (wSlot_lenBound hi).1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have hF : ((wSlot i).dataPtr + off).toNat = (wSlot i).dataPtr.toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

theorem wSlot_spanValid {i : Nat} (hi : i < 10) {n : UInt64}
    (hL : wS0.readU64 (wSlot i + ABI.accDataLenOffset) = n) :
    SpanValid (wSlot i).dataPtr n := by
  have hI := wSlot_info hi
  have h1 : ACC_MEM_LO.toNat ≤ (wSlot i).toNat := hI.1
  have h2 := hI.2.1
  have hLb := (wSlot_lenBound hi).1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  rw [hL] at hLb
  have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  unfold SpanValid
  exact ⟨by omega, by omega⟩

theorem wSlot_hdr_not_own_data {i : Nat} (hi : i < 10) {n : UInt64} {x : Ptr}
    (hx : inSpan (wSlot i + ABI.accDataLenOffset) 8 x) (hD : inSpan (wSlot i).dataPtr n x) :
    False := by
  have hI := wSlot_info hi
  have h2 := hI.2.1
  have hD0 : (wSlot i).dataPtr.toNat = (wSlot i).toNat + 88 :=
    u64_add_ofNat_toNat_noWrap (k := 88) (by omega)
  have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
  have hH : (wSlot i + ABI.accDataLenOffset).toNat = (wSlot i).toNat + 80 :=
    u64_add_toNat_noWrap (by omega)
  unfold inSpan at hx hD
  have h8 : (8 : UInt64).toNat = 8 := rfl
  omega

theorem wSlot_next {k : Nat} (hk : k < 10) :
    AccountView.nextCursor (wSlot k) wS0 = .ok (wSlot (k + 1)) wS0 :=
  wValid.nextCursor_at (k := k) (by
    rw [wSpecs, txAccSpecs_length]
    exact hk)

end Percolator.Verify.TypedRewardOpenWitnessSpans

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessSpans."
