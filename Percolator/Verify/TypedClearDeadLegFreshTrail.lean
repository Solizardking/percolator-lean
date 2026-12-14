/-
  Percolator.Verify.TypedClearDeadLegFreshTrail (Issue #160 / #25 fix)
  Serialized Agave trailing-account cursor & disjointness helpers for Op 13.
-/
import Percolator.Verify.TypedClearDeadLegFresh

set_option autoImplicit false

namespace Percolator.Verify.TypedClearDeadLegFresh

open LeanSVM LeanSVM.Input LeanSVM.Math LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedTradeAndLiqSpecs Percolator.Verify.TypedTradeWire1

theorem nextCursor_of_hdr_agree {acc ts : Ptr} {s0 s1 : SvmState}
    (hDup : s1.mem acc = s0.mem acc)
    (hLen : s0.mem acc = ABI.nonDupMarker →
      s1.readU64 (acc + ABI.accDataLenOffset) = s0.readU64 (acc + ABI.accDataLenOffset))
    (hNc : AccountView.nextCursor acc s0 = .ok ts s0) :
    AccountView.nextCursor acc s1 = .ok ts s1 := by
  rw [nextCursor_ok_iff] at hNc ⊢
  refine ⟨rfl, ?_⟩
  have hR8 : s1.readU8 acc = s0.readU8 acc := hDup
  rw [hR8]
  by_cases hEq : s0.readU8 acc = ABI.nonDupMarker
  · have hT : (s0.readU8 acc == ABI.nonDupMarker) = true := beq_iff_eq.mpr hEq
    have hL := hLen hEq
    simpa only [hT, ↓reduceIte, hL] using hNc.2
  · have hF : (s0.readU8 acc == ABI.nonDupMarker) = false := beq_false_of_ne hEq
    simpa only [hF, Bool.false_eq_true, ↓reduceIte] using hNc.2

theorem spec_stride_ge_data {spec : SerializedAccSpec} (hNd : spec.isDup = false)
    (hNo : spec.dataLen.toNat + ABI.accStrideRoundAdd.toNat < 2 ^ 64) :
    88 + spec.dataLen.toNat ≤ spec.stride.toNat := by
  unfold SerializedAccSpec.stride
  simp only [hNd, Bool.false_eq_true, ↓reduceIte]
  have hB := (accStride_bounds spec.dataLen hNo).1
  omega

theorem data_slot_disjoint_hdr {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {a j : Nat} (ha : a < accs.length) (hj : j < accs.length)
    (hNd : (accs[a]'ha).isDup = false) {sz : Nat} (hSz : sz ≤ (accs[a]'ha).dataLen.toNat)
    {off : Nat} (hOff : off < 88) (hOffStr : off < (accs[j]'hj).stride.toNat) :
    let d := AccountView.dataPtr (accPtr input accs a)
    let x := accPtr input accs j + UInt64.ofNat off
    ¬ (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + sz) := by
  dsimp only
  have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
  have hpj := hv.accPtr_toNat (Nat.le_of_lt hj)
  have hleA := accOffsetNat_add_stride_le_total ha
  have hleJ := accOffsetNat_add_stride_le_total hj
  have hSlotA := hv.slotsValid a ha
  unfold ValidAccSlot at hSlotA
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlotA
  have hStrA := spec_stride_ge_data hNd hSlotA.2.2.2.2.2.2.2.2
  have hNo := hv.noWrap
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hd : (AccountView.dataPtr (accPtr input accs a)).toNat = (accPtr input accs a).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88]
  have hOffNat : (UInt64.ofNat off).toNat = off := UInt64.toNat_ofNat_of_lt (Nat.lt_trans hOff (by decide))
  have hx : (accPtr input accs j + UInt64.ofNat off).toNat = (accPtr input accs j).toNat + off := by
    rw [u64_add_toNat_noWrap (by omega), hOffNat]
  by_cases hlt : j ≤ a
  · have hMono := accOffsetNat_mono hlt (Nat.le_of_lt ha)
    omega
  · have hSucc := accOffsetNat_succ ha
    have hMono := accOffsetNat_mono (show a + 1 ≤ j by omega) (Nat.le_of_lt hj)
    omega

theorem data_slot_outside_pt {s : SvmState} {input : Ptr}
    {accs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput s input accs ixLen)
    {a : Nat} (ha : a < accs.length) (hNd : (accs[a]'ha).isDup = false)
    {sz : Nat} (hSz : sz ≤ (accs[a]'ha).dataLen.toNat)
    {x : Ptr} (hOut : x.toNat < input.toNat + 8 ∨ input.toNat + 8 + totalAccsBytes accs ≤ x.toNat) :
    let d := AccountView.dataPtr (accPtr input accs a)
    ¬ (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + sz) := by
  dsimp only
  have hpa := hv.accPtr_toNat (Nat.le_of_lt ha)
  have hleA := accOffsetNat_add_stride_le_total ha
  have hSlotA := hv.slotsValid a ha
  unfold ValidAccSlot at hSlotA
  simp only [hNd, Bool.false_eq_true, ↓reduceIte] at hSlotA
  have hStrA := spec_stride_ge_data hNd hSlotA.2.2.2.2.2.2.2.2
  have hNo := hv.noWrap
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hd : (AccountView.dataPtr (accPtr input accs a)).toNat = (accPtr input accs a).toNat + 88 := by
    unfold AccountView.dataPtr
    rw [u64_add_toNat_noWrap (by omega), h88]
  omega

private theorem inFieldSpans_bounds {base sz : Ptr} {fs : List FieldSpan} {x : Ptr}
    (hv : SpanValid base sz) (hFit : fs.all (fun f => decide (f.off.toNat + f.size.toNat ≤ sz.toNat)) = true)
    (hx : inFieldSpans base fs x) : base.toNat ≤ x.toNat ∧ x.toNat < base.toNat + sz.toNat := by
  obtain ⟨f, hf, hIn⟩ := hx
  have hF := of_decide_eq_true ((List.all_eq_true.mp hFit) f hf)
  have hV2 := hv.2
  have hBaseOff : (base + f.off).toNat = base.toNat + f.off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h1 := hIn.1
  have h2 := hIn.2
  rw [hBaseOff] at h1 h2
  omega

theorem settle_wall_agree_outside {d m p : Ptr} {slotIdx : UInt64}
    (pf : PFrame d m p) (hi : slotIdx.toNat < 8)
    {s0 s1 : SvmState} (hW : MemStackOr s0 s1 (Wall d m p (legPtrAt p slotIdx)))
    {x : Ptr} (h0 : ¬ (d.toNat ≤ x.toNat ∧ x.toNat < d.toNat + Dex.size.toNat))
    (h1 : ¬ (m.toNat ≤ x.toNat ∧ x.toNat < m.toNat + Market.size.toNat))
    (h2 : ¬ (p.toNat ≤ x.toNat ∧ x.toNat < p.toNat + PflOff.size.toNat))
    (hLo : ACC_MEM_LO.toNat ≤ x.toNat) : s1.mem x = s0.mem x := by
  have hFoot := MemStackOr.weaken (fun y hy => TypedKernelInvPfl.wall_pflFoot pf hi hy) hW
  apply hFoot
  intro hBad
  rcases hBad with hStk | hF
  · have hLoN : ACC_MEM_LO.toNat = 0x400000000 := rfl
    have hHiN : STACK_MEM_HI.toNat = 0x300000000 := rfl
    omega
  · rcases hF with hD | hM | hP
    · exact h0 (inFieldSpans_bounds pf.vd (by decide) hD)
    · exact h1 (inFieldSpans_bounds pf.vm (by decide) hM)
    · exact h2 hP

theorem findMktInTrailLoop_slotPtr {s0 sChk : SvmState} {input lpKey mFound : Ptr}
    {accs : List SerializedAccSpec} {ixLen rem : UInt64}
    (hv : ValidSerializedInput s0 input accs ixLen)
    (hHdr : ∀ j (_hj : j < accs.length),
      sChk.mem (accPtr input accs j) = s0.mem (accPtr input accs j) ∧
      (s0.mem (accPtr input accs j) = ABI.nonDupMarker →
        sChk.readU64 (accPtr input accs j + ABI.accDataLenOffset) =
          s0.readU64 (accPtr input accs j + ABI.accDataLenOffset)))
    {k : Nat} (hk : k + rem.toNat ≤ accs.length) (hNz : mFound ≠ 0)
    (hRun : findMktInTrailLoop (accPtr input accs k) lpKey rem sChk = .ok mFound sChk) :
    ∃ i : Nat, k ≤ i ∧ i < k + rem.toNat ∧ mFound = accPtr input accs i := by
  induction hn : rem.toNat generalizing k rem with
  | zero =>
    unfold findMktInTrailLoop at hRun
    have hNot : ¬ (rem > 0) := by
      intro hgt
      have := UInt64.lt_iff_toNat_lt.mp hgt
      omega
    simp only [hNot, ↓reduceDIte, pure, SolanaM.pure, SvmStep.ok.injEq] at hRun
    exact absurd hRun.1.symm hNz
  | succ r ih =>
    have hGt : rem > 0 := UInt64.lt_iff_toNat_lt.mpr (by
      change 0 < rem.toNat
      omega)
    have hKlt : k < accs.length := by omega
    unfold findMktInTrailLoop at hRun
    simp only [hGt, ↓reduceDIte] at hRun
    have hStep (hNext : (do
          let nxt ← AccountView.nextCursor (accPtr input accs k)
          findMktInTrailLoop nxt lpKey (rem - 1)) sChk = .ok mFound sChk) :
        ∃ i : Nat, k ≤ i ∧ i < k + (r + 1) ∧ mFound = accPtr input accs i := by
      obtain ⟨nxt, s1, hNc, hRec⟩ := (bind_ok_iff ..).mp hNext
      have hNc1 := nextCursor_of_hdr_agree (hHdr k hKlt).1 (hHdr k hKlt).2 (hv.nextCursor_at hKlt)
      obtain ⟨rfl, rfl⟩ := SvmStep.ok.inj (hNc1.symm.trans hNc)
      have hSub : (rem - 1).toNat = r := by
        have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1, hn]
        omega
      obtain ⟨i, hi1, hi2, hEq⟩ := ih (k := k + 1) (rem := rem - 1) (by omega) hRec hSub
      exact ⟨i, by omega, by omega, hEq⟩
    cases hb1 : (sChk.readU8 (accPtr input accs k) == ABI.nonDupMarker)
    · simp only [rawLoadU8, bind, SolanaM.bind, hb1, Bool.false_eq_true, ↓reduceIte] at hRun
      exact hStep hRun
    · simp only [rawLoadU8, bind, SolanaM.bind, hb1, ↓reduceIte] at hRun
      obtain ⟨eqB, sEq, hPeq, hTail⟩ := (bind_ok_iff ..).mp hRun
      have hSEq : sEq = sChk := PureM.pubkeyEq _ _ sChk eqB sEq hPeq
      subst sEq
      cases eqB
      · simp only [Bool.false_eq_true, ↓reduceIte] at hTail
        exact hStep hTail
      · simp only [↓reduceIte, pure, SolanaM.pure, SvmStep.ok.injEq] at hTail
        exact ⟨k, Nat.le_refl _, by omega, hTail.1.symm⟩

end Percolator.Verify.TypedClearDeadLegFresh

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedClearDeadLegFresh."
