import Percolator.Verify.TypedVaultQueueCpiSys
import Percolator.Verify.AbstractShareLedgerVaultOpsD
import LeanSVM.Verify.Hygiene

/-!
Proves `WellFormedCorePflCpi` and CPI writeback pointer bounds automatically from any
injective `OriginalSlotLayout` binding, plus disjointness of an unreferenced slot (e.g. slot 0).
-/

namespace Percolator.Verify.TypedVaultQueueCpiBind

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs
open Percolator.Verify.TypedInsuranceSpecs Percolator.Verify.AbstractShareLedgerVaultOps
open Percolator.Verify.TypedVaultQueueCpiGeom Percolator.Verify.TypedVaultQueueCpiSys

private theorem binds_index_eq {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {info : CpiAccountInfo} {i j : ι} (hi : L.Binds info i) (hj : L.Binds info j) : i = j := by
  by_cases he : i = j
  · exact he
  · have hd := L.disjoint i j he
    have h1 := L.dataPtr_toNat i
    have h2 := L.dataPtr_toNat j
    have hEq := congrArg UInt64.toNat (hi.2.2.2.1.symm.trans hj.2.2.2.1)
    have hFi := L.fits i
    omega

/-- Any `CpiInvocation` whose infos bind injectively to distinct non-dup slots of an
`OriginalSlotLayout` automatically satisfies `WellFormedCorePflCpi` and `hInfoBounds`. -/
theorem wellFormed_of_slot_binding {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {mem : UInt64 → UInt8} {inv : CpiInvocation}
    (hDataNW : inv.dataPtr.toNat + 9 ≤ 2 ^ 64)
    (hBind : ∀ info ∈ inv.infos, ∃ i, L.Binds info i ∧ info.dataLen.toNat ≤ L.origLen i)
    (hInj : ∀ a ∈ inv.infos, ∀ b ∈ inv.infos, ∀ i, L.Binds a i → L.Binds b i → a = b) :
    WellFormedCorePflCpi mem inv ∧
    (∀ info ∈ inv.infos,
      info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
      (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧ (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
      info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      info.dataPtr.toNat + (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) ≤ 2 ^ 64) := by
  have hStk : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hBounds (info : CpiAccountInfo) (hIn : info ∈ inv.infos) :
      info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
      (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧ (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
      info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      info.dataPtr.toNat + (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) ≤ 2 ^ 64 := by
    obtain ⟨i, hb, hdl⟩ := hBind info hIn
    have hF := L.fits i
    rw [hb.2.1, hb.2.2.1, hb.2.2.2.1, L.ownerPtr_toNat, L.lamportsPtr_toNat,
      L.lengthPtr_toNat, L.dataPtr_toNat]
    have := hb.2.2.2.2
    omega
  have hDisj (a b : CpiAccountInfo) (ha : a ∈ inv.infos) (hb : b ∈ inv.infos) (hne : a ≠ b) :
      ∃ i j, i ≠ j ∧ L.Binds a i ∧ L.Binds b j ∧
        a.dataLen.toNat ≤ L.origLen i ∧ b.dataLen.toNat ≤ L.origLen j := by
    obtain ⟨i, hba, hda⟩ := hBind a ha
    obtain ⟨j, hbb, hdb⟩ := hBind b hb
    exact ⟨i, j, fun h => hne (hInj a ha b hb i hba (h ▸ hbb)), hba, hbb, hda, hdb⟩
  refine ⟨⟨⟨hDataNW, fun mi hMi => ?_⟩, fun mi hMi => ?_⟩, hBounds⟩
  · have hMiIn := mi_mem_of_cpiMetaInfo hMi
    obtain ⟨i, hbi, hdi⟩ := hBind mi hMiIn
    have hF := L.fits i
    have hA := L.above i
    refine ⟨?_, ?_, fun info hIn hne => ?_⟩
    · rw [hbi.2.2.2.1, L.dataPtr_toNat]
      omega
    · unfold spansDisjoint
      rw [hbi.2.2.1, hbi.2.2.2.1, L.lamportsPtr_toNat, L.dataPtr_toNat]
      omega
    · obtain ⟨j, i', hji, hbj, hbi', hdj, _⟩ := hDisj info mi hIn hMiIn hne
      have hEq : i' = i := binds_index_eq hbi' hbi
      subst i'
      have hDj := L.disjoint j i hji
      have hFj := L.fits j
      have hAj := L.above j
      have hInf := hbj.2.2.2.2
      unfold spansDisjoint
      rw [hbj.2.1, hbj.2.2.1, hbj.2.2.2.1, hbi.2.2.2.1, L.ownerPtr_toNat, L.lamportsPtr_toNat,
        L.lengthPtr_toNat, L.dataPtr_toNat, L.dataPtr_toNat]
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  · have hMiIn := mi_mem_of_cpiMetaInfo hMi
    obtain ⟨i, hbi, hdi⟩ := hBind mi hMiIn
    have hF := L.fits i
    have hA := L.above i
    have hInf := hbi.2.2.2.2
    have hO : mi.ownerPtr.toNat = (L.slotPtr i).toNat + 40 := by
      rw [hbi.2.1, L.ownerPtr_toNat]
    have hLmp : mi.lamportsPtr.toNat = (L.slotPtr i).toNat + 72 := by
      rw [hbi.2.2.1, L.lamportsPtr_toNat]
    have hLen : (mi.lamportsPtr + 8).toNat = (L.slotPtr i).toNat + 80 := by
      rw [hbi.2.2.1, L.lengthPtr_toNat]
    have hDat : mi.dataPtr.toNat = (L.slotPtr i).toNat + 88 := by
      rw [hbi.2.2.2.1, L.dataPtr_toNat]
    have hSD {a b wa wb : UInt64} (h : a.toNat + wa.toNat ≤ b.toNat ∨ b.toNat + wb.toNat ≤ a.toNat) :
        spansDisjoint a wa b wb := h
    refine ⟨by omega, by omega,
      hSD (by omega), hSD (by omega), hSD (by omega), hSD (by omega),
      hSD (by omega), hSD (by omega), hSD (by omega), fun info hIn hne => ?_⟩
    obtain ⟨j, i', hji, hbj, hbi', hdj, _⟩ := hDisj info mi hIn hMiIn hne
    have hEq : i' = i := binds_index_eq hbi' hbi
    subst i'
    have hDj := L.disjoint j i hji
    have hFj := L.fits j
    have hAj := L.above j
    have hInfJ := hbj.2.2.2.2
    unfold spansDisjoint
    rw [hbj.2.1, hbj.2.2.1, hbj.2.2.2.1, L.ownerPtr_toNat, L.lamportsPtr_toNat,
      L.lengthPtr_toNat, L.dataPtr_toNat]
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

/-- Any address inside an unreferenced slot `k` of `L` is outside every CPI info write window. -/
theorem slot_outside_cpi_infos {ι : Type} [DecidableEq ι] {L : OriginalSlotLayout ι}
    {inv : CpiInvocation} {k : ι} {x : Ptr}
    (hBind : ∀ info ∈ inv.infos, ∃ i, i ≠ k ∧ L.Binds info i ∧ info.dataLen.toNat ≤ L.origLen i)
    (hxLo : (L.slotPtr k).toNat ≤ x.toNat)
    (hxHi : x.toNat < (L.slotPtr k).toNat + 88 + L.origLen k + 10240) :
    ∀ info ∈ inv.infos,
      ¬ inSpan info.lamportsPtr 8 x ∧ ¬ inSpan info.ownerPtr 32 x ∧
      ¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x ∧
      ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x := by
  intro info hIn
  obtain ⟨i, hne, hb, hdl⟩ := hBind info hIn
  have hDj := L.disjoint i k hne
  have hAk := L.above k
  have hInf := hb.2.2.2.2
  have hMax : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have hO : info.ownerPtr.toNat = (L.slotPtr i).toNat + 40 := by
    rw [hb.2.1, L.ownerPtr_toNat]
  have hLmp : info.lamportsPtr.toNat = (L.slotPtr i).toNat + 72 := by
    rw [hb.2.2.1, L.lamportsPtr_toNat]
  have hLen : (info.lamportsPtr + 8).toNat = (L.slotPtr i).toNat + 80 := by
    rw [hb.2.2.1, L.lengthPtr_toNat]
  have hDat : info.dataPtr.toNat = (L.slotPtr i).toNat + 88 := by
    rw [hb.2.2.2.1, L.dataPtr_toNat]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold inSpan at h
    omega
  · unfold inSpan at h
    omega
  · unfold inSpan at h
    omega
  · unfold inSpan at h
    omega
  · unfold inSpanNat at h
    omega

/-- Extract both `op` (byte 0) and `amt` (bytes 1..8) from a 9-byte CPI payload. -/
theorem op_and_u64_of_memReadBytes {u : SvmState} {p : Ptr} {op : UInt8} {amt : UInt64}
    (hNW : p.toNat + 9 ≤ 2 ^ 64)
    (h : memReadBytes u.mem p 9 = [op] ++ u64ToLeBytes amt) :
    u.mem p = op ∧ u.readU64 (p + 1) = amt := by
  have hP1 : (p + 1).toNat = p.toNat + 1 := u64_add_ofNat_toNat_noWrap (k := 1) (by omega)
  have hNW8 : (p + 1).toNat + 8 ≤ 2 ^ 64 := by omega
  have hTail : memReadBytes u.mem (p + 1) 8 = u64ToLeBytes amt := by
    simp only [memReadBytes, List.singleton_append, List.cons.injEq] at h
    exact h.2
  have hRef : memReadBytes (u.writeU64 (p + 1) amt).mem (p + 1) 8 = u64ToLeBytes amt :=
    (CpiInvokeAuto.BytesReady.of_u64 hNW8 (SvmState.readU64_writeU64_same u (p + 1) amt)).2
  have hEqB : memReadBytes u.mem (p + 1) 8 = memReadBytes (u.writeU64 (p + 1) amt).mem (p + 1) 8 :=
    hTail.trans hRef.symm
  refine ⟨by simp only [memReadBytes, List.singleton_append, List.cons.injEq] at h
             exact h.1, ?_⟩
  have hRd : u.readU64 (p + 1) = (u.writeU64 (p + 1) amt).readU64 (p + 1) :=
    readU64_eq_of_memEqRange hNW8 (fun x hx => by
      unfold inSpan at hx
      change (p + 1).toNat ≤ x.toNat ∧ x.toNat < (p + 1).toNat + 8 at hx
      let k := x.toNat - (p + 1).toNat
      have hk : k < 8 := by omega
      have hxEq : x = (p + 1) + UInt64.ofNat k := UInt64.toNat_inj.mp (by
        rw [u64_add_ofNat_toNat_noWrap (by omega)]
        omega)
      rw [hxEq]
      have hGet := congrArg (fun l => l[k]?) hEqB
      have hAt (m : UInt64 → UInt8) :
          (memReadBytes m (p + 1) 8)[k]? = some (m ((p + 1) + UInt64.ofNat k)) := by
        have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
        rcases hc with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
        · rw [h0]
          simp [memReadBytes]
        · rw [h1]
          simp [memReadBytes, u64_add_assoc]
        · rw [h2]
          simp [memReadBytes, u64_add_assoc]
        · rw [h3]
          simp [memReadBytes, u64_add_assoc]
        · rw [h4]
          simp [memReadBytes, u64_add_assoc]
        · rw [h5]
          simp [memReadBytes, u64_add_assoc]
        · rw [h6]
          simp [memReadBytes, u64_add_assoc]
        · rw [h7]
          simp [memReadBytes, u64_add_assoc]
      rw [hAt u.mem, hAt (u.writeU64 (p + 1) amt).mem] at hGet
      exact Option.some.inj hGet)
  exact hRd.trans (SvmState.readU64_writeU64_same u (p + 1) amt)

#print axioms wellFormed_of_slot_binding
#print axioms slot_outside_cpi_infos
#print axioms op_and_u64_of_memReadBytes

end Percolator.Verify.TypedVaultQueueCpiBind

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultQueueCpiBind."
