import Percolator.Verify.AbstractVaultQueueCpiAuth
import LeanSVM.Verify.Hygiene

/-!
Lifts `authenticCpi_coreCollateral_prop` through `sysInvokeSignedC` (in BOTH `.direct`
and `.committed` writeback modes).
-/

namespace Percolator.Verify.AbstractVaultQueueCpiSys

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs Percolator Percolator.Core
open Percolator.Verify.AbstractInsuranceSpecs
open Percolator.Verify.AbstractVaultQueueCpiGeom Percolator.Verify.AbstractVaultQueueCpiAuth

theorem cpiWritebackDataLen_le_add_max (old newLen : UInt64)
    (hOld : old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64) :
    (cpiWritebackDataLen old newLen).toNat ≤ old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
  have hCap : (cpiCappedDataLen old newLen).toNat ≤ old.toNat + MAX_PERMITTED_DATA_INCREASE.toNat := by
    unfold cpiCappedDataLen
    split
    · split
      · rename_i hLe
        have h1 := UInt64.le_iff_toNat_le.mp hLe
        rwa [u64_add_toNat_noWrap hOld] at h1
      · rw [u64_add_toNat_noWrap hOld]
        exact Nat.le_refl _
    · exact Nat.le_add_right _ _
  unfold cpiWritebackDataLen
  split
  · exact hCap
  · rename_i hGt
    have h1 := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hGt)
    omega

private theorem sub_not_lt_of_not_inSpanNat {x p : UInt64} {w : UInt64} {cap : Nat}
    (hp : p.toNat + cap ≤ 2 ^ 64) (hw : w.toNat ≤ cap) (hNot : ¬ inSpanNat p cap x) :
    ¬ (x - p < w) := fun hlt => by
  have hltN := UInt64.lt_iff_toNat_lt.mp hlt
  rw [UInt64.toNat_sub] at hltN
  have hxlt := x.toNat_lt
  unfold inSpanNat at hNot
  omega

theorem sub_lt_of_add {p : Ptr} {k : Nat} {w : UInt64} (hk : k < w.toNat) :
    (p + UInt64.ofNat k) - p < w := by
  have hSub : (p + UInt64.ofNat k) - p = UInt64.ofNat k := by
    rw [UInt64.add_comm, UInt64.add_sub_cancel]
  rw [hSub, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (Nat.lt_trans hk w.toNat_lt)]
  exact hk

theorem mi_mem_of_cpiMetaInfo {mem : UInt64 → UInt8} {inv : CpiInvocation} {idx : Nat}
    {mi : CpiAccountInfo} (h : cpiMetaInfo mem inv idx = some mi) : mi ∈ inv.infos := by
  unfold cpiMetaInfo at h
  cases hM : (decodeCpiMetas mem inv.metasPtr inv.metasLen.toNat)[idx]? with
  | none => simp [hM] at h
  | some m =>
    simp only [hM, Option.bind_some] at h
    unfold resolveCpiInfo at h
    exact List.mem_of_find?_eq_some h

private theorem sysInvokeSignedC_ok0_parts {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64}
    {s t : SvmState} (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    let res := s.cpiHandler s.mem inv
    cpiPrivilegesValid s.mem inv = true ∧
    res.1 = 0 ∧
    cpiDataLensValid s.mem res.2 inv inv.infos = true ∧
    ∀ x : Ptr, t.mem x =
      if cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) then res.2 x else s.mem x := by
  intro inv res
  unfold sysInvokeSignedC at hCall
  iterate 7
    split at hCall
    · cases hCall
    try dsimp only at hCall
  rename_i hPriv _ hRc _ hLens _
  cases hCall
  simp at hPriv
  refine ⟨hPriv.1, by simpa [res, inv] using hRc, by simpa [inv, res] using hLens, fun x => ?_⟩
  dsimp only
  rw [filterMap_any_contains_eq_cpiAddrWritable (mode := cpiModeOf s inv)]
  rfl

/-- Universal `sysInvokeSignedC` collateral CPI postcondition derived directly from `AuthenticCpi`
(works in BOTH `.direct` AND `.committed` writeback modes). -/
theorem authenticCpi_sysInvoke_collateral {percProgId : Pubkey}
    {ixPtr infosPtr infosLen seedsPtr seedsLen : UInt64} {s t : SvmState} {mi : CpiAccountInfo}
    (hAuth : s.cpiHandler = calleeLinkedProgramCpiHandler percProgId Core.dispatch defaultCpiHandler)
    (hCall : sysInvokeSignedC ixPtr infosPtr infosLen seedsPtr seedsLen s = .ok 0 t)
    (isWithdraw : Bool)
    (hWf : WellFormedCorePflCpi s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (hProg : isProgInv percProgId s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges))
    (hDl : (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataLen = 9)
    (hOp : s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).dataPtr =
      if isWithdraw then IxOp.withdrawCollateral else IxOp.depositCollateral)
    (hMi : cpiMetaInfo s.mem (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges) 1 = some mi)
    (hInfoBounds : ∀ info ∈ (decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges).infos,
      info.lamportsPtr.toNat + 8 ≤ 2 ^ 64 ∧ info.ownerPtr.toNat + 32 ≤ 2 ^ 64 ∧
      (info.infoPtr + 16).toNat + 8 ≤ 2 ^ 64 ∧ (info.lamportsPtr + 8).toNat + 8 ≤ 2 ^ 64 ∧
      info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      info.dataPtr.toNat + (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) ≤ 2 ^ 64) :
    let inv := decodeCpiInvocation s.mem ixPtr infosPtr infosLen seedsPtr seedsLen
      s.callerProgramId s.txDataAllocated s.callerSlotPrivileges
    cpiPrivilegesValid s.mem inv = true ∧
    mi.dataLen = PflOff.size ∧ cpiMetaAllowsWrite s.mem inv mi = true ∧
    (let amt := s.readU64 (inv.dataPtr + 1)
     let cap := s.readU64 (mi.dataPtr + PflOff.capital)
     if isWithdraw then amt.toNat ≤ cap.toNat ∧ t.readU64 (mi.dataPtr + PflOff.capital) = cap - amt
     else cap.toNat + amt.toNat < 2 ^ 64 ∧ t.readU64 (mi.dataPtr + PflOff.capital) = cap + amt) ∧
    (∀ off : Nat, off < PflOff.size.toNat → (off < PflOff.capital.toNat ∨ PflOff.capital.toNat + 8 ≤ off) →
      t.mem (mi.dataPtr + UInt64.ofNat off) = s.mem (mi.dataPtr + UInt64.ofNat off)) ∧
    readPubkey t mi.ownerPtr = percProgId ∧
    t.readU64 (mi.lamportsPtr + 8) = PflOff.size ∧
    (∀ x : Ptr, (∀ info ∈ inv.infos,
      ¬ inSpan info.lamportsPtr 8 x ∧ ¬ inSpan info.ownerPtr 32 x ∧
      ¬ inSpan (info.infoPtr + 16) 8 x ∧ ¬ inSpan (info.lamportsPtr + 8) 8 x ∧
      ¬ inSpanNat info.dataPtr (info.dataLen.toNat + MAX_PERMITTED_DATA_INCREASE.toNat) x) →
      t.mem x = s.mem x) := by
  intro inv
  obtain ⟨hPriv, hRc0, hLens, hWb⟩ := sysInvokeSignedC_ok0_parts hCall
  let res := s.cpiHandler s.mem inv
  have hCallPair : s.cpiHandler s.mem inv = (0, res.2) := Prod.ext hRc0 rfl
  obtain ⟨hMiLen, hAllowW, hOwnEq, hCapOp, hDataKeep, hOwnProp, hLenProp⟩ :=
    authenticCpi_coreCollateral_prop hAuth hWf isWithdraw hCallPair hProg hDl hOp hMi
  have hMiMem : mi ∈ inv.infos := mi_mem_of_cpiMetaInfo hMi
  have hMiLens := List.all_eq_true.mp hLens mi hMiMem
  simp only [hAllowW, hOwnEq, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMiLens
  have hMaxLen : cpiWritebackDataLen mi.dataLen (memReadU64 res.2 (mi.infoPtr + 16)) = PflOff.size := by
    rw [hMiLen, hMiLens.1.1.2.trans hLenProp]
    decide
  have hMiWin (x : Ptr) (hCond : x - mi.ownerPtr < 32 ∨ x - (mi.lamportsPtr + 8) < 8 ∨
      x - mi.dataPtr < PflOff.size) :
      t.mem x = res.2 x := by
    rw [hWb x]
    have hWr : cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) = true := by
      refine List.any_eq_true.mpr ⟨mi, hMiMem, ?_⟩
      dsimp only [cpiAccountWritable, cpiWriteWindowOf]
      rw [hAllowW, hOwnEq]
      dsimp only [CpiWriteWindow.contains]
      rw [hMaxLen]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.or_true, Bool.true_or,
        Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      rcases hCond with h | h | h
      · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h)
    rw [hWr]
    rfl
  have hDataHit (off : Nat) (hOff : off < PflOff.size.toNat) :
      t.mem (mi.dataPtr + UInt64.ofNat off) = res.2 (mi.dataPtr + UInt64.ofNat off) :=
    hMiWin _ (Or.inr (Or.inr (sub_lt_of_add hOff)))
  have hCapEq : t.readU64 (mi.dataPtr + PflOff.capital) = memReadU64 res.2 (mi.dataPtr + PflOff.capital) :=
    (memReadU64_eq_readU64_of_bytes (mem := res.2) (s := t) (fun k hk => by
      rw [u64_add_assoc, show PflOff.capital + UInt64.ofNat k = UInt64.ofNat (PflOff.capital.toNat + k) from by
        rw [UInt64.ofNat_add, UInt64.ofNat_toNat]]
      exact (hDataHit (PflOff.capital.toNat + k) (by
        have : PflOff.capital.toNat = 88 := rfl
        have : PflOff.size.toNat = 976 := rfl
        omega)).symm)).symm
  refine ⟨hPriv, hMiLen, hAllowW, ?_, fun off hOff hOut => (hDataHit off hOff).trans (hDataKeep off hOff hOut),
    ?_, ?_, ?_⟩
  · dsimp only
    rw [hCapEq]
    simpa only [memReadU64_eq_readU64] using hCapOp
  · rw [← hOwnProp]
    exact (memReadPubkey_eq_readPubkey_of_bytes (mem := res.2) (s := t) (fun k hk =>
      (hMiWin _ (Or.inl (sub_lt_of_add (w := 32) hk))).symm)).symm
  · rw [← hLenProp]
    exact (memReadU64_eq_readU64_of_bytes (mem := res.2) (s := t) (fun k hk =>
      (hMiWin _ (Or.inr (Or.inl (sub_lt_of_add (w := 8) hk)))).symm)).symm
  · intro x hOut
    rw [hWb x]
    have hNotWr : cpiAddrWritable s.mem res.2 inv x (cpiModeOf s inv) = false := by
      refine Bool.eq_false_iff.mpr fun hTrue => ?_
      obtain ⟨info, hIn, hAcc⟩ := List.any_eq_true.mp hTrue
      obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := hInfoBounds info hIn
      obtain ⟨hO1, hO2, hO3, hO4, hO5⟩ := hOut info hIn
      unfold cpiAccountWritable cpiWriteWindowOf at hAcc
      cases hAw : cpiMetaAllowsWrite s.mem inv info
      · simp [hAw] at hAcc
      · simp only [hAw, Bool.not_true, Bool.false_eq_true, ↓reduceIte, CpiWriteWindow.contains,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hAcc
        rcases hAcc with ⟨_, h1⟩ | ⟨_, ((h2 | h3) | h4) | h5⟩
        · exact sub_not_lt_of_not_inSpanNat hB1 (Nat.le_refl _) hO1 h1
        · exact sub_not_lt_of_not_inSpanNat hB2 (Nat.le_refl _) hO2 h2
        · exact sub_not_lt_of_not_inSpanNat hB3 (Nat.le_refl _) hO3 h3
        · exact sub_not_lt_of_not_inSpanNat hB4 (Nat.le_refl _) hO4 h4
        · split at h5
          · exact sub_not_lt_of_not_inSpanNat hB6 (cpiWritebackDataLen_le_add_max info.dataLen _ hB5) hO5 h5
          · exact UInt64.not_lt_zero h5
    rw [hNotWr]
    rfl

#print axioms authenticCpi_sysInvoke_collateral

end Percolator.Verify.AbstractVaultQueueCpiSys

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultQueueCpiSys."
