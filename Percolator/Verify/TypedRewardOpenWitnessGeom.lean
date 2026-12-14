import Percolator.Verify.TypedRewardOpenWitnessStage

/-!
Geometry and committed-writeback readback/frame helpers for the 7-account `cpiClaimReward` CPI.
-/

namespace Percolator.Verify.TypedRewardOpenWitnessGeom

open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.Core Percolator.RewardModule
open Percolator.Verify.TypedCoreCpiDischarge
open Percolator.Verify.TypedRewardFullTrace
open Percolator.Verify.TypedRewardOpenWitnessMarshal

theorem u64_sub_lt_of_in {b a n : UInt64}
    (h1 : b.toNat ≤ a.toNat) (h2 : a.toNat < b.toNat + n.toNat) : a - b < n := by
  refine UInt64.lt_iff_toNat_lt.mpr ?_
  rw [u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mpr h1)]
  omega

theorem u64_sub_not_lt_of_out {b a n : UInt64}
    (hNW : b.toNat + n.toNat < 2 ^ 64)
    (hOut : a.toNat < b.toNat ∨ b.toNat + n.toNat ≤ a.toNat) : ¬ (a - b < n) := by
  intro hLt
  have hL := UInt64.lt_iff_toNat_lt.mp hLt
  by_cases hGe : b ≤ a
  · rw [u64_sub_toNat_noWrap hGe] at hL
    have hGeN := UInt64.le_iff_toNat_le.mp hGe
    omega
  · have hLtB : a.toNat < b.toNat := Nat.lt_of_not_le fun h => hGe (UInt64.le_iff_toNat_le.mpr h)
    have hSub : (a - b).toNat = (2 ^ 64 - b.toNat + a.toNat) % 2 ^ 64 := by
      simp [UInt64.toNat_sub]
    have hSum : 2 ^ 64 - b.toNat + a.toNat < 2 ^ 64 := by omega
    rw [hSub, Nat.mod_eq_of_lt hSum] at hL
    omega

theorem cpiWritebackDataLen_self {d : UInt64} (h : d ≤ MAX_ACCOUNT_DATA_LEN) :
    cpiWritebackDataLen d d = d := by
  have hCap : cpiCappedDataLen d d = d := by
    unfold cpiCappedDataLen
    simp
  unfold cpiWritebackDataLen
  rw [hCap]
  simp [h]

theorem exp_len (s : SvmState) (p : Ptr) (vs : List AccountView) :
    (expectedCpiInfosList s p vs).length = vs.length := by
  induction vs generalizing p with
  | nil => rfl
  | cons _ _ ih => simp [expectedCpiInfosList, ih]

theorem exp_getElem_dataLen (s : SvmState) (p : Ptr) (vs : List AccountView) :
    ∀ (k : Nat) (hk : k < (expectedCpiInfosList s p vs).length),
      ((expectedCpiInfosList s p vs)[k]'hk).dataLen =
        s.readU64 ((vs[k]'(by
          rw [← exp_len s p vs]
          exact hk)) + ABI.accDataLenOffset) := by
  induction vs generalizing p with
  | nil =>
    intro k hk
    simp [expectedCpiInfosList] at hk
  | cons a rest ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k' => exact ih (p + 56) k' (by simpa [expectedCpiInfosList] using hk)

theorem getElem_eq_of_list_eq {α : Type} {l1 l2 : List α} (h : l1 = l2) {i : Nat}
    (hi : i < l1.length) : l1[i]'hi = l2[i]'(h ▸ hi) := by
  subst h
  rfl

private theorem pairwise_ne_symm {α : Type} {R : α → α → Prop} (hSym : ∀ x y, R x y → R y x)
    {l : List α} (hP : l.Pairwise R) {i j : Nat} (hi : i < l.length) (hj : j < l.length)
    (hne : i ≠ j) : R (l[i]'hi) (l[j]'hj) := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hP i j hi hj hlt
  · exact hSym _ _ (List.pairwise_iff_getElem.mp hP j i hj hi hgt)

private theorem info_ptrs {info : CpiAccountInfo} {v : AccountView} (h : InfoSlotShape info v) :
    info.ownerPtr.toNat = v.toNat + 40 ∧ info.lamportsPtr.toNat = v.toNat + 72 ∧
    (info.lamportsPtr + 8).toNat = v.toNat + 80 ∧ info.dataPtr.toNat = v.toNat + 88 ∧
    (info.infoPtr + 16).toNat = info.infoPtr.toNat + 16 := by
  have hANW := h.accNW
  have hIHi := h.infoHi
  have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h16 : (16 : UInt64).toNat = 16 := rfl
  have h40 : ABI.accOwnerOffset.toNat = 40 := rfl
  have h72 : ABI.accLamportsOffset.toNat = 72 := rfl
  have h88 : ABI.accDataOffset.toNat = 88 := rfl
  have hLm : info.lamportsPtr.toNat = v.toNat + 72 := by
    rw [h.lamEq, u64_add_toNat_noWrap (by omega), h72]
  exact ⟨by rw [h.ownEq, u64_add_toNat_noWrap (by omega), h40], hLm,
    by rw [u64_add_toNat_noWrap (by omega), hLm, h8],
    by rw [h.dataEq, AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88],
    by rw [u64_add_toNat_noWrap (by omega), h16]⟩

theorem claim_views_geom {s u : SvmState} {call : CpiCallArgs} {ix : LeanSVM.ByteSlice}
    {prog dex mkt auth mint vault dest tok : AccountView}
    (hHi : s.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hMems : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok], inAccMem a 88)
    (hLens : ∀ a ∈ [dex, mkt, auth, mint, vault, dest, tok],
      a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64 ∧
      s.readU64 (a + ABI.accDataLenOffset) ≤ MAX_ACCOUNT_DATA_LEN)
    (hSlotsDisj : ([dex, mkt, auth, mint, vault, dest, tok]).Pairwise fun a b =>
      a.toNat + 88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat ≤ b.toNat ∨
      b.toNat + 88 + (s.readU64 (b + ABI.accDataLenOffset)).toNat ≤ a.toNat)
    (wire : CpiInvokeSpec s u call prog ix
      (claimEntries dex mkt auth mint vault dest tok) [dex, mkt, auth, mint, vault, dest, tok])
    (hLenI : (call.inv u).infos.length = [dex, mkt, auth, mint, vault, dest, tok].length)
    (hInfos : (call.inv u).infos = expectedCpiInfosList s call.infosPtr
      [dex, mkt, auth, mint, vault, dest, tok]) :
    let vs := [dex, mkt, auth, mint, vault, dest, tok]
    (∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (vs[j]'(hLenI ▸ hj))) ∧
    (∀ (j1 j2 : Nat) (h1 : j1 < (call.inv u).infos.length) (h2 : j2 < (call.inv u).infos.length),
      j1 ≠ j2 →
      ((vs[j1]'(hLenI ▸ h1)).toNat + 88 + ((call.inv u).infos[j1]'h1).dataLen.toNat ≤ (vs[j2]'(hLenI ▸ h2)).toNat ∨
       (vs[j2]'(hLenI ▸ h2)).toNat + 88 + ((call.inv u).infos[j2]'h2).dataLen.toNat ≤ (vs[j1]'(hLenI ▸ h1)).toNat) ∧
      (((call.inv u).infos[j1]'h1).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j2]'h2).infoPtr.toNat ∨
       ((call.inv u).infos[j2]'h2).infoPtr.toNat + 24 ≤ ((call.inv u).infos[j1]'h1).infoPtr.toNat)) ∧
    (∀ i (hi : i < (call.inv u).infos.length),
      ((call.inv u).infos[i]'hi).dataLen = memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) ∧
      ((call.inv u).infos[i]'hi).dataLen ≤ MAX_ACCOUNT_DATA_LEN) := by
  intro vs
  have hDlEq : ∀ (k : Nat) (hk : k < (call.inv u).infos.length),
      ((call.inv u).infos[k]'hk).dataLen = s.readU64 ((vs[k]'(hLenI ▸ hk)) + ABI.accDataLenOffset) := fun k hk => by
    rw [getElem_eq_of_list_eq hInfos hk]
    exact exp_getElem_dataLen s call.infosPtr vs k (hInfos ▸ hk)
  have hSh : ∀ (j : Nat) (hj : j < (call.inv u).infos.length),
      InfoSlotShape ((call.inv u).infos[j]'hj) (vs[j]'(hLenI ▸ hj)) := fun j hj => by
    obtain ⟨_, hShJ⟩ := expectedCpiInfosList_shape call.infosPtr vs wire.infosEnd hMems
      (fun a ha => by
        have := (hLens a ha).1
        omega) j (hInfos ▸ hj)
    rw [getElem_eq_of_list_eq hInfos hj]
    exact hShJ
  refine ⟨hSh, fun j1 j2 h1 h2 hne => ?_, fun i hi => ?_⟩
  · have hD := pairwise_ne_symm (fun _ _ h => h.symm) hSlotsDisj (i := j1) (j := j2) (hLenI ▸ h1) (hLenI ▸ h2) hne
    have hP := expectedCpiInfosList_disjoint_ptrs (s := s) call.infosPtr vs wire.infosEnd j1 j2
      (hInfos ▸ h1) (hInfos ▸ h2) hne
    rw [hDlEq j1 h1, hDlEq j2 h2, getElem_eq_of_list_eq hInfos h1, getElem_eq_of_list_eq hInfos h2]
    exact ⟨hD, hP⟩
  · have hIn : vs[i]'(hLenI ▸ hi) ∈ vs := List.getElem_mem _
    have hVi := hMems _ hIn
    have hV1 := hVi.1
    have hV2 := hVi.2
    obtain ⟨_, _, hPtr80, _, _⟩ := info_ptrs (hSh i hi)
    have h80 : ABI.accDataLenOffset.toNat = 80 := rfl
    have hEq80 : ((call.inv u).infos[i]'hi).lamportsPtr + 8 = (vs[i]'(hLenI ▸ hi)) + ABI.accDataLenOffset :=
      UInt64.toNat_inj.mp (by rw [hPtr80, u64_add_toNat_noWrap (by omega), h80])
    have hMem80 : memReadU64 u.mem (((call.inv u).infos[i]'hi).lamportsPtr + 8) =
        s.readU64 ((vs[i]'(hLenI ▸ hi)) + ABI.accDataLenOffset) := by
      rw [hEq80, memReadU64_eq_readU64 u]
      have h80NW : ((vs[i]'(hLenI ▸ hi)) + ABI.accDataLenOffset).toNat = _ + 80 := u64_add_toNat_noWrap (by omega)
      exact claim_above_u64 wire hHi (by omega) (by omega)
    rw [hDlEq i hi, hMem80]
    exact ⟨rfl, (hLens _ hIn).2⟩

theorem committed_read64 {z : SvmState} {inv : CpiInvocation} {prop : UInt64 → UInt8}
    {cs' : SvmState} {info : CpiAccountInfo} {slot : AccountView} {off : UInt64}
    (hMem : info ∈ inv.infos) (hW : cpiMetaAllowsWrite z.mem inv info = true)
    (hLeMax : info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hLenEq : memReadU64 prop (info.infoPtr + 16) = info.dataLen)
    (hOff : off.toNat + 8 ≤ info.dataLen.toNat)
    (hNW : info.dataPtr.toNat + info.dataLen.toNat < 2 ^ 64)
    (hSlotNW : slot.dataPtr.toNat + info.dataLen.toNat < 2 ^ 64)
    (hRb : ∀ k : Nat, k < info.dataLen.toNat →
      prop (info.dataPtr + UInt64.ofNat k) = cs'.mem (slot.dataPtr + UInt64.ofNat k)) :
    let m' : UInt64 → UInt8 := fun a =>
      if (inv.infos.filterMap (cpiWriteWindowOf z.mem prop inv · .committed)).any (·.contains a)
      then prop a else z.mem a
    memReadU64 m' (info.dataPtr + off) = cs'.readU64 (slot.dataPtr + off) := by
  intro m'
  rw [← memReadU64_eq_readU64 cs']
  refine memReadU64_eq_of_8bytes_ptrs fun k hk => ?_
  have hK : info.dataPtr + off + UInt64.ofNat k = info.dataPtr + UInt64.ofNat (off.toNat + k) := by
    refine UInt64.toNat_inj.mp ?_
    have h1 := u64_add_toNat_noWrap (a := info.dataPtr) (b := off) (by omega)
    have h2 := u64_add_ofNat_toNat_noWrap (a := info.dataPtr + off) (k := k) (by omega)
    have h3 := u64_add_ofNat_toNat_noWrap (a := info.dataPtr) (k := off.toNat + k) (by omega)
    omega
  have hS : slot.dataPtr + off + UInt64.ofNat k = slot.dataPtr + UInt64.ofNat (off.toNat + k) := by
    refine UInt64.toNat_inj.mp ?_
    have h1 := u64_add_toNat_noWrap (a := slot.dataPtr) (b := off) (by omega)
    have h2 := u64_add_ofNat_toNat_noWrap (a := slot.dataPtr + off) (k := k) (by omega)
    have h3 := u64_add_ofNat_toNat_noWrap (a := slot.dataPtr) (k := off.toNat + k) (by omega)
    omega
  rw [hK, hS]
  have hWin : ∃ w ∈ inv.infos.filterMap (cpiWriteWindowOf z.mem prop inv · .committed),
      w.contains (info.dataPtr + UInt64.ofNat (off.toNat + k)) = true := by
    refine ⟨⟨info.lamportsPtr, true, info.ownerPtr, info.infoPtr, info.dataPtr, info.dataLen, true⟩, ?_, ?_⟩
    · refine List.mem_filterMap.mpr ⟨info, hMem, ?_⟩
      unfold cpiWriteWindowOf
      have hCom : (CpiWritebackMode.committed == .committed) = true := rfl
      simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCom, Bool.true_or, Bool.or_true,
        hLenEq, cpiWritebackDataLen_self hLeMax]
    · unfold CpiWriteWindow.contains
      have hAdd := u64_add_ofNat_toNat_noWrap (a := info.dataPtr) (k := off.toNat + k) (by omega)
      have hLt : info.dataPtr + UInt64.ofNat (off.toNat + k) - info.dataPtr < info.dataLen :=
        u64_sub_lt_of_in (by omega) (by omega)
      simp only [decide_eq_true hLt, Bool.or_true, Bool.and_true]
  have hAny : (inv.infos.filterMap (cpiWriteWindowOf z.mem prop inv · .committed)).any
      (·.contains (info.dataPtr + UInt64.ofNat (off.toNat + k))) = true :=
    List.any_eq_true.mpr hWin
  dsimp only [m']
  rw [hAny]
  simp only [↓reduceIte]
  exact hRb (off.toNat + k) (by omega)

theorem committed_outside {s z : SvmState} {inv : CpiInvocation} {prop : UInt64 → UInt8}
    {vs : List AccountView}
    (hLen : inv.infos.length = vs.length)
    (hSh : ∀ (j : Nat) (hj : j < inv.infos.length), InfoSlotShape (inv.infos[j]'hj) (vs[j]'(by omega)))
    (hDl : ∀ (j : Nat) (hj : j < inv.infos.length),
      (inv.infos[j]'hj).dataLen = s.readU64 ((vs[j]'(by omega)) + ABI.accDataLenOffset))
    (hMax : ∀ (j : Nat) (hj : j < inv.infos.length), (inv.infos[j]'hj).dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hNewLen : ∀ (j : Nat) (hj : j < inv.infos.length),
      cpiMetaAllowsWrite z.mem inv (inv.infos[j]'hj) = true →
      memReadU64 prop ((inv.infos[j]'hj).infoPtr + 16) = (inv.infos[j]'hj).dataLen)
    {x : UInt64} (hx : STACK_MEM_HI.toNat ≤ x.toNat)
    (hNotIn : ∀ a ∈ vs, ¬ inSpanNat a (88 + (s.readU64 (a + ABI.accDataLenOffset)).toNat) x) :
    (inv.infos.filterMap (cpiWriteWindowOf z.mem prop inv · .committed)).any (·.contains x) = false := by
  rw [Bool.eq_false_iff]
  intro hAny
  obtain ⟨w, hwMem, hwC⟩ := List.any_eq_true.mp hAny
  obtain ⟨info, hiMem, hwEq⟩ := List.mem_filterMap.mp hwMem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiMem
  have hShJ := hSh j hj
  have hDlN : (inv.infos[j]'hj).dataLen.toNat = (s.readU64 ((vs[j]'(by omega)) + ABI.accDataLenOffset)).toNat :=
    congrArg UInt64.toNat (hDl j hj)
  have hOutJ := hNotIn (vs[j]'(by omega)) (List.getElem_mem (by omega))
  unfold inSpanNat at hOutJ
  obtain ⟨owNW, lmNW, lnNW, dtNW, ipNW⟩ := info_ptrs hShJ
  have hIHi := hShJ.infoHi
  have hANW := hShJ.accNW
  unfold cpiWriteWindowOf at hwEq
  cases hWj : cpiMetaAllowsWrite z.mem inv (inv.infos[j]'hj) with
  | false => simp [hWj] at hwEq
  | true =>
    have hCom : (CpiWritebackMode.committed == .committed) = true := rfl
    simp only [hWj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCom, Bool.true_or, Bool.or_true,
      Option.some.injEq] at hwEq
    rw [← hwEq] at hwC
    unfold CpiWriteWindow.contains at hwC
    rw [hNewLen j hj hWj, cpiWritebackDataLen_self (hMax j hj)] at hwC
    have hS1 : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have h32 : (32 : UInt64).toNat = 32 := rfl
    have hN1 := u64_sub_not_lt_of_out (a := x) (b := (inv.infos[j]'hj).lamportsPtr) (n := 8)
      (by omega) (by omega)
    have hN2 := u64_sub_not_lt_of_out (a := x) (b := (inv.infos[j]'hj).ownerPtr) (n := 32)
      (by omega) (by omega)
    have hN3 := u64_sub_not_lt_of_out (a := x) (b := (inv.infos[j]'hj).infoPtr + 16) (n := 8)
      (by omega) (by omega)
    have hN4 := u64_sub_not_lt_of_out (a := x) (b := (inv.infos[j]'hj).lamportsPtr + 8) (n := 8)
      (by omega) (by omega)
    have hN5 := u64_sub_not_lt_of_out (a := x) (b := (inv.infos[j]'hj).dataPtr)
      (n := (inv.infos[j]'hj).dataLen) (by omega) (by omega)
    simp only [decide_eq_false hN1, decide_eq_false hN2, decide_eq_false hN3,
      decide_eq_false hN4, decide_eq_false hN5, Bool.and_false, Bool.or_self] at hwC
    cases hwC

theorem committed_read_len {z : SvmState} {inv : CpiInvocation} {prop : UInt64 → UInt8}
    {info : CpiAccountInfo}
    (hMem : info ∈ inv.infos) (hW : cpiMetaAllowsWrite z.mem inv info = true)
    (hNW : (info.lamportsPtr + 8).toNat + 8 < 2 ^ 64) :
    let m' : UInt64 → UInt8 := fun a =>
      if (inv.infos.filterMap (cpiWriteWindowOf z.mem prop inv · .committed)).any (·.contains a)
      then prop a else z.mem a
    memReadU64 m' (info.lamportsPtr + 8) = memReadU64 prop (info.lamportsPtr + 8) := by
  intro m'
  refine memReadU64_eq_of_8bytes_ptrs fun k hk => ?_
  have hWin : ∃ w ∈ inv.infos.filterMap (cpiWriteWindowOf z.mem prop inv · .committed),
      w.contains (info.lamportsPtr + 8 + UInt64.ofNat k) = true := by
    refine ⟨⟨info.lamportsPtr, true, info.ownerPtr, info.infoPtr, info.dataPtr,
      cpiWritebackDataLen info.dataLen (memReadU64 prop (info.infoPtr + 16)), true⟩, ?_, ?_⟩
    · refine List.mem_filterMap.mpr ⟨info, hMem, ?_⟩
      unfold cpiWriteWindowOf
      have hCom : (CpiWritebackMode.committed == .committed) = true := rfl
      simp only [hW, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hCom, Bool.true_or, Bool.or_true]
    · unfold CpiWriteWindow.contains
      have hAdd := u64_add_ofNat_toNat_noWrap (a := info.lamportsPtr + 8) (k := k) (by omega)
      have h8 : (8 : UInt64).toNat = 8 := rfl
      have hLt : info.lamportsPtr + 8 + UInt64.ofNat k - (info.lamportsPtr + 8) < 8 :=
        u64_sub_lt_of_in (by omega) (by omega)
      simp only [decide_eq_true hLt, Bool.or_true, Bool.true_or, Bool.and_true]
  dsimp only [m']
  rw [List.any_eq_true.mpr hWin]
  simp only [↓reduceIte]

end Percolator.Verify.TypedRewardOpenWitnessGeom

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardOpenWitnessGeom."
