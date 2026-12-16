import Percolator.Verify.AbstractVaultWithdrawFullE
namespace Percolator.Verify.AbstractVaultWithdrawFull
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.TxForward LeanSVM.Verify.MathSpecs
open Percolator Percolator.PercolatorVault LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem inAccMem_sub)
open Percolator.Verify.AbstractReduceOnlySeq
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawMarket
theorem writeMetaInfo1_ok {s0 s : SvmState} {mP iP : Ptr} {cur : AccountView}
    (hmP : mP.toNat + 16 ≤ iP.toNat) (hiP : iP.toNat + 56 ≤ STACK_MEM_HI.toNat)
    (hm : inAccMem cur 88) (hAbv : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x) :
    ∃ t1 t2, CPI.writeMeta mP cur 0 0 s = .ok () t1 ∧ CPI.writeAccountInfo iP cur t1 = .ok () t2 ∧
      MemOnly s t2 ∧ MetasReady t2 mP [(cur, 0, 0)] ∧ InfosReady s0 t2 iP [cur] ∧
      ∀ x : Ptr, ¬ inSpanNat mP 16 x → ¬ inSpanNat iP 56 x → t2.mem x = s.mem x := by
  have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  obtain ⟨t1, hM1raw⟩ := writeMetasList_ok [(cur, 0, 0)] mP s
  obtain ⟨_, _, hM1, hnil⟩ := (bind_ok_iff ..).mp hM1raw
  cases hnil
  have hmOut : ∀ x : Ptr, ¬ inSpanNat mP 16 x → t1.mem x = s.mem x :=
    (writeMetasList_ok_spec [(cur, 0, 0)] mP s _ (show mP.toNat + 16 * 1 < 2 ^ 64 by omega) hM1raw).2.2.2.2.2.2
  obtain ⟨t2, hI1raw⟩ := writeInfosList_ok [cur] iP t1
  obtain ⟨_, _, hI1, hnil⟩ := (bind_ok_iff ..).mp hI1raw
  cases hnil
  have hAbv1 : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t1.mem x = s0.mem x := fun x hx =>
    (hmOut x (by
      unfold inSpanNat
      omega)).trans (hAbv x hx)
  have hWin1 : ∀ a ∈ [cur], AccWindow a := fun a ha =>
    List.mem_singleton.mp ha ▸ AccWindow.of_inAccMem88 hm
  have hIr := InfosReady.of_write (show iP.toNat + 56 * 1 ≤ STACK_MEM_HI.toNat by omega) hWin1 hAbv1 hI1raw
  have hiOut := (writeInfosList_accMem_spec hIr.1 hWin1 hAbv1 hI1raw).2.2.2.2.2.2.2
  exact ⟨t1, t2, hM1, hI1, (writeMetasList_memOnly _ _ hM1raw).trans (writeInfosList_memOnly _ _ hI1raw),
    (MetasReady.of_write (show mP.toNat + 16 * 1 ≤ STACK_MEM_HI.toNat by omega) hM1raw).preserve hiOut
      (fun x (hx : inSpanNat mP 16 x) => by
        unfold inSpanNat at hx ⊢
        omega),
    hIr, fun x hnx1 hnx2 => (hiOut x hnx2).trans (hmOut x hnx1)⟩
theorem ptr_stride_step {b i : Ptr} {d : Nat} (hd : d < 2 ^ 64)
    (h1 : b.toNat + d * (i.toNat + 1) < 2 ^ 64) (hi : i.toNat + 1 < 2 ^ 64) :
    b + i * UInt64.ofNat d + UInt64.ofNat (d * 1) = b + (i + 1) * UInt64.ofNat d := by
  have ed := u64_ofNat_toNat_lt hd
  have e1 : (1 : UInt64).toNat = 1 := rfl
  have hmul : d * (i.toNat + 1) = d * i.toNat + d := Nat.mul_succ d i.toNat
  have hi1 : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by omega)
  have ha := u64_add_mul_toNat (b := b) (i := i) (d := UInt64.ofNat d) (by
    rw [ed]
    omega)
  have hb := u64_add_mul_toNat (b := b) (i := i + 1) (d := UInt64.ofNat d) (by
    rw [ed, hi1]
    omega)
  rw [ed] at ha hb
  have hd1 : (UInt64.ofNat (d * 1)).toNat = d := (Nat.mul_one d).symm ▸ ed
  exact UInt64.toNat_inj.mp (by
    rw [u64_add_toNat_noWrap (by omega), hd1, ha, hb, hi1]
    omega)
theorem appendTrailReadonlyLoop_ok (s0 : SvmState) (mBase iBase : Ptr) (nTotal : Nat)
    (hn8 : nTotal ≤ 8) (hmBound : mBase.toNat + 16 * nTotal ≤ iBase.toNat)
    (hiBound : iBase.toNat + 56 * nTotal ≤ STACK_MEM_HI.toNat) :
    ∀ (tail : List AccountView) (cur i : Ptr) (s : SvmState),
      i.toNat + tail.length = nTotal → 0 < tail.length →
      (∀ m ∈ tail, inAccMem m 88) → (∀ m ∈ tail, s.readU8 m = ABI.nonDupMarker) →
      TrailCursors cur tail s → (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s.mem x = s0.mem x) →
      ∃ t, appendTrailReadonlyLoop cur mBase iBase i (UInt64.ofNat nTotal) s = .ok () t ∧
        MemOnly s t ∧ MetasReady t (mBase + i * 16) (trailEntries tail) ∧
        InfosReady s0 t (iBase + i * 56) tail ∧
        ∀ x : Ptr, ¬ inSpanNat (mBase + i * 16) (16 * tail.length) x →
          ¬ inSpanNat (iBase + i * 56) (56 * tail.length) x → t.mem x = s.mem x := by
  intro tail
  induction tail with
  | nil =>
    intro _ _ _ _ hpos
    cases hpos
  | cons m rest ih =>
    intro cur i s hiEq _ hm hnd hc hAbv
    have hS : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
    have hiLT : i.toNat < nTotal := by
      simp only [List.length_cons] at hiEq
      omega
    obtain rfl : cur = m := by
      cases rest with
      | nil => exact hc
      | cons _ _ => exact hc.1
    have hmJ : ∀ j : Ptr, j.toNat ≤ nTotal → (mBase + j * 16).toNat = mBase.toNat + 16 * j.toNat := fun j hj =>
      u64_add_mul_toNat (d := 16) (by change mBase.toNat + 16 * j.toNat < _
                                      omega)
    have hiJ : ∀ j : Ptr, j.toNat ≤ nTotal → (iBase + j * 56).toNat = iBase.toNat + 56 * j.toNat := fun j hj =>
      u64_add_mul_toNat (d := 56) (by change iBase.toNat + 56 * j.toNat < _
                                      omega)
    have hiAdd : (i + 1).toNat = i.toNat + 1 := u64_add_toNat_noWrap (by change i.toNat + 1 < _
                                                                         omega)
    have hm16 := hmJ i (by omega)
    have hi56 := hiJ i (by omega)
    have hm16N := hmJ (i + 1) (by omega)
    have hi56N := hiJ (i + 1) (by omega)
    rw [hiAdd] at hm16N hi56N
    have hCond1 : i < 16 := UInt64.lt_iff_toNat_lt.mpr (by change i.toNat < 16
                                                           omega)
    have hCond2 : i < UInt64.ofNat nTotal := UInt64.lt_iff_toNat_lt.mpr (by
      rw [u64_ofNat_toNat_lt (by omega)]
      exact hiLT)
    obtain ⟨t1, t2, hM1, hI1, hMem12, hMr2, hIr2, hFrame2⟩ := writeMetaInfo1_ok
      (mP := mBase + i * 16) (iP := iBase + i * 56) (by omega) (by omega) (hm cur (by simp)) hAbv
    rw [appendTrailReadonlyLoop]
    simp only [hCond1, ↓reduceDIte, hCond2, ↓reduceIte]
    rw [bind_okV (nd_ok (hnd cur (by simp))), bind_okV hM1, bind_okV hI1]
    cases rest with
    | nil =>
      have hnNext : ¬ (i + 1 < UInt64.ofNat nTotal) := fun hlt => by
        have hltNat := UInt64.lt_iff_toNat_lt.mp hlt
        simp only [List.length_singleton] at hiEq
        rw [hiAdd, u64_ofNat_toNat_lt (by omega)] at hltNat
        omega
      simp only [hnNext, ↓reduceIte, pure]
      exact ⟨t2, rfl, hMem12, hMr2, hIr2, hFrame2⟩
    | cons m' tl =>
      have hL : (m' :: tl).length = tl.length + 1 ∧ (cur :: m' :: tl).length = tl.length + 2 := ⟨rfl, rfl⟩
      simp only [List.length_cons] at hiEq
      have hnNext : i + 1 < UInt64.ofNat nTotal := UInt64.lt_iff_toNat_lt.mpr (by
        rw [hiAdd, u64_ofNat_toNat_lt (by omega)]
        omega)
      have hAbv2 : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → t2.mem x = s.mem x := fun x hx =>
        hFrame2 x (by unfold inSpanNat
                      omega) (by unfold inSpanNat
                                 omega)
      have hcAll := TrailCursors.of_above hAbv2 hm hc
      obtain ⟨t, hTail, hMemTail, hMrTail, hIrTail, hFrTail⟩ :=
        ih m' (i + 1) t2 (by omega) (by simp)
          (fun q hq => hm q (List.mem_cons_of_mem _ hq))
          (fun q hq => (hAbv2 q (hm q (List.mem_cons_of_mem _ hq)).1).trans (hnd q (List.mem_cons_of_mem _ hq)))
          hcAll.2.2 (fun x hx => (hAbv2 x hx).trans (hAbv x hx))
      have hWFr : ∀ x, ¬ (inSpanNat (mBase + (i + 1) * 16) (16 * (m' :: tl).length) x ∨
          inSpanNat (iBase + (i + 1) * 56) (56 * (m' :: tl).length) x) → t.mem x = t2.mem x :=
        fun x hx => hFrTail x (fun h1 => hx (Or.inl h1)) (fun h2 => hx (Or.inr h2))
      have hDisj : ∀ x, inSpanNat (mBase + i * 16) 16 x ∨ inSpanNat (iBase + i * 56) 56 x →
          ¬ (inSpanNat (mBase + (i + 1) * 16) (16 * (m' :: tl).length) x ∨
            inSpanNat (iBase + (i + 1) * 56) (56 * (m' :: tl).length) x) := fun x hx hw => by
        unfold inSpanNat at hx hw
        omega
      simp only [hnNext, ↓reduceIte]
      rw [bind_okV hcAll.2.1]
      refine ⟨t, hTail, hMem12.trans hMemTail,
        MetasReady.append_slices (es1 := [(cur, 0, 0)]) (es2 := trailEntries (m' :: tl))
          (hMr2.preserve hWFr fun x hx => hDisj x (.inl hx))
          ((ptr_stride_step (b := mBase) (i := i) (d := 16) (by decide) (by omega) (by omega)).symm ▸ hMrTail)
          (by simp only [trailEntries, List.length_append, List.length_map, List.length_cons, List.length_nil] at *
              omega),
        InfosReady.append_slices (vs1 := [cur]) (vs2 := m' :: tl)
          (hIr2.preserve hWFr fun x hx => hDisj x (.inr hx))
          ((ptr_stride_step (b := iBase) (i := i) (d := 56) (by decide) (by omega) (by omega)).symm ▸ hIrTail)
          (by simp only [List.length_append, List.length_cons, List.length_nil] at *
              omega),
        fun x hx1 hx2 => ?_⟩
      unfold inSpanNat at hx1 hx2
      exact (hWFr x (by unfold inSpanNat
                        omega)).trans
        (hFrame2 x (by unfold inSpanNat
                       omega) (by unfold inSpanNat
                                  omega))
theorem buf1208_nat {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf) :
    buf.toNat + 1208 = s.stackSp.toNat := by
  have h1 := bg.bNat
  have h2 := bg.room.1
  change buf.toNat = s.stackSp.toNat - (1208 : UInt64).toNat at h1
  have : (1208 : UInt64).toNat = 1208 := rfl
  omega
theorem buf1208_off {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (k : UInt64) (hk : k.toNat ≤ 1208) : (buf + k).toNat = buf.toNat + k.toNat := by
  exact bg.off_toNat hk
theorem vtEntriesTrail_len (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) :
    (vtEntriesTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts).length = 7 + mkts.length := by
  simp [vtEntriesTrail, vtEntries, trailEntries]
  omega
theorem vtViewsTrail_len (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) :
    (vtViewsTrail dex vaultPfl pda tokAcc mint dexVault tokProg mkts).length = 7 + mkts.length := by
  simp [vtViewsTrail]
  omega
theorem vt_fits_trail {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (dex vaultPfl pda tokAcc mint dexVault tokProg : AccountView)
    (mkts : List AccountView) (hlen : mkts.length ≤ 8) :
    (vtLayoutTrail buf dex vaultPfl pda tokAcc mint dexVault tokProg mkts).Fits buf s.stackSp := by
  have bn := buf1208_nat bg
  have hi := bg.room.2
  have m40 : (buf + 40).toNat = buf.toNat + 40 := buf1208_off bg 40 (by decide)
  have m280 : (buf + 280).toNat = buf.toNat + 280 := buf1208_off bg 280 (by decide)
  have eL1 := vtEntriesTrail_len dex vaultPfl pda tokAcc mint dexVault tokProg mkts
  have eL2 := vtViewsTrail_len dex vaultPfl pda tokAcc mint dexVault tokProg mkts
  refine ⟨⟨Nat.le_refl _, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hi, Or.inl ?_, Or.inl ?_, Or.inl ?_, ?_, ?_⟩
  all_goals simp only [vtLayoutTrail, eL1, eL2, m40, m280]
  all_goals omega
end Percolator.Verify.AbstractVaultWithdrawFull
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultWithdrawFull."
