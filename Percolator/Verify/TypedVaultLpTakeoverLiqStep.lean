import Percolator.Verify.TypedVaultLpTakeoverLiqVm
import LeanSVM.Verify.Hygiene

/-!
Unpack/guard slot extraction and `tokKey` frame helpers for compiled `Core.dispatch` Op 12
(`handleLiquidate`) (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverLiqStep

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedVaultLpTakeoverLiqAux Percolator.Verify.TypedVaultLpTakeoverLiqVm

theorem parseIxOnly_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) :
    Input.parseIxOnly ACC_MEM_LO cs = .ok (UInt64.ofNat specs.length, accPtr ACC_MEM_LO specs 0,
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩, afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs := by
  unfold Input.parseIxOnly Input.numAccounts rawLoadU64
  dsimp only [Bind.bind, SolanaM.bind, Pure.pure, SolanaM.pure]
  have hSk := hv.skipAccounts_valid 0 (Nat.zero_le _)
  have hO0 : accOffsetNat specs 0 = 0 := by
    cases specs with
    | nil => rfl
    | cons _ _ => rfl
  have hP0 : accPtr ACC_MEM_LO specs 0 = Input.firstAccount ACC_MEM_LO := by
    simp [accPtr, hO0, Input.firstAccount]
  rw [Nat.sub_zero, hP0] at hSk
  rw [hv.numAccsEq, hSk]
  dsimp only
  rw [hv.ixLenEq, hP0]

theorem dispatch_liquidate_op {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10)
    (hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.liquidate)
    (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    handleLiquidate ACC_MEM_LO cs = .ok () cs' := by
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases (parseIxOnly_valid hv).symm.trans hparse
  simp only [u64_add_0] at hRun
  have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 12 := hIx0
  rw [hEq] at hRun
  simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
    IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance,
    IxOp.withdrawInsurance, IxOp.refreshLeg, IxOp.trade, IxOp.liquidate] using hRun

theorem nextCursor_valid_slot {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length) :
    AccountView.nextCursor (accPtr ACC_MEM_LO specs k) cs =
      .ok (accPtr ACC_MEM_LO specs (k + 1)) cs := by
  have hSl := hv.slotsValid k hk
  have hPk := hv.accPtr_toNat (Nat.le_of_lt hk)
  have hP1 := hv.accPtr_toNat hk
  have hNoW := hv.noWrap
  have hTot := accOffsetNat_add_stride_le_total hk
  have hStep : accOffsetNat specs (k + 1) = accOffsetNat specs k + (specs[k]'hk).stride.toNat := by
    clear hSl hPk hP1 hNoW hTot hv
    induction specs generalizing k with
    | nil => cases hk
    | cons _ rest ih =>
      cases k with
      | zero =>
        cases rest with
        | nil => simp [accOffsetNat]
        | cons _ _ => simp [accOffsetNat]
      | succ k' =>
        simp only [accOffsetNat, List.getElem_cons_succ]
        rw [ih (Nat.lt_of_succ_lt_succ hk)]
        omega
  refine (nextCursor_ok_iff _ _ _ _).mpr ⟨rfl, ?_⟩
  cases hD : (specs[k]'hk).isDup with
  | true =>
    simp only [ValidAccSlot, hD, ↓reduceIte] at hSl
    have hNe : (cs.readU8 (accPtr ACC_MEM_LO specs k) == ABI.nonDupMarker) = false := by
      rw [hSl.1]
      exact beq_false_of_ne hSl.2
    simp only [hNe, Bool.false_eq_true, ↓reduceIte]
    apply UInt64.toNat_inj.mp
    have hStr : (specs[k]'hk).stride = 8 := by simp [SerializedAccSpec.stride, hD]
    have h8 : (8 : UInt64).toNat = 8 := rfl
    rw [u64_add_toNat_noWrap (by rw [hStr] at hTot
                                 omega), hPk, hP1, hStep, hStr]
    omega
  | false =>
    simp only [ValidAccSlot, hD, Bool.false_eq_true, ↓reduceIte] at hSl
    simp only [hSl.1, beq_self_eq_true, ↓reduceIte, hSl.2.2.2.2.2.2.2.1]
    apply UInt64.toNat_inj.mp
    have hStr : (specs[k]'hk).stride =
        ((specs[k]'hk).dataLen + ABI.accStrideRoundAdd) &&& ABI.align8Mask := by
      simp [SerializedAccSpec.stride, hD]
    rw [← hStr, u64_add_toNat_noWrap (by omega), hPk, hP1, hStep]
    omega

theorem nonDup_of_require {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hNd : requireNonDup (accPtr ACC_MEM_LO specs k) PErr.aliasedAccounts cs = .ok () cs) :
    (specs[k]'hk).isDup = false := by
  have hSl := hv.slotsValid k hk
  cases hD : (specs[k]'hk).isDup with
  | false => rfl
  | true =>
    simp only [ValidAccSlot, hD, ↓reduceIte] at hSl
    unfold requireNonDup AccountView.requireNonDup at hNd
    svm_symexec hNd
    exact absurd (hSl.1.symm.trans hreq) hSl.2

theorem dataLen_of_checkOwnedMagic {cs : SvmState} {specs : List SerializedAccSpec}
    {ixLen sz : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen)
    {k : Nat} (hk : k < specs.length) (hNd : (specs[k]'hk).isDup = false) {pid : Ptr}
    {magic : UInt32} {err : UInt64}
    (hChk : checkOwnedMagic (accPtr ACC_MEM_LO specs k) pid sz magic err cs = .ok () cs) :
    (specs[k]'hk).dataLen = sz := by
  have hSl := hv.slotsValid k hk
  simp only [ValidAccSlot, hNd, Bool.false_eq_true, ↓reduceIte] at hSl
  have hDl := (PeelFrameAuto.bind_checkOwnedMagic_ok (f := fun _ => pure ())
    ((bind_ok_iff _ _ () cs cs).mpr ⟨(), cs, hChk, rfl⟩)).1.2.1
  exact hSl.2.2.2.2.2.2.2.1.symm.trans hDl

theorem unpack_liq_slots {cs : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10)
    {dex mkt victim liqTok mint vault tokProg : AccountView} {slice : LeanSVM.ByteSlice} {pid : Ptr}
    (hUnpack : LiquidateBaseAccs.unpack ACC_MEM_LO cs =
      .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) cs) :
    ∃ hLen : 7 ≤ specs.length,
      dex = accPtr ACC_MEM_LO specs 0 ∧ mkt = accPtr ACC_MEM_LO specs 1 ∧
      victim = accPtr ACC_MEM_LO specs 2 ∧ liqTok = accPtr ACC_MEM_LO specs 3 ∧
      mint = accPtr ACC_MEM_LO specs 4 ∧ vault = accPtr ACC_MEM_LO specs 5 ∧
      tokProg = accPtr ACC_MEM_LO specs 6 ∧
      slice = ⟨afterAccsPtr ACC_MEM_LO specs + 8, 10⟩ ∧
      (∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false) := by
  unfold LiquidateBaseAccs.unpack unpack7 Input.parseStrict7 Input.parse7 at hUnpack
  svm_symexec hUnpack
  rw [hv.numAccsEq] at hreq hskipAccounts
  have hLen7 : 7 ≤ specs.length := by
    have h7 := UInt64.le_iff_toNat_le.mp hreq
    rw [UInt64.toNat_ofNat_of_lt' hv.lenLt64] at h7
    exact h7
  have hO0 : accOffsetNat specs 0 = 0 := by
    cases specs with
    | nil => rfl
    | cons _ _ => rfl
  have hA0 : Input.firstAccount ACC_MEM_LO = accPtr ACC_MEM_LO specs 0 := by
    simp [accPtr, hO0, Input.firstAccount]
  rw [hA0] at hcursor hrequireNonDup hret
  cases (nextCursor_valid_slot hv (k := 0) (by omega)).symm.trans hcursor
  cases (nextCursor_valid_slot hv (k := 1) (by omega)).symm.trans hcursor_1
  cases (nextCursor_valid_slot hv (k := 2) (by omega)).symm.trans hcursor_2
  cases (nextCursor_valid_slot hv (k := 3) (by omega)).symm.trans hcursor_3
  cases (nextCursor_valid_slot hv (k := 4) (by omega)).symm.trans hcursor_4
  cases (nextCursor_valid_slot hv (k := 5) (by omega)).symm.trans hcursor_5
  cases (nextCursor_valid_slot hv (k := 6) (by omega)).symm.trans hcursor_6
  have hSk := hv.skipAccounts_valid 7 hLen7
  have h7Le : (7 : UInt64).toNat ≤ (UInt64.ofNat specs.length).toNat := by
    rw [UInt64.toNat_ofNat_of_lt' hv.lenLt64]
    exact hLen7
  have hSub7 : UInt64.ofNat specs.length - 7 = UInt64.ofNat (specs.length - 7) := by
    apply UInt64.toNat_inj.mp
    have hLt := hv.lenLt64
    rw [u64_sub_toNat h7Le, UInt64.toNat_ofNat_of_lt' hLt,
      UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) hLt)]
    rfl
  rw [hSub7] at hskipAccounts
  cases hSk.symm.trans hskipAccounts
  rw [hv.ixLenEq] at hret
  cases hret
  have hNd : ∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false := fun ⟨v, hv7⟩ => by
    match v with
    | 0 => exact nonDup_of_require hv (k := 0) (by omega) hrequireNonDup
    | 1 => exact nonDup_of_require hv (k := 1) (by omega) hrequireNonDup_1
    | 2 => exact nonDup_of_require hv (k := 2) (by omega) hrequireNonDup_2
    | 3 => exact nonDup_of_require hv (k := 3) (by omega) hrequireNonDup_3
    | 4 => exact nonDup_of_require hv (k := 4) (by omega) hrequireNonDup_4
    | 5 => exact nonDup_of_require hv (k := 5) (by omega) hrequireNonDup_5
    | 6 => exact nonDup_of_require hv (k := 6) (by omega) hrequireNonDup_6
  exact ⟨hLen7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd⟩

theorem checkDMP_slots {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false) {pid : Ptr}
    (hDMP : checkDMP (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 1)
      (accPtr ACC_MEM_LO specs 2) pid cs = .ok () cs) :
    (specs[0]'(by omega)).dataLen = Dex.size ∧
    (specs[1]'(by omega)).dataLen = Market.size ∧
    (specs[2]'(by omega)).dataLen = PflOff.size := by
  unfold checkDMP TypedTradeWire1.DMPChecks at hDMP
  obtain ⟨_, hDMP⟩ := bind_pureM_unit_ok SvmPeel.PureOp.pureM hDMP
  obtain ⟨_, hDMP⟩ := bind_pureM_unit_ok SvmPeel.PureOp.pureM hDMP
  obtain ⟨_, hDMP⟩ := bind_pureM_unit_ok SvmPeel.PureOp.pureM hDMP
  obtain ⟨hM0, hDMP⟩ := bind_pureM_unit_ok SvmPeel.PureOp.pureM hDMP
  obtain ⟨hM1, hM2⟩ := bind_pureM_unit_ok SvmPeel.PureOp.pureM hDMP
  exact ⟨dataLen_of_checkOwnedMagic hv (by omega) (hNd ⟨0, by decide⟩) hM0,
    dataLen_of_checkOwnedMagic hv (by omega) (hNd ⟨1, by decide⟩) hM1,
    dataLen_of_checkOwnedMagic hv (by omega) (hNd ⟨2, by decide⟩) hM2⟩

theorem checkVM_tokKey_ne_zero {cs : SvmState} {specs : List SerializedAccSpec}
    (hVM : checkDexVaultAndMint (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 5)
      (accPtr ACC_MEM_LO specs 6) cs = .ok () cs) :
    cs.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) ≠ 0 := by
  unfold checkDexVaultAndMint checkTokenProg Token2022.checkTokenOr2022ProgWithErr
    Token2022.keyIsSplToken Token2022.keyIsToken2022 at hVM
  svm_symexec hVM
  rcases hreq with h1 | h2
  · rw [u64_add_0] at h1
    rw [h1.1.1.1]
    decide
  · rw [u64_add_0] at h2
    rw [h2.1.1.1]
    decide

theorem tokKey_eq_of_pflFoot {cs s1 s2 : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false)
    (hSz0 : Dex.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : Market.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    (hSz2 : PflOff.size.toNat ≤ (specs[2]'(by omega)).dataLen.toNat)
    (pfV : PFrame (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)))
    (hMem : MemStackOr s1 s2 (PflFoot (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)))) :
    s2.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) =
      s1.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) := by
  have h6b := nonDup_slot_bounds hv (k := 6) (by omega) (hNd ⟨6, by decide⟩)
  dsimp only at h6b
  have h8k : ABI.accKeyOffset.toNat = 8 := rfl
  have hK6 : (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)).toNat =
      (accPtr ACC_MEM_LO specs 6).toNat + 8 := by
    rw [AccountView.keyPtr, u64_add_toNat_noWrap (by omega), h8k]
  refine readU64_eq_of_memEqRange (by omega) fun y hy => hMem y fun h => h.elim (fun hLo => by
    unfold inSpan at hy
    omega) (fun hFoot => ?_)
  have hIn6 : (accPtr ACC_MEM_LO specs 6).toNat + 8 ≤ y.toNat ∧
      y.toNat < (accPtr ACC_MEM_LO specs 6).toNat + 16 := by
    unfold inSpan at hy
    rw [hK6] at hy
    change _ ≤ _ ∧ _ < _ + (8 : Nat) at hy
    omega
  have hNotD (j : Nat) (hj : j < specs.length) (hNdJ : (specs[j]'hj).isDup = false)
      (hNe : j ≠ 6) {sz : UInt64} (hSz : sz.toNat ≤ (specs[j]'hj).dataLen.toNat) :
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) sz y := by
    have hbJ := nonDup_slot_bounds hv hj hNdJ
    dsimp only at hbJ
    rw [hbJ.2.2.1] at hbJ
    have h88 : ABI.accDataOffset.toNat = 88 := rfl
    have hDJ : (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)).toNat =
        (accPtr ACC_MEM_LO specs j).toNat + 88 := by
      rw [AccountView.dataPtr, u64_add_toNat_noWrap (by omega), h88]
    intro hIn
    unfold inSpan at hIn
    rw [hDJ] at hIn
    rcases slot_disj_other hv hj (by omega : 6 < specs.length) hNe with h1 | h2
    · omega
    · omega
  rcases hFoot with hD | hM | hP
  · exact hNotD 0 (by omega) (hNd ⟨0, by decide⟩) (by decide) hSz0
      (inFieldSpans_inSpan pfV.vd (by decide) hD)
  · exact hNotD 1 (by omega) (hNd ⟨1, by decide⟩) (by decide) hSz1
      (inFieldSpans_inSpan pfV.vm (by decide) hM)
  · exact hNotD 2 (by omega) (hNd ⟨2, by decide⟩) (by decide) hSz2 hP

#print axioms dispatch_liquidate_op
#print axioms unpack_liq_slots
#print axioms tokKey_eq_of_pflFoot

end Percolator.Verify.TypedVaultLpTakeoverLiqStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverLiqStep."
