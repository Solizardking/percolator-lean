import Percolator.Verify.AbstractVaultLpTakeoverLiqVm
import LeanSVM.Verify.Hygiene

/-!
Unpack/guard slot extraction and `tokKey` frame helpers for compiled `Core.dispatch` Op 12
(`handleLiquidate`) (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultLpTakeoverLiqStep

open LeanSVM LeanSVM.Verify
open Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.AbstractKernelInvPfl
open Percolator.Verify.AbstractLiqMode1Base
open Percolator.Verify.AbstractAuthenticCorePoolFrame
open Percolator.Verify.AbstractVaultLpTakeoverLiqAux

theorem parseIxOnly_valid {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) :
    Input.parseIxOnly ACC_MEM_LO cs = .ok (UInt64.ofNat specs.length, accPtr ACC_MEM_LO specs 0,
      ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩, afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) cs :=
  hv.parseIxOnly_valid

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
      .ok (accPtr ACC_MEM_LO specs (k + 1)) cs :=
  hv.nextCursor_at hk

theorem nonDup_of_require {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hNd : requireNonDup (accPtr ACC_MEM_LO specs k) PErr.aliasedAccounts cs = .ok () cs) :
    (specs[k]'hk).isDup = false := by
  unfold requireNonDup AccountView.requireNonDup at hNd
  svm_symexec hNd
  exact nonDup_of_marker_on_validInput hv hk hreq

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
  unfold LiquidateBaseAccs.unpack unpack7 at hUnpack
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, hP, hRet⟩ := (bind_ok_iff ..).mp hUnpack
  cases hRet
  obtain ⟨_, hLen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, h0, h1, h2, h3, h4, h5, h6⟩ :=
    hv.parseStrict7_ok hP
  refine ⟨hLen, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun ⟨v, hv7⟩ => ?_⟩
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
    omega
  all_goals assumption

theorem checkDMP_slots {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) (hLen : 7 ≤ specs.length)
    (hNd : ∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false) {pid : Ptr}
    (hDMP : checkDMP (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 1)
      (accPtr ACC_MEM_LO specs 2) pid cs = .ok () cs) :
    (specs[0]'(by omega)).dataLen = Dex.size ∧
    (specs[1]'(by omega)).dataLen = Market.size ∧
    (specs[2]'(by omega)).dataLen = PflOff.size := by
  unfold checkDMP AbstractTradeWire1.DMPChecks at hDMP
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
  have h6b := nonDup_slot_bounds hv (k := 6) (by omega) (hNd 6)
  dsimp only at h6b
  have hK6 := keyPtr_toNat_of_lt (a := accPtr ACC_MEM_LO specs 6) (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  refine readU64_eq_of_memEqRange (by omega) fun y hy => hMem y fun h => h.elim (fun hLo => by
    unfold inSpan at hy
    omega) (fun hFoot => ?_)
  have h0 : (0 : UInt64).toNat = 0 := rfl
  have hOut {j : Nat} (hj : j < specs.length) (hNdJ : (specs[j]'hj).isDup = false) {sz : UInt64}
      (hSz : sz.toNat ≤ (specs[j]'hj).dataLen.toNat) :
      ¬ inSpan (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) sz y :=
    u64_add_0 (AccountView.dataPtr (accPtr ACC_MEM_LO specs j)) ▸
      head_not_in_data hv hj (k := 6) (by omega) hNdJ (off := 0) (sz := sz) (by omega) (by
        unfold inSpan at hy
        omega)
  rcases hFoot with hD | hM | hP
  · exact hOut (by omega) (hNd 0) hSz0 (inFieldSpans_inSpan pfV.vd (by decide) hD)
  · exact hOut (by omega) (hNd 1) hSz1 (inFieldSpans_inSpan pfV.vm (by decide) hM)
  · exact hOut (by omega) (hNd 2) hSz2 hP

#print axioms dispatch_liquidate_op
#print axioms unpack_liq_slots
#print axioms tokKey_eq_of_pflFoot

end Percolator.Verify.AbstractVaultLpTakeoverLiqStep

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLpTakeoverLiqStep."
