import Percolator.Verify.AbstractCoreCpiPool
import Percolator.Verify.AbstractCoreCpiCollateralCtx

/-! Compiled Core `handleWithdrawCollateral` existence and its `Core.dispatch` routing. -/

namespace Percolator.Verify.AbstractCoreCpiDischarge

open LeanSVM
open LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.TxForward
open Percolator.Core
open Percolator.Verify.AbstractInsWithdrawExists

/-- Exact-payment postcondition of `run` over the ambient `s amount pfl dex vaultPda destTok`. -/
local macro "paidPost(" run:term ")" : term => do
  let post ← `(∃ s', $run s = .ok () s' ∧
      s'.readU64 (AccountView.dataPtr pfl + PflOff.capital) =
        s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) =
        s.readU64 (AccountView.dataPtr dex + DexOff.totalCapital) - amount ∧
      s'.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) =
        s.readU64 (AccountView.dataPtr dex + DexOff.vaultBalance) - amount ∧
      splBalance s' vaultPda = splBalance s vaultPda - amount ∧
      splBalance s' destTok = splBalance s destTok + amount ∧
      MemStackOr s s' (fun x => inSpan (AccountView.dataPtr pfl + PflOff.capital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.totalCapital) 8 x ∨
        inSpan (AccountView.dataPtr dex + DexOff.vaultBalance) 8 x ∨
        transferBalanceWrites vaultPda destTok x) ∧
      (s.cpiBaselineMem.isSome = true → s'.cpiBaselineMem = some s'.mem))
  return ⟨post.raw.rewriteBottomUp fun t => if t.isIdent then Lean.mkIdent t.getId.eraseMacroScopes else t⟩

section
variable {s : SvmState} {input : Ptr}
  {n : UInt64} {acc0 dex pfl owner destTok mint vaultPda tokProg : AccountView}
  {trailStart trailCnt : UInt64} {ix : LeanSVM.ByteSlice} {progId : Ptr} {amount : UInt64}
  (hParseIx : Input.parseIxOnly input s = .ok (n, acc0, ix, progId) s)
  (hOp : s.readU8 ix.ptr = IxOp.withdrawCollateral)
  (h : CoreCollateralHyps s input dex pfl owner destTok mint vaultPda tokProg trailStart trailCnt ix progId amount)
  (hLoop : ∀ (t : SvmState), MemStackOr s t (fun _ => False) → t.slot = s.slot →
    t.stackSp = s.stackSp - 80 →
    t.readU64 (t.stackSp + 0) = progId →
    t.readU64 (t.stackSp + 8) = 0 → t.readU64 (t.stackSp + 16) = 0 →
    t.readU64 (t.stackSp + 24) = (if trailCnt > 0 then trailStart else 0) →
    t.readU64 (t.stackSp + 32) = trailCnt →
    ∃ t', Core.Kernels.checkAllLegsFreshLoop (AccountView.dataPtr pfl) t.stackSp s.slot 0 true t = .ok () t' ∧
      MemStackOr t t' (fun _ => False) ∧ t'.cpiHandler = t.cpiHandler ∧
      t'.txDataAllocated = t.txDataAllocated ∧ t'.callerProgramId = t.callerProgramId ∧
      t'.callerSlotPrivileges = t.callerSlotPrivileges ∧ t'.cpiBaselineMem = t.cpiBaselineMem ∧
      t'.cpiBaselineSlots = t.cpiBaselineSlots ∧ t'.linkedCalleeProgs = t.linkedCalleeProgs ∧
      StackRoom t' 449)
  (hFlat : ∀ j : UInt64, j.toNat < 8 →
    s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.active) = 0 ∨
    s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + LegOff.side) = SIDE_FLAT)
include h

include hLoop in
/-- General solvent-portfolio existence & exact payment for compiled `Core.VaultOps.handleWithdrawCollateral`. -/
theorem core_handleWithdrawCollateral_exists :
    paidPost(VaultOps.handleWithdrawCollateral input) := by
  obtain ⟨hS1, hS2⟩ := h.room
  obtain ⟨sClk, hClkOk, hClkSp, hClkCfg, hClkSlot, hClkFr⟩ := core_getClockSlot_ok s (by uomega) hS2 h.align
  have hClkN : sClk.stackSp.toNat = s.stackSp.toNat - 40 := hClkSp ▸ u64_sub_toNat_noWrap (b := 40) (by uomega)
  obtain ⟨sF, hFRun, hFSp, hFCfg, hFSlot, hFFr, hF0, hF8, hF16, hF24, hF32⟩ :=
    core_freshCtx_ok sClk progId trailStart trailCnt (by uomega) (by uomega)
  have hFrF : MemStackOr s sF (fun _ => False) := (hClkFr.trans hFFr).weaken fun _ h => h.elim id id
  obtain ⟨sL, hLRun, hLFr, hLCpi, hLAl, hLCid, hLPriv, hLBase, hLSlots, hLLinked, hLRoom⟩ :=
    hLoop sF hFrF (hFSlot.trans hClkSlot) (by grind) hF0 hF8 hF16 hF24 hF32
  have hFrL : MemStackOr s sL (fun _ => False) := (hFrF.trans hLFr).weaken fun _ h => h.elim id id
  obtain ⟨hPS1, hPS2⟩ := h.pflSpan
  have := dataPtr_toNat_of_lt (a := pfl) (by uomega)
  have hPDataMem : inAccMem (AccountView.dataPtr pfl) 976 := ⟨by uomega, by uomega⟩
  have hRdL : ∀ {off : UInt64}, off.toNat + 8 ≤ 976 →
      sL.readU64 (AccountView.dataPtr pfl + off) = s.readU64 (AccountView.dataPtr pfl + off) := fun hFit =>
    readU64_outside_writes hFrL (inAccMem_sub hPDataMem hFit) fun _ _ h => h
  let remFree := s.readU64 (AccountView.dataPtr pfl + PflOff.capital) - amount
  have hRemNat : remFree.toNat = (s.readU64 (AccountView.dataPtr pfl + PflOff.capital)).toNat - amount.toNat :=
    u64_sub_toNat_noWrap h.capGe
  have hFrS1 : MemStackOr s (sL.writeU64 (AccountView.dataPtr pfl + PflOff.capital) remFree) (inSpan _ 8) :=
    (hFrL.trans (memStackOr_writeU64 _ (Nat.le_of_lt (inAccMem_sub hPDataMem (by decide)).2))).weaken
      fun _ hx => hx.elim False.elim id
  obtain ⟨s', hTail, hCap', hTot', hVBal', hSpV, hSpD, hFr, hBs⟩ :=
    core_dex_spl_tail h.spl h.pflSpan (by uomega) (by decide) (by decide)
      (spansDisjoint_symm h.disjDP) h.disjPV h.disjPM h.disjPD h.disjPT hFrS1
      ((hClkCfg.trans hFCfg).trans ⟨hLCpi, hLAl, hLCid, hLPriv, hLBase, hLSlots, hLLinked⟩)
      h.baseOk h.totCapGe h.vBalGe hLRoom
  refine ⟨s', ?_, hCap'.trans (SvmState.readU64_writeU64_same sL (AccountView.dataPtr pfl + PflOff.capital) remFree),
    hTot', hVBal', hSpV, hSpD, hFr, hBs⟩
  unfold VaultOps.handleWithdrawCollateral
  refine bind_step h.parse ?_
  dsimp only
  refine bind_step (guard (decide_eq_true h.ixLen))
    (bind_step ((requireSigner_ok_iff ..).mpr ⟨h.ownerSig, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.dexWr, rfl⟩)
    (bind_step ((requireWritable_ok_iff ..).mpr ⟨h.pflWr, rfl⟩)
    (bind_step (core_checkOwnedMagic_ok h.dexOwn h.dexLen h.dexMagic)
    (bind_step (core_checkOwnedMagic_ok h.pflOwn h.pflLen h.pflMagic)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.pflDex, rfl⟩)
    (bind_step ((requireKeyEq_ok_iff ..).mpr ⟨h.pflOwner, rfl⟩)
    (bind_step (core_checkDexVaultAndMint_ok h.tokND h.mintND h.vaultND h.tokId h.dexMint h.dexVault
      (h.spl.mintOwn.trans h.tokId.symm) (h.spl.vaultOwn.trans h.tokId.symm))
    (bind_step ((requireKeyNe_ok_iff ..).mpr ⟨h.destNeVault, rfl⟩)
    (bind_step ((loadU64_ok_iff ..).mpr ⟨h.amtLoad.symm, rfl⟩) ?_))))))))))
  have hNoOv : remFree.toNat + (s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm)).toNat < 2 ^ 64 :=
    hRemNat.symm ▸ h.noOvTot
  have hImB : remFree + s.readU64 (AccountView.dataPtr pfl + PflOff.totalLockedMm) ≥
      s.readU64 (AccountView.dataPtr pfl + PflOff.totalIm) :=
    UInt64.le_iff_toNat_le.mpr (by simpa only [u64_add_toNat_noWrap hNoOv, hRemNat] using h.imOk)
  exact bind_step (guard (decide_eq_true h.amtPos)) (bind_step hClkOk (hFRun _ _ _
    (bind_step (hFSp ▸ hLRun)
    (bind_step ((loadU64_ok_iff ..).mpr ⟨(hRdL (by decide)).symm, rfl⟩)
    (bind_step (fwd_checkedSub64 _ amount PErr.insufficientFunds sL h.capGe).run
    (bind_step ((loadU64_ok_iff ..).mpr ⟨(hRdL (by decide)).symm, rfl⟩)
    (bind_step (fwd_checkedAdd64 remFree _ sL hNoOv).run
    (bind_step ((loadU64_ok_iff ..).mpr ⟨(hRdL (by decide)).symm, rfl⟩)
    (bind_step (guard (decide_eq_true hImB))
    (bind_step ((storeU64_ok_iff _ _ _ () _ _).mpr rfl) hTail))))))))))

include hFlat in
/-- Flat-portfolio specialization of `core_handleWithdrawCollateral_exists` (no `hLoop` assumption). -/
theorem core_handleWithdrawCollateral_flat_exists :
    paidPost(VaultOps.handleWithdrawCollateral input) := by
  refine core_handleWithdrawCollateral_exists h fun t hFr _ hSp _ _ _ _ _ => ?_
  obtain ⟨hP1, hP2⟩ := h.pflSpan
  have := dataPtr_toNat_of_lt (a := pfl) (by uomega)
  obtain ⟨hS1, hS2⟩ := h.room
  have : t.stackSp.toNat = s.stackSp.toNat - 80 := hSp ▸ u64_sub_toNat_noWrap (b := 80) (by uomega)
  refine ⟨t, flatFreshLoop_ok (by uomega) (fun j hj => ?_) 8 0 rfl, MemStackOr.refl t _,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨by uomega, by uomega⟩⟩
  have hLeg : (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j).toNat =
      (AccountView.dataPtr pfl).toNat + 144 + j.toNat * 104 := by
    change (AccountView.dataPtr pfl + 144 + j * 104).toNat = _
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    uomega
  have hUn : ∀ (off : UInt64), off.toNat ≤ 1 →
      t.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + off) =
        s.mem (Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j + off) := fun off _ => by
    have := u64_add_toNat_noWrap (a := Core.Kernels.legPtrAt (AccountView.dataPtr pfl) j) (b := off) (by uomega)
    exact hFr _ (not_or.mpr ⟨by uomega, False.elim⟩)
  exact (hFlat j hj).imp (hUn LegOff.active (by decide)).trans (hUn LegOff.side (by decide)).trans

include hParseIx hOp hFlat in
/-- Compiled `Core.dispatch` existence & exact payment for Op 7 (`WithdrawCollateral`, flat portfolio). -/
theorem core_dispatch_withdrawCollateral_flat :
    paidPost(Core.dispatch input) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawCollateral]
  exact core_handleWithdrawCollateral_flat_exists h hFlat

include hParseIx hOp hLoop in
/-- Compiled `Core.dispatch` existence & exact payment for Op 7 (`WithdrawCollateral`, general solvent portfolio). -/
theorem core_dispatch_withdrawCollateral :
    paidPost(Core.dispatch input) := by
  rw [TypedChainComposition.dispatch_eq_route hParseIx (ixLen_ge1_of_ge9 h.ixLen), hOp, route_withdrawCollateral]
  exact core_handleWithdrawCollateral_exists h hLoop

end

end Percolator.Verify.AbstractCoreCpiDischarge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractCoreCpiDischarge."
