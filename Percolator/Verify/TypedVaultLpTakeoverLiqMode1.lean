import Percolator.Verify.TypedVaultLpTakeoverLiqStep
import Percolator.Verify.TypedVaultLpTakeoverLiqMode0
import LeanSVM.Verify.Hygiene

/-!
End-to-end VM header-preservation (`+0`, `+40..+72` owner, `+80..+88` dataLen on every non-dup
slot) for compiled `Core.dispatch` Op 12 (`handleLiquidate`, `mode = 1`) on any
`ValidSerializedInput cs ACC_MEM_LO specs 10` state with `cs.stackSp = STACK_MEM_HI` and
`cs.cpiHandler = defaultCpiHandler` (Issue #150, Astra 6.3 P1 #2).
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedVaultLpTakeoverLiqMode1

open LeanSVM LeanSVM.Verify LeanSVM.Verify.MathSpecs LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.Core.Kernels Percolator.Core.Kernels.Specs
open Percolator.Core.TradeAndLiqOps
open Percolator.Verify.TypedChainComposition Percolator.Verify.TypedKernelInvPfl
open Percolator.Verify.TypedLiqPhases Percolator.Verify.TypedLiqMode1
open Percolator.Verify.TypedLiqMode1Exact Percolator.Verify.TypedLiqMode1Headline
open Percolator.Verify.TypedLiqPrefix Percolator.Verify.TypedLiqMode1Helpers2
open Percolator.Verify.TypedAuthenticCorePoolFrame Percolator.Verify.TypedAuthenticCorePoolHelpers
open Percolator.Verify.TypedVaultLpTakeoverLiqAux Percolator.Verify.TypedVaultLpTakeoverLiqVm
open Percolator.Verify.TypedVaultLpTakeoverLiqStep Percolator.Verify.TypedVaultLpTakeoverLiqMode0

private theorem st64_cpi {p o v : UInt64} {s t : SvmState} (h : storeU64 p o v s = .ok () t) :
    t.cpiHandler = s.cpiHandler := by
  cases h
  rfl

private theorem sub64_cpi {p o v e r : UInt64} {s t : SvmState} (h : subU64At p o v e s = .ok r t) :
    t.cpiHandler = s.cpiHandler := by
  unfold subU64At at h
  svm_symexec h
  subst_vars
  rfl

private theorem liqFeeBlock_hdrs {cs sFeeIn sFee : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10) (hLen : 7 ≤ specs.length)
    (hNd : ∀ j : Fin 7, (specs[j.val]'(by omega)).isDup = false)
    (hSz0 : Dex.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat)
    (hSz1 : Market.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat)
    (hSz2 : PflOff.size.toNat ≤ (specs[2]'(by omega)).dataLen.toNat)
    (pfV : PFrame (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)))
    {slotIdx freeCap legLock liqFee : UInt64} (hiV : slotIdx.toNat < 8)
    (hCpi : sFeeIn.cpiHandler = defaultCpiHandler)
    (hTok : sFeeIn.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) ≠ 0)
    (hSp : 1200 ≤ sFeeIn.stackSp.toNat ∧ sFeeIn.stackSp.toNat ≤ STACK_MEM_HI.toNat)
    (hRun : liqFeeBlock (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
      (legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdx)
      freeCap legLock liqFee (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 5)
      (accPtr ACC_MEM_LO specs 4) (accPtr ACC_MEM_LO specs 3)
      (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) sFeeIn = .ok () sFee) :
    (∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → sFee.mem x = sFeeIn.mem x) ∧
    StackRoom sFee 600 := by
  unfold liqFeeBlock at hRun
  by_cases hp : liqFee > 0
  · simp only [hp, ↓reduceIte] at hRun
    have hStep (u : SvmState)
        (hMem : MemStackOr sFeeIn u (PflFoot (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
          (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))))
        (hCpiU : u.cpiHandler = defaultCpiHandler) (hSpU : u.stackSp = sFeeIn.stackSp)
        {dec bump : UInt8}
        (hT : CPI.tokenTransferCheckedSigned (accPtr ACC_MEM_LO specs 6)
          (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 4)
          (accPtr ACC_MEM_LO specs 3) (accPtr ACC_MEM_LO specs 5)
          liqFee dec TAG_DEX_VAULT (AccountView.keyPtr (accPtr ACC_MEM_LO specs 0)) bump u =
            .ok () sFee) :
        (∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
          ∀ x : Ptr, hdrSpan specs k x → sFee.mem x = sFeeIn.mem x) ∧ StackRoom sFee 600 := by
      have hTokU : u.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) ≠ 0 := by
        rwa [tokKey_eq_of_pflFoot hv hLen hNd hSz0 hSz1 hSz2 pfV hMem]
      have hSpU' : 1200 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
        rw [hSpU]
        exact hSp
      obtain ⟨hTr, hSt⟩ := defaultCpi_transfer_preserves_hdrs hv hLen hNd hCpiU hTokU
        ⟨by omega, hSpU'.2⟩ hT
      exact ⟨fun k hk hNdK x hx => (hTr k hk hNdK x hx).trans (hMem x fun h => h.elim
        (fun hLo => by
          have := hdrSpan_ge_accLo hv hk hNdK hx
          have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
          omega)
        (hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk
          (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) (hNd ⟨2, by decide⟩) hNdK
          hSz0 hSz1 hSz2 pfV hx)), ⟨by have := hSt.1
                                       omega, by have := hSt.2
                                                 omega⟩⟩
    have f := pfV.leg hiV
    have c : Ctx sFeeIn sFeeIn (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
        (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))
        (legPtrAt (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2)) slotIdx) _ _ _ _ := Ctx.init
    have md : sFeeIn.cpiHandler = defaultCpiHandler ∧ sFeeIn.stackSp = sFeeIn.stackSp := ⟨hCpi, rfl⟩
    have h := hRun
    by_cases hf : (if liqFee < freeCap then liqFee else freeCap) > 0
    all_goals by_cases hl : liqFee - (if liqFee < freeCap then liqFee else freeCap) > 0
    all_goals simp only [hf, hl, ↓reduceIte] at h
    iterate 2
      setH PortfolioHeader.read_after_set_capital
      have md : _ ∧ _ := ⟨(st64_cpi hk).trans md.1, (storeU64_sp hk).trans md.2⟩
      rotate_left
    iterate 2
      setL Leg.read_after_set_lockedMm
      have md : _ ∧ _ := ⟨(st64_cpi hk).trans md.1, (storeU64_sp hk).trans md.2⟩
      sbH PortfolioHeader.read_after_sub_totalLockedMm
      have md : _ ∧ _ := ⟨(sub64_cpi hk).trans md.1, (subU64At_sp hk).trans md.2⟩
      rotate_left 2
    all_goals
      sbD Dex.read_after_sub_totalCapital
      have md : _ ∧ _ := ⟨(sub64_cpi hk).trans md.1, (subU64At_sp hk).trans md.2⟩
      sbD Dex.read_after_sub_vaultBalance
      have md : _ ∧ _ := ⟨(sub64_cpi hk).trans md.1, (subU64At_sp hk).trans md.2⟩
      getD Dex.get_decimals_ok_iff
      getD Dex.get_vaultBump_ok_iff
      exact hStep _ (MemStackOr.weaken (fun _ => wall_pflFoot pfV hiV) c.w) md.1 md.2 h
  · simp only [hp, ↓reduceIte] at hRun
    obtain ⟨_, rfl⟩ := (pure_ok_iff ..).mp hRun
    exact ⟨fun _ _ _ _ _ => rfl, ⟨by omega, hSp.2⟩⟩

private theorem settle_to_pflFoot {d m p : Ptr} (pfV : PFrame d m p) {slotIdx curSlot : UInt64}
    {isAdl : Bool} (hiV : slotIdx.toNat < 8) {sIn sSettle : SvmState} {sf : UInt64}
    (hRmIn : StackRoom sIn 56)
    (hSettleRun : settleAndRefreshLeg d m p slotIdx curSlot isAdl sIn = .ok sf sSettle) :
    MemStackOr sIn sSettle (PflFoot d m p) := by
  obtain ⟨hSF, hRW⟩ := TypedCommitAndSplBridge.settleAndRefreshLeg_hSF_hRW_discharge d m p slotIdx isAdl
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, ctxVSet, _⟩, _⟩ :=
    settleAndRefreshLeg_spec pfV hiV curSlot isAdl sIn sSettle sf rfl rfl rfl rfl hRmIn hSF hRW hSettleRun
  exact MemStackOr.weaken (fun _ => wall_pflFoot pfV hiV) ctxVSet.w

/-- Compiled `Core.dispatch` Op 12 (`handleLiquidate`, both `mode = 0` and `mode = 1`) under
`defaultCpiHandler` preserves every non-dup slot's dup marker, owner, and dataLen. -/
theorem core_liquidate_mode1_vm_headers {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 10)
    (hSp : cs.stackSp = STACK_MEM_HI)
    (hCpi : cs.cpiHandler = defaultCpiHandler)
    (hIx0 : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.liquidate)
    (hNd7 : ∀ h7 : 7 < specs.length, (specs[7]'h7).isDup = false)
    (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    ∀ k (hk : k < specs.length), (specs[k]'hk).isDup = false →
      ∀ x : Ptr, hdrSpan specs k x → cs'.mem x = cs.mem x := by
  have hLiq := dispatch_liquidate_op hv hIx0 hRun
  have hRm : StackRoom cs 2048 := by
    unfold StackRoom
    rw [hSp]
    decide
  have hPF : ∀ (dex mkt victim liqTok mint vault tokProg : AccountView)
      (slice : LeanSVM.ByteSlice) (pid : Ptr),
      LiquidateBaseAccs.unpack ACC_MEM_LO cs =
        .ok (dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid) cs →
      checkDMP dex mkt victim pid cs = .ok () cs →
      Market.require_dex (AccountView.dataPtr mkt) (AccountView.keyPtr dex) PErr.dexMismatch cs = .ok () cs →
      PortfolioHeader.require_dex (AccountView.dataPtr victim) (AccountView.keyPtr dex)
        PErr.dexMismatch cs = .ok () cs →
      PFrame (AccountView.dataPtr dex) (AccountView.dataPtr mkt) (AccountView.dataPtr victim) := by
    intro dex mkt victim liqTok mint vault tokProg slice pid hU hDMP _ _
    obtain ⟨hL7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd⟩ := unpack_liq_slots hv hU
    obtain ⟨s0, s1, s2⟩ := checkDMP_slots hv hL7 hNd hDMP
    exact pframe_of_slots hv (by omega) (by omega) (by omega)
      (hNd ⟨0, by decide⟩) (hNd ⟨1, by decide⟩) (hNd ⟨2, by decide⟩) (by decide) (by decide) (by decide)
      (Nat.le_of_eq (congrArg UInt64.toNat s0).symm) (Nat.le_of_eq (congrArg UInt64.toNat s1).symm)
      (Nat.le_of_eq (congrArg UInt64.toNat s2).symm)
  obtain ⟨dex, mkt, victim, liqTok, mint, vault, tokProg, slice, pid, mode, side, n, reqQty, rawB,
    slotIdx, curSlot, mid, sf, freshCtx, sIn, sSettle, sFresh,
    hU, hNum, hModeLd, _, hDMP, _, _, hVM, _, hiV, _, _, _, _, hInStk, _, _, _, _,
    hSettleRun, hFreshStk, hFreshStep, hMpqFresh, hPostFresh⟩ :=
    handleLiquidate_to_postFresh hRm hPF hLiq
  obtain ⟨hL7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hNd7Base⟩ := unpack_liq_slots hv hU
  obtain ⟨s0, s1, s2⟩ := checkDMP_slots hv hL7 hNd7Base hDMP
  have z0 : Dex.size.toNat ≤ (specs[0]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s0).symm
  have z1 : Market.size.toNat ≤ (specs[1]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s1).symm
  have z2 : PflOff.size.toNat ≤ (specs[2]'(by omega)).dataLen.toNat := Nat.le_of_eq (congrArg UInt64.toNat s2).symm
  have hTok0 := checkVM_tokKey_ne_zero hVM
  have n0 := hNd7Base ⟨0, by decide⟩
  have n1 := hNd7Base ⟨1, by decide⟩
  have n2 := hNd7Base ⟨2, by decide⟩
  have n6 := hNd7Base ⟨6, by decide⟩
  have pfV := pframe_of_slots hv (by omega) (by omega) (by omega) n0 n1 n2
    (by decide) (by decide) (by decide) z0 z1 z2
  have hRmIn : StackRoom sIn 56 := hInStk.2.room_after (hRm.mono (by omega))
  have hSettleFr := settle_to_pflFoot pfV hiV hRmIn hSettleRun
  have hRmFresh : StackRoom sFresh 64 := hFreshStep.room_after (hRm.mono (by omega))
  obtain ⟨liqFee, sFeeIn, sFee, hFeeStep, hMpqFeeIn, _, _, hFeeRun, hTailRun⟩ :=
    liqPostFresh_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hRmFresh hPostFresh
  have hPreToFeeIn : MemStackOr cs sFeeIn (PflFoot
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 0))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 1))
      (AccountView.dataPtr (accPtr ACC_MEM_LO specs 2))) :=
    (hInStk.1.weaken fun _ h => h.elim).trans_same
      (hSettleFr.trans_same
        ((hFreshStk.1.weaken fun _ h => h.elim).trans_same (hFeeStep.2.1.weaken fun _ h => h.elim)))
  have hHdrPre (k : Nat) (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false)
      (x : Ptr) (hx : hdrSpan specs k x) : sFeeIn.mem x = cs.mem x :=
    hPreToFeeIn x fun h => h.elim (fun hLo => by
      have := hdrSpan_ge_accLo hv hk hNdK hx
      have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
      omega)
      (hdrSpan_not_in_pflFoot hv (by omega) (by omega) (by omega) hk n0 n1 n2 hNdK z0 z1 z2 pfV hx)
  have hCpiFeeIn : sFeeIn.cpiHandler = defaultCpiHandler :=
    (hMpqFeeIn.1.trans hMpqFresh.1).trans hCpi
  have hSpFeeIn : 1200 ≤ sFeeIn.stackSp.toNat ∧ sFeeIn.stackSp.toNat ≤ STACK_MEM_HI.toNat := by
    obtain ⟨h1, h2⟩ := hFreshStep.trans hFeeStep.1
    rw [hSp] at h1 h2
    have : 2048 ≤ STACK_MEM_HI.toNat := by decide
    exact ⟨by omega, h2⟩
  have hTokFeeIn : sFeeIn.readU64 (AccountView.keyPtr (accPtr ACC_MEM_LO specs 6)) ≠ 0 := by
    rwa [tokKey_eq_of_pflFoot hv hL7 hNd7Base z0 z1 z2 pfV hPreToFeeIn]
  obtain ⟨hFeeHdr, hRmFee⟩ := liqFeeBlock_hdrs hv hL7 hNd7Base z0 z1 z2 pfV hiV hCpiFeeIn hTokFeeIn hSpFeeIn hFeeRun
  have hHdrFee (k : Nat) (hk : k < specs.length) (hNdK : (specs[k]'hk).isDup = false)
      (x : Ptr) (hx : hdrSpan specs k x) : sFee.mem x = cs.mem x :=
    (hFeeHdr k hk hNdK x hx).trans (hHdrPre k hk hNdK x hx)
  exact @liqTail_any_hdrs cs sFee cs' specs hv hL7 n0 n1 n2 n6 hNd7 s0 s1 s2 pfV
    pid n sf _ curSlot mid freshCtx slotIdx mode side hiV hNum hRmFee hHdrFee hTailRun

#print axioms core_liquidate_mode1_vm_headers

end Percolator.Verify.TypedVaultLpTakeoverLiqMode1

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpTakeoverLiqMode1."
