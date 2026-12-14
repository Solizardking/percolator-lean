import Percolator.Verify.TypedVaultOpenTrailGeneral
import Percolator.Verify.TypedVaultOpenDelayedWitness
import Percolator.Verify.TypedVaultLpFlatWdBridge
import LeanSVM.Verify.Hygiene
/-!
Shared 14-account open-LP withdrawal geometry & `Core.dispatch` linked-CPI bridge
for `TypedVaultLpWdNonZeroImWitness` (Issue #150).
-/
set_option autoImplicit false
namespace Percolator.Verify.TypedVaultLpOpenWdBridge
open LeanSVM LeanSVM.CPI LeanSVM.Verify LeanSVM.Verify.WireAuto.CpiBufAuto
open LeanSVM.Verify.MathSpecs LeanSVM.Verify.CpiInvokeAuto
open Percolator Percolator.PercolatorVault
open Percolator.Verify.TypedVaultWithdrawExists Percolator.Verify.TypedVaultWithdrawCpi
open Percolator.Verify.TypedVaultWithdrawFinal Percolator.Verify.TypedVaultWithdrawFull
open Percolator.Verify.TypedVaultCpiDischarge
open Percolator.Verify.TypedVaultOpenDelayedDischarge Percolator.Verify.TypedVaultOpenTrailGeneral
open Percolator.Verify.TypedVaultOpenDelayedWitness
open Percolator.Verify.TypedVaultLpWithdrawPre Percolator.Verify.TypedVaultLpDelta
open Percolator.Verify.TypedVaultLpFlatWdBridge

/-- Discharge `CoreVaultWithdrawTrailPaymentContract5x` directly under `Core.dispatch` (without
`coreDispatchAtSlot`) when `s.slot = 0`, using `linked_core_op7_trail_exists`. -/
theorem core_op7_trail_payment5x_core_dispatch {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (fallback : VerifyCpiHandler)
    (hSlot0 : s.slot = 0)
    (handler : s.cpiHandler = calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (transport : ∀ u, u.txDataAllocated = s.txDataAllocated →
      CpiInvokeSpec s u (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
        a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
        (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views →
      let inv := (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
      memReadBytes u.mem inv.dataPtr 9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount →
      cpiPrivilegesValid u.mem inv = true →
      TrailCpiTransport u inv (vtViewsTrail a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
        a.dexVault a.tokProg mkts) (accKey s a.percProg) ∧ TrailPaymentAccess u inv ∧
      ∀ cs, marshalCpiCalleeState (accKey s a.percProg) u.mem inv = some cs →
        OpenOp7CalleeFacts u inv amount { cs with slot := s.slot }) :
    CoreVaultWithdrawTrailPaymentContract5x s a.percProg a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts amount := by
  intro u tx wire bytes priv
  obtain ⟨geom, access, reads⟩ := transport u tx wire bytes priv
  obtain ⟨cs, marshal⟩ := geom.marshal_exists
  have hCs0 : cs.slot = 0 := marshaled_slot_zero marshal
  have hEq : { cs with slot := s.slot } = cs := by
    cases cs
    dsimp only at hCs0 ⊢
    rw [hSlot0, hCs0]
  have facts : OpenOp7CalleeFacts u _ amount cs := hEq ▸ reads cs marshal
  obtain ⟨t, _, linked, lens, wb, increase, debit, credit, gate⟩ :=
    linked_core_op7_trail_exists fallback geom marshal facts priv
  have one : 1 < ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    have := access.seven
    omega
  have three : 3 < ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    have := access.seven
    omega
  have five : 5 < ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint
      a.dexVault a.tokProg mkts).call.inv u).infos.length := by
    have := access.seven
    omega
  have rd3 := geom.initial_word marshal 3 three SPL_TOKEN_AMOUNT_OFF access.destination
  have rd5 := geom.initial_word marshal 5 five SPL_TOKEN_AMOUNT_OFF access.vault
  have rb3 := geom.committed_word (t := t) marshal 3 three
    (access.writable 3 three (Or.inr (Or.inl rfl))) SPL_TOKEN_AMOUNT_OFF access.destination
  have rb5 := geom.committed_word (t := t) marshal 5 five
    (access.writable 5 five (Or.inr (Or.inr rfl))) SPL_TOKEN_AMOUNT_OFF access.vault
  have rb1 (off : UInt64) (fit : off.toNat + 8 ≤ PflOff.size.toNat) :=
    geom.committed_word (t := t) marshal 1 one (access.writable 1 one (Or.inl rfl)) off
      (Nat.le_trans fit access.portfolio)
  have rIm := rb1 PflOff.totalIm (by decide)
  have rCap := rb1 PflOff.capital (by decide)
  have rLocked := rb1 PflOff.totalLockedMm (by decide)
  simp only [vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero,
    List.getElem_cons_succ] at rd3 rd5 rb3 rb5 rIm rCap rLocked
  refine ⟨commitCpiCalleeWritable u.mem _ t, lens, ?_, fun _ => wb, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [handler]
    exact linked
  · rw [increase, UInt64.add_zero]
    exact UInt64.le_refl _
  · rw [increase, UInt64.add_zero]
    exact budget
  · rw [rb3]
    exact credit.trans (congrArg (· + amount) rd3)
  · rw [rb5]
    exact debit.trans (congrArg (· - amount) rd5)
  · rw [← rd3]
    exact facts.collateral.spl.credit
  · rw [← rd5]
    exact facts.collateral.spl.debit
  · unfold FiveImGateWords at gate ⊢
    rw [rIm, rCap, rLocked]
    exact gate

/-- Replace `s.cpiHandler` with the `coreDispatchAtSlot 0` handler for `GeneralOp7TrailHyps`. -/
def withSlot0Handler (s : SvmState) (percProg : AccountView)
    (fallback : VerifyCpiHandler) : SvmState :=
  { s with
    cpiHandler := calleeLinkedProgramCpiHandler (accKey s percProg)
      (coreDispatchAtSlot 0) fallback }

private theorem expectedCpiInfosList_mem_eq {s1 s2 : SvmState} (hMem : s1.mem = s2.mem)
    (p : Ptr) (vs : List AccountView) :
    expectedCpiInfosList s1 p vs = expectedCpiInfosList s2 p vs := by
  induction vs generalizing p with
  | nil => rfl
  | cons a vs ih =>
    simp only [expectedCpiInfosList, expectedCpiInfo, SvmState.readU64, SvmState.readU32, hMem, ih]

/-- Open-LP `PercolatorVault.dispatch` directly under `Core.dispatch` at `s.slot = 0`. -/
theorem vault_withdraw_open_lp_dispatch_core0 {nAccounts : UInt64} (input : Ptr) (a : Accs)
    (mkts : List AccountView) (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hSlot0 : s.slot = 0)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (fallback : VerifyCpiHandler)
    (general : 0 < (payoutOfFull a ix s).toNat →
      GeneralOp7TrailHyps (withSlot0Handler s a.percProg fallback) a mkts (payoutOfFull a ix s))
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) Core.dispatch fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ TypedVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) := by
  have hPay : 0 < (payoutOfFull a ix s).toNat →
      PayContractTrail5x a mkts (payoutOfFull a ix s) s := by
    intro hp P frame plain step
    let sAt : SvmState := withSlot0Handler s a.percProg fallback
    let PAt : SvmState := { P with cpiHandler := sAt.cpiHandler }
    have hKeyEq : accKey sAt a.percProg = accKey s a.percProg := rfl
    have hAtHdl : sAt.cpiHandler = calleeLinkedProgramCpiHandler (accKey sAt a.percProg)
        (coreDispatchAtSlot sAt.slot) fallback := by
      show calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot 0) fallback = _
      rw [hKeyEq, show sAt.slot = 0 from hSlot0]
    have hStab := stable_core_op7_of_general (general hp) fallback hAtHdl budget
    have hFrameAt : MemStackOr sAt PAt (Wall a) := frame
    have hPlainAt : Plain sAt PAt := by
      obtain ⟨m, stk, rfl⟩ := plain
      exact ⟨m, stk, rfl⟩
    have hStepAt : StackStep sAt PAt 592 := step
    obtain ⟨_, _, _, hTrans⟩ := hStab PAt hFrameAt hPlainAt hStepAt
    have hPFields : P.cpiHandler = s.cpiHandler ∧ P.slot = s.slot ∧
        P.txDataAllocated = s.txDataAllocated ∧ accKey P a.percProg = accKey s a.percProg := by
      obtain ⟨m, stk, rfl⟩ := plain
      refine ⟨rfl, rfl, rfl, ?_⟩
      exact (HdrEq.of_avoids frame (general hp).program ((general hp).headerClear a.percProg (by simp))).key
    refine core_op7_trail_payment5x_core_dispatch fallback (hPFields.2.1.trans hSlot0)
      (by rw [hPFields.1, hPFields.2.2.2]
          exact handler) (hPFields.2.2.1 ▸ budget) ?_
    intro u hAlloc hWire
    dsimp only
    intro hBytes hPriv
    let uAt : SvmState := { u with cpiHandler := sAt.cpiHandler }
    have hWireAt : CpiInvokeSpec PAt uAt
        (VLTrail PAt a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
        a.percProg ⟨PAt.stackSp - 1208 + 1120, 9⟩
        (VLTrail PAt a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
        (VLTrail PAt a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).views :=
      ⟨hWire.programPtr, hWire.dataPtr, hWire.dataLen, hWire.metas,
        hWire.infos.trans (expectedCpiInfosList_mem_eq (s1 := P) (s2 := PAt) rfl _ _), hWire.infosEnd,
        hWire.above, rfl, hWire.caller, hWire.trace, hWire.privileges⟩
    obtain ⟨hG, hA, hF⟩ := hTrans uAt hAlloc hWireAt hBytes hPriv
    refine ⟨?_, ?_, fun cs hm => ?_⟩
    · rcases hG with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
      exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
    · rcases hA with ⟨a1, a2, a3, a4, a5⟩
      exact ⟨a1, a2, a3, a4, a5⟩
    · rcases hF cs hm with ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩
      exact ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩
  obtain ⟨v, run, post⟩ := handleWithdrawVault_open_lp_exists input a mkts ix progId s hOpen safe
    hdr room align layT nh fh h qh BH PH hPay
  exact ⟨v, vault_dispatch_op3_of_handle hdr opcode run, post⟩

/-- Concrete 14-account slot pointers for `sampleDbIm` / `wdrImMetas` (`11` base + `mkt` +
`ammCtx` + `feed`). -/
def sampleOpenMkt : AccountView := 17179984880
def sampleOpenAmm : AccountView := 17179995680
def sampleOpenFeed : AccountView := 17180007872
def sampleOpenIxS : LeanSVM.ByteSlice := ⟨17180018272 + 8, 9⟩
def sampleOpenPid : Ptr := 17180018272 + 17

private theorem sampleOpen_lay_base : Lay sampleWdrAccs sampleOpenIxS := by
  constructor
  all_goals decide +kernel

/-- `LayTrail` for the 14-account `sampleWdrAccs` + `[sampleOpenMkt]` layout. -/
theorem sampleOpen_lay : LayTrail sampleWdrAccs sampleOpenIxS [sampleOpenMkt] := by
  refine ⟨sampleOpen_lay_base, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [List.forall_mem_cons, List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel

/-- `headerClear` for `GeneralOp7TrailHyps` on `sampleWdrAccs` + `[sampleOpenMkt]`. -/
theorem sampleOpen_headerClear :
    ∀ v ∈ sampleWdrAccs.percProg :: WViews sampleWdrAccs [sampleOpenMkt],
      Avoids v 88 (Wall sampleWdrAccs) := by
  have hS : ∀ x ∈ sampleWdrAccs.percProg :: WViews sampleWdrAccs [sampleOpenMkt],
      spansDisjoint x 88 sampleWdrAccs.receipt 240 ∧
      spansDisjoint x 88 sampleWdrAccs.owner 88 ∧
      spansDisjoint x 88 (sampleWdrAccs.vault.dataPtr + PvOff.totalShares) 8 ∧
      spansDisjoint x 88 (sampleWdrAccs.vault.dataPtr + PvOff.totalPendingShares) 8 := by
    simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  intro v hv
  obtain ⟨r, o, t, q⟩ := hS v hv
  exact avoids_wall r o t q

/-- `cpiAvoid` on `CpiFoot s (WViews sampleWdrAccs [sampleOpenMkt])` against `Wall`. -/
theorem sampleOpen_cpiAvoid (s : SvmState) :
    ∀ x, CpiFoot s (WViews sampleWdrAccs [sampleOpenMkt]) x →
      ¬ inSpanNat sampleWdrAccs.receipt 240 x ∧ ¬ inSpanNat sampleWdrAccs.owner 88 x ∧
      ¬ inSpanNat sampleWdrAccs.vault.dataPtr PvOff.size.toNat x := by
  have hSep : ∀ y ∈ WViews sampleWdrAccs [sampleOpenMkt],
      sampleWdrAccs.receipt.toNat + 240 ≤ y.toNat ∧
      sampleWdrAccs.owner.toNat + 88 ≤ y.toNat ∧
      sampleWdrAccs.vault.dataPtr.toNat + PvOff.size.toNat ≤ y.toNat := by
    simp only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.mem_nil_iff, false_implies, implies_true, and_true]
    decide +kernel
  intro x ⟨v, hv, lo, _⟩
  obtain ⟨r, o, t⟩ := hSep v hv
  exact ⟨fun h => by
      have upper : x.toNat < sampleWdrAccs.receipt.toNat + 240 := h.2
      omega,
    fun h => by
      have upper : x.toNat < sampleWdrAccs.owner.toNat + 88 := h.2
      omega,
    fun h => by
      have upper : x.toNat < sampleWdrAccs.vault.dataPtr.toNat + PvOff.size.toNat := h.2
      omega⟩

/-- Split `PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () t` (for Op 3) into
`(pvWithdrawPreCpi, hwCpi)` with exact `(payout, nm)` and `1265 ≤ uB2.stackSp.toNat`. -/
theorem open_wd_dispatch_to_pre_cpi {s0 t : SvmState} {payout nm : UInt64}
    (hDisp : PercolatorVault.dispatch ACC_MEM_LO s0 = .ok () t)
    (hOp3 : PercolatorVault.dispatch ACC_MEM_LO s0 = handleWithdrawVault ACC_MEM_LO s0)
    (hPayout : (match pvWithdrawPreCpi ACC_MEM_LO s0 with
      | .ok (_, p, _, nm') u => (p == payout) && (nm' == nm) && decide (1265 ≤ u.stackSp.toNat)
      | .err _ _ => false) = true) :
    ∃ a mk uB2,
      pvWithdrawPreCpi ACC_MEM_LO s0 = .ok (a, payout, mk, nm) uB2 ∧
      1265 ≤ uB2.stackSp.toNat ∧
      hwCpi a payout mk nm uB2 = .ok () t := by
  rw [hOp3, handleWithdrawVault_eq_preCpi_bind_hwCpi] at hDisp
  simp only [Bind.bind, SolanaM.bind] at hDisp
  cases hPre : pvWithdrawPreCpi ACC_MEM_LO s0 with
  | err _ _ =>
    rw [hPre] at hDisp
    cases hDisp
  | ok r uB2 =>
    rcases r with ⟨a, p, mk, nm'⟩
    rw [hPre] at hDisp hPayout
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hPayout
    rcases hPayout with ⟨⟨rfl, rfl⟩, hSp⟩
    exact ⟨a, mk, uB2, rfl, hSp, hDisp⟩

#print axioms core_op7_trail_payment5x_core_dispatch
#print axioms vault_withdraw_open_lp_dispatch_core0
#print axioms sampleOpen_lay
#print axioms sampleOpen_headerClear
#print axioms sampleOpen_cpiAvoid
#print axioms open_wd_dispatch_to_pre_cpi

end Percolator.Verify.TypedVaultLpOpenWdBridge

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedVaultLpOpenWdBridge."
