import Percolator.Verify.AbstractVaultOpenTrailSpl
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account Callee Open Facts & Stable Read Obligations (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailCallee
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts Percolator.Verify.AbstractCoreCpiDischarge
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultWithdrawFinal Percolator.Verify.AbstractVaultWithdrawFull
open Percolator.Verify.AbstractVaultOpenTrailBase Percolator.Verify.AbstractVaultOpenPay
open Percolator.Verify.AbstractVaultOpenTrailGeom Percolator.Verify.AbstractVaultOpenTrailCodec
open Percolator.Verify.AbstractVaultOpenTrailAccess Percolator.Verify.AbstractVaultOpenTrailReloc
open Percolator.Verify.AbstractVaultOpenTrailHelpers Percolator.Verify.AbstractVaultOpenTrailFresh
open Percolator.Verify.AbstractVaultOpenTrailSpl

theorem callee_open_of_general {s P u cs : SvmState} {a : Accs}
    {mkts : List AccountView} {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (marshal : marshalCpiCalleeState (accKey P a.percProg) u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = some cs)
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount) :
    OpenOp7CalleeFacts u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      amount { cs with slot := P.slot } := by
  let inv := (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  have rel : CalleeReloc h (inv := inv) geom marshal := calleeReloc_of_general h frame step wire geom marshal
  have len := rel.len
  have clear (i : Nat) (hi : i < inv.infos.length) (j off : Nat)
      (hj : j < 7 := by decide) (fit : off + 8 ≤ minSlotLen j := by decide) :
      Avoids (calleeView u inv i) 88 (inSpan ((calleeView u inv j).dataPtr + UInt64.ofNat off) 8) := by
    have fitL := Nat.le_trans fit (reloc_slotSz rel hj)
    have sep : i ≠ j ∨ 0 + 88 ≤ 88 + off ∨ 88 + off + 8 ≤ 0 := by
      by_cases eq : i = j
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inl eq
    simpa only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero, show UInt64.ofNat 88 = 88 from rfl,
      show UInt64.ofNat 8 = 8 from rfl] using
      reloc_dataAvoids rel i j hi (by omega) 0 88 off 8 (Nat.le_add_right 88 _) (by omega) sep
  exact {
    collateral := callee_collateral_of_general h frame plain step allocated wire geom marshal priv bytes
    parsed := by
      have valid := validSerializedInput_of_mem_eq (s1 := cs) (s2 := { cs with slot := P.slot }) rfl
        (marshalCpiCalleeState_valid_input marshal)
      simpa only [cpiCalleeAccSpecs_length geom.resolve] using valid.parseIxOnly_valid
    opcode := (callee_ix_read geom.ixLen bytes marshal).1
    fresh := callee_fresh_of_general h frame plain step wire geom marshal
    room := (callee_stack_room marshal).1
    five := by
      rw [reloc_wFit rel 1 PflOff.totalIm, reloc_wFit rel 1 PflOff.capital, reloc_wFit rel 1 PflOff.totalLockedMm]
      exact h.five
    headerMem := fun i hi => ⟨(rel.bounds i hi).1, by
      have := (rel.bounds i hi).2
      change (calleeView u inv i).toNat + 88 < 2 ^ 64
      omega⟩
    headerClear := fun i hi x hx writes => by
      rcases writes with cap | total | balance | vault | dest
      · exact (clear i hi 1 PflOff.capital.toNat) x hx cap
      · exact (clear i hi 0 DexOff.totalCapital.toNat) x hx total
      · exact (clear i hi 0 DexOff.vaultBalance.toNat) x hx balance
      · exact (clear i hi 5 64) x hx vault
      · exact (clear i hi 3 64) x hx dest }

private theorem payment_access_of_sizes {s P u : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (wire : CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey P a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true)
    (hPfl : P.readU64 (a.vaultPfl + ABI.accDataLenOffset) = s.readU64 (a.vaultPfl + ABI.accDataLenOffset))
    (hDest : P.readU64 (a.destTok + ABI.accDataLenOffset) = s.readU64 (a.destTok + ABI.accDataLenOffset))
    (hVault : P.readU64 (a.dexVault + ABI.accDataLenOffset) = s.readU64 (a.dexVault + ABI.accDataLenOffset)) :
    TrailPaymentAccess u
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) :=
  trail_payment_access_core wire geom priv
  (by
    rw [hPfl, h.portfolioLength]
    exact Nat.le_refl _)
  (by
    have sz : s.readU64 (a.destTok + ABI.accDataLenOffset) = 165 := h.spl.destSz
    rw [hDest, sz]
    decide)
  (by
    have sz : s.readU64 (a.dexVault + ABI.accDataLenOffset) = 165 := h.spl.vaultSz
    rw [hVault, sz]
    decide)

theorem payment_access_of_general {s u : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount)
    (wire : CpiInvokeSpec s u
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨s.stackSp - 1208 + 1120, 9⟩
      (VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts))
    (geom : TrailCpiTransport u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u)
      (WViews a mkts) (accKey s a.percProg))
    (priv : cpiPrivilegesValid u.mem
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) = true) :
    TrailPaymentAccess u
      ((VLTrail s a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u) :=
  payment_access_of_sizes h wire geom priv rfl rfl rfl

/-- General caller read facts survive the vault prefix for every nonempty trail up to eight markets. -/
theorem stable_core_op7_of_general {s : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} (h : GeneralOp7TrailHyps s a mkts amount) (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) :
    StableCoreOp7TrailReadFacts s a mkts amount := by
  intro P frame plain step
  have hdr (v : AccountView) (hv : v ∈ a.percProg :: WViews a mkts) : HdrEq s P v :=
    HdrEq.of_avoids frame (by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h.program
      · exact h.serialized.headers v hv) (h.headerClear v hv)
  have serial := h.serialized.mem_frame frame (fun v hv => h.headerClear v (List.mem_cons_of_mem _ hv))
  have fields : P.cpiHandler = s.cpiHandler ∧ P.slot = s.slot ∧ P.txDataAllocated = s.txDataAllocated := by
    obtain ⟨m, stk, rfl⟩ := plain
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨fallback, ?_, fields.2.2 ▸ budget, ?_⟩
  · rw [fields.1, fields.2.1, (hdr a.percProg (by simp)).key]
    exact handler
  · intro u allocated wire inv bytes priv
    have order :
        (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries.map
          (·.1) = WViews a mkts := by
      simp [VLTrail, vtLayoutTrail, vtEntriesTrail, vtEntries, trailEntries, WViews, vtViewsTrail,
        List.map_map, Function.comp_def]
    change CpiInvokeSpec P u
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts) at wire
    obtain ⟨raw, marshal, geom, _, _⟩ := trail_transport_of_serialized (k := mkts.length) wire
      (Nat.le_trans step.2 h.room.2) serial order
      (by simp only [WViews, vtViewsTrail, List.length_append, List.length_cons, List.length_nil])
      h.eight rfl h.program
    exact ⟨geom, payment_access_of_sizes h wire geom priv
        (hdr a.vaultPfl (by simp [WViews, vtViewsTrail])).dataLen
        (hdr a.destTok (by simp [WViews, vtViewsTrail])).dataLen
        (hdr a.dexVault (by simp [WViews, vtViewsTrail])).dataLen,
      fun cs hm => callee_open_of_general h frame plain step allocated wire geom hm priv bytes⟩

end Percolator.Verify.AbstractVaultOpenTrailCallee

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailCallee."
