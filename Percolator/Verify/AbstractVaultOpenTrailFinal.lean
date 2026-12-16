import Percolator.Verify.AbstractVaultOpenTrailCallee
import Percolator.Verify.AbstractVaultOpenCompose
import LeanSVM.Verify.Hygiene
/-! # General Trailing-Account DEX Buckets & Production Dispatch Headlines (Issues #114, #115, #120, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenTrailFinal
open LeanSVM LeanSVM.Verify LeanSVM.Verify.WireAuto LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.DoStep
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.ConstructiveAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.StructFrameAuto Percolator Percolator.TypedAccounts Percolator.PercolatorVault
open Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractVaultWithdrawExists
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFinal
open Percolator.Verify.AbstractVaultWithdrawFull Percolator.Verify.AbstractVaultOpenCore
open Percolator.Verify.AbstractVaultOpenTrailBase Percolator.Verify.AbstractVaultOpenCpi
open Percolator.Verify.AbstractVaultOpenCompose Percolator.Verify.AbstractVaultOpenTrailGeom
open Percolator.Verify.AbstractVaultOpenTrailAccess Percolator.Verify.AbstractVaultOpenTrailReloc
open Percolator.Verify.AbstractVaultOpenTrailHelpers Percolator.Verify.AbstractVaultOpenTrailCallee

/-- Exact DEX bucket readback (totalCapital, totalInsurance, totalBuffer) after real linked Core Op 7. -/
theorem dex_buckets_of_general {s P u v : SvmState} {a : Accs} {mkts : List AccountView}
    {amount : UInt64} {fallback : VerifyCpiHandler} {reserve : Nat}
    (h : GeneralOp7TrailHyps s a mkts amount)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC)
    (frame : MemStackOr s P (Wall a)) (plain : Plain s P) (step : StackStep s P 592)
    (allocated : u.txDataAllocated = P.txDataAllocated)
    (bytes : memReadBytes u.mem
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).dataPtr
      9 = [IxOp.withdrawCollateral] ++ u64ToLeBytes amount)
    (dexPad : a.dex.dataPtr.toNat + DexOff.size.toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (spec : CpiForwardSpec P u v
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call
      a.percProg ⟨P.stackSp - 1208 + 1120, 9⟩
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).entries
      (WViews a mkts) reserve) :
    v.readU64 (a.dex.dataPtr + DexOff.totalCapital) = s.readU64 (a.dex.dataPtr + DexOff.totalCapital) - amount ∧
    v.readU64 (a.dex.dataPtr + DexOff.totalInsurance) = s.readU64 (a.dex.dataPtr + DexOff.totalInsurance) ∧
    v.readU64 (a.dex.dataPtr + DexOff.totalBuffer) = s.readU64 (a.dex.dataPtr + DexOff.totalBuffer) := by
  obtain ⟨fb, hH, _, hOpen⟩ := stable_core_op7_of_general h fallback handler budget P frame plain step
  obtain ⟨geom, _, hCallee⟩ := hOpen u allocated spec.wire bytes spec.ok.privileges
  obtain ⟨raw, marshal⟩ := geom.marshal_exists
  have facts := hCallee raw marshal
  obtain ⟨t, dispatch, linked, _, _, _, _, _, _⟩ :=
    linked_core_op7_trail_exists_at_slot fb geom marshal facts spec.ok.privileges
  let inv := (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u
  let cv := calleeView u inv
  have rel : CalleeReloc h (inv := inv) geom marshal := calleeReloc_of_general h frame step spec.wire geom marshal
  change TrailCpiTransport u inv (WViews a mkts) (accKey P a.percProg) at geom
  change marshalCpiCalleeState (accKey P a.percProg) u.mem inv = some raw at marshal
  have len := rel.len
  have len' :
      ((VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.inv u).infos.length =
      7 + mkts.length := rel.len
  have sizes := rel.sizes
  obtain ⟨t', dispatch', _, cap, _, _, _, cFrame, _⟩ :=
    core_withdraw_open_exists facts.collateral (calleeMarkets u inv) facts.fresh facts.room
  have route : TypedChainComposition.route IxOp.withdrawCollateral ACC_MEM_LO =
      Core.VaultOps.handleWithdrawCollateral ACC_MEM_LO := by
    unfold TypedChainComposition.route
    repeat (rw [ite_eq_right (by decide)])
    simp only [beq_self_eq_true, ↓reduceIte]
  have len1 : 1 ≤ (calleeIx u inv).len.toNat := by
    change 1 ≤ inv.dataLen.toNat
    rw [geom.ixLen]
    decide
  rw [TypedChainComposition.dispatch_eq_route facts.parsed len1, facts.opcode, route, dispatch'] at dispatch
  have eqT : t' = t := (SvmStep.ok.inj dispatch).2
  subst t'
  have proposalEq : proposal
      (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call u =
      commitCpiCalleeWritable u.mem inv t := by
    have hCall := spec.ok.success
    rw [spec.wire.handler, hH] at hCall
    exact (Prod.mk.inj (hCall.symm.trans linked)).2
  have serP := h.serialized.mem_frame frame (fun v hv => h.headerClear v (List.mem_cons_of_mem _ hv))
  have hdrDex := rel.hdr a.dex (by simp [WViews, vtViewsTrail])
  have dexLenP : P.readU64 (a.dex + ABI.accDataLenOffset) = DexOff.size := hdrDex.dataLen.trans h.dexLength
  have dexWritable := trail_writable_of_sel spec.wire.metas geom spec.ok.privileges 0
    (by
      rw [len']
      omega) (Or.inl rfl)
  have initDexWord (off : UInt64) (fit : off.toNat + 8 ≤ DexOff.size.toNat) :
      ({ raw with slot := P.slot } : SvmState).readU64 ((cv 0).dataPtr + off) = s.readU64 (a.dex.dataPtr + off) := by
    simpa only [WViews, vtViewsTrail, List.cons_append, List.nil_append, List.getElem_cons_zero] using
      reloc_wFit rel 0 off (by decide) fit
  have bucketKept (off : UInt64) (hOff : off = DexOff.totalInsurance ∨ off = DexOff.totalBuffer) :
      t.readU64 ((cv 0).dataPtr + off) = ({ raw with slot := P.slot } : SvmState).readU64 ((cv 0).dataPtr + off) := by
    have bd0 : inAccMem (cv 0) (88 + DexOff.size.toNat) := by simpa only [sizes.1] using rel.bounds 0 (by omega)
    have fitOff : off.toNat + 8 ≤ DexOff.size.toNat := by
      rcases hOff with rfl | rfl
      all_goals decide
    have h88 : (88 : UInt64).toNat = 88 := rfl
    have dp := dataPtr_toNat_of_lt (a := cv 0) (by
      have := bd0.2
      omega)
    have add := u64_add_toNat_noWrap (a := (cv 0).dataPtr) (b := off) (by
      have := bd0.2
      omega)
    have h8 : (8 : UInt64).toNat = 8 := rfl
    have spOff : SpanValid ((cv 0).dataPtr + off) 8 :=
      ⟨by
        have := bd0.1
        omega, by
        have := bd0.2
        omega⟩
    have ptrEq : (cv 0).dataPtr + off = cv 0 + UInt64.ofNat (88 + off.toNat) := by
      change cv 0 + 88 + off = _
      rw [UInt64.add_assoc, show (88 : Ptr) = UInt64.ofNat 88 from rfl, UInt64.ofNat_add, UInt64.ofNat_toNat]
    have clear (j : Nat) (o : UInt64)
        (sep : 0 ≠ j ∨ 88 + off.toNat + 8 ≤ 88 + o.toNat ∨ 88 + o.toNat + 8 ≤ 88 + off.toNat)
        (hj : j < 7 := by decide) (fo : o.toNat + 8 ≤ minSlotLen j := by decide) :
        Avoids ((cv 0).dataPtr + off) 8 (inSpan ((cv j).dataPtr + o) 8) := by
      have fitL := Nat.le_trans fo (reloc_slotSz rel hj)
      have dj := reloc_dataAvoids rel 0 j (by omega) (by omega) (88 + off.toNat) 8 o.toNat 8
        (by
          rw [sizes.1]
          omega) (by omega) sep
      dsimp only [cv] at ptrEq ⊢
      simpa only [← ptrEq, UInt64.ofNat_toNat, show UInt64.ofNat 8 = 8 from rfl] using dj
    refine CpiBufAuto.readU64_outside_writes cFrame spOff fun x hx writes => ?_
    rcases writes with p | c | b | d | cr
    · exact (clear 1 PflOff.capital (Or.inl (by decide))) x hx p
    · exact (clear 0 DexOff.totalCapital (Or.inr (by
        rcases hOff with rfl | rfl
        all_goals decide))) x hx c
    · exact (clear 0 DexOff.vaultBalance (Or.inr (by
        rcases hOff with rfl | rfl
        all_goals decide))) x hx b
    · exact (clear 5 64 (Or.inl (by decide))) x hx d
    · exact (clear 3 64 (Or.inl (by decide))) x hx cr
  have wins : ∀ w ∈ WViews a mkts, AccWindow w := fun w hw => ⟨(serP.headers w hw).1, by
    have := (serP.headers w hw).2
    omega⟩
  obtain ⟨q, found⟩ := resolve_mem (WViews a mkts)
    (VLTrail P a.dex a.vaultPfl a.vaultAuthPda a.destTok a.mint a.dexVault a.tokProg mkts).call.infosPtr
    serP.unique (a := a.dex) (by simp [WViews, vtViewsTrail])
  have progWin : AccWindow a.percProg := ⟨h.program.1, by
    have := h.program.2
    omega⟩
  have readback (off : UInt64) (fit : off.toNat + 8 ≤ DexOff.size.toNat) :
      v.readU64 (a.dex.dataPtr + off) = t.readU64 ((cv 0).dataPtr + off) := by
    have committed := geom.committed_word (t := t) marshal 0 (by
      rw [len']
      omega) dexWritable off (sizes.1 ▸ fit)
    have result := spec.writeback_view_owned_u64 (Nat.le_trans step.2 h.room.2)
      (wins _ (by simp [WViews, vtViewsTrail])) progWin wins
      (i := 0) (w := 1) (sg := 0) (infoPtr := q) (off := off) rfl found (by decide)
      (hdrDex.owner.trans (h.dexOwner.trans (rel.hdr a.percProg (by simp)).key.symm))
      (dexLenP ▸ dexPad) (dexLenP ▸ fit)
    rw [proposalEq] at result
    exact result.trans (by simpa only [WViews, vtViewsTrail, List.cons_append, List.getElem_cons_zero] using committed)
  exact ⟨(readback DexOff.totalCapital (by decide)).trans
      (cap.trans (by rw [initDexWord DexOff.totalCapital (by decide)])),
    (readback DexOff.totalInsurance (by decide)).trans
      ((bucketKept DexOff.totalInsurance (Or.inl rfl)).trans (initDexWord DexOff.totalInsurance (by decide))),
    (readback DexOff.totalBuffer (by decide)).trans
      ((bucketKept DexOff.totalBuffer (Or.inr rfl)).trans (initDexWord DexOff.totalBuffer (by decide)))⟩

theorem vault_withdraw_open_lp_dispatch_general {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8) (safe : WithdrawSafety a mkts nAccounts s)
    (hdr : HdrN nAccounts input a ix progId s) (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (qh : QueueHyp a ix s.slot s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (general : 0 < (payoutOfFull a ix s).toNat → GeneralOp7TrailHyps s a mkts (payoutOfFull a ix s))
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ 1 ≤ mkts.length ∧
      WithdrawPostFull a ix s v (fun x => Wall a x ∨ AbstractVaultWithdrawCpi.CpiFoot s (WViews a mkts) x) :=
  vault_withdraw_open_lp_of_core_op7 input a mkts ix progId s hOpen safe hdr room align layT nh fh
    h qh BH PH (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

theorem vault_withdraw_delayed_dispatch_general {nAccounts : UInt64} (input : Ptr) (a : Accs) (mkts : List AccountView)
    (ix : LeanSVM.ByteSlice) (progId : Ptr) (s : SvmState)
    (hOpen : 1 ≤ mkts.length ∧ mkts.length ≤ 8)
    (hDelay : s.readU64 (AccountView.dataPtr a.vault + PvOff.withdrawDelaySlots) > 0)
    (hPendPos : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares) > 0)
    (hBurnLe : s.readU64 (ix.ptr + 1) ≤ s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.pendingWithdrawShares))
    (hMatured : s.readU64 (AccountView.dataPtr a.receipt + PvRecOff.withdrawUnlockSlot) ≤ s.slot)
    (safe : WithdrawSafety a mkts nAccounts s) (hdr : HdrN nAccounts input a ix progId s)
    (room : StackRoom s 2000) (align : s.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ix mkts) (nh : NavHyp a ix s.slot s)
    (fh : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mkts s.slot 0 s)
    (h : B1HypFull a ix s) (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ix s).toNat → PayHypsTrail a mkts s)
    (general : 0 < (payoutOfFull a ix s).toNat → GeneralOp7TrailHyps s a mkts (payoutOfFull a ix s))
    (fallback : VerifyCpiHandler)
    (handler : s.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s a.percProg) (coreDispatchAtSlot s.slot) fallback)
    (budget : s.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (opcode : s.readU8 ix.ptr = 3) :
    ∃ v, PercolatorVault.dispatch input s = .ok () v ∧ DelayedWithdrawTrailPost a mkts ix s v :=
  let _ := hOpen
  vault_withdraw_delayed_of_core_op7 input a mkts ix progId s hDelay hPendPos hBurnLe hMatured
    safe hdr room align layT nh fh h BH PH
    (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

theorem vault_delayed_request_and_dispatch_general {nAccounts : UInt64}
    (inputR inputW : Ptr) (r : ReqAccs) (a : Accs) (mktsR mktsW : List AccountView)
    (ixR ixW : LeanSVM.ByteSlice) (progIdR progIdW : Ptr) (s0 s1' : SvmState)
    (hOpen : 1 ≤ mktsW.length ∧ mktsW.length ≤ 8)
    (hDelay : s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) > 0)
    (hdrR : ReqHdr (11 - 6 + UInt64.ofNat mktsR.length) inputR r ixR progIdR s0)
    (roomR : StackRoom s0 400) (alignR : s0.stackSp.toNat % 8 = 0)
    (layR : ReqLay r ixR mktsR) (rh : ReqHyp r ixR s0)
    (fhR : FreshHypN r.vault r.vaultPfl r.percProg r.percProg mktsR s0.slot 2 s0)
    (hMatured : s0.slot + s0.readU64 (AccountView.dataPtr r.vault + PvOff.withdrawDelaySlots) ≤ s1'.slot)
    (hBurnLeReq : s1'.readU64 (ixW.ptr + 1) ≤ s0.readU64 (ixR.ptr + 1))
    (hSync : ∀ s1, handleRequestWithdrawVault inputR s0 = .ok () s1 → ReqPost r ixR s0 s1 →
      CrossTxAccountSync r a s1 s1')
    (safe : WithdrawSafety a mktsW nAccounts s1') (hdrW : HdrN nAccounts inputW a ixW progIdW s1')
    (roomW : StackRoom s1' 2000) (alignW : s1'.stackSp.toNat % 8 = 0)
    (layT : LayTrail a ixW mktsW) (nhW : NavHyp a ixW s1'.slot s1')
    (fhW : FreshHypN a.vault a.vaultPfl a.percProg a.percProg mktsW s1'.slot 0 s1')
    (hB1W : B1HypFull a ixW s1') (BH : BalHyps a)
    (PH : 0 < (payoutOfFull a ixW s1').toNat → PayHypsTrail a mktsW s1')
    (general : 0 < (payoutOfFull a ixW s1').toNat → GeneralOp7TrailHyps s1' a mktsW (payoutOfFull a ixW s1'))
    (fallback : VerifyCpiHandler)
    (handler : s1'.cpiHandler =
      calleeLinkedProgramCpiHandler (accKey s1' a.percProg) (coreDispatchAtSlot s1'.slot) fallback)
    (budget : s1'.txDataAllocated ≤ MAX_TX_DATA_ALLOC) (opcode : s1'.readU8 ixW.ptr = 3) :
    ∃ s1 v, handleRequestWithdrawVault inputR s0 = .ok () s1 ∧ ReqPost r ixR s0 s1 ∧
      CrossTxAccountSync r a s1 s1' ∧ PercolatorVault.dispatch inputW s1' = .ok () v ∧
      DelayedReqWithdrawTailPost a mktsW r ixR ixW s0 s1' v :=
  let _ := hOpen
  vault_delayed_request_and_dispatch_of_core_op7 inputR inputW r a mktsR mktsW ixR ixW
    progIdR progIdW s0 s1' hDelay hdrR roomR alignR layR rh fhR hMatured hBurnLeReq hSync safe hdrW
    roomW alignW layT nhW fhW hB1W BH PH
    (fun hp => stable_core_op7_of_general (general hp) fallback handler budget) opcode

end Percolator.Verify.AbstractVaultOpenTrailFinal

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenTrailFinal."
