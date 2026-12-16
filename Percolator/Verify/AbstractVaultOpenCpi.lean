import Percolator.Verify.AbstractVaultOpenTrailBase
import LeanSVM.Verify.Hygiene
import Percolator.Verify.AbstractCoreCpiCommit
/-! # Linked Core Op 7 Trail CPI Execution & Slot Readback (Issues #114, #115, #171) -/
set_option autoImplicit false
namespace Percolator.Verify.AbstractVaultOpenCpi
open LeanSVM hiding addU64At subU64At requireNonDup requireSigner requireWritable requireKeyEq requireKeyNe
  getClockSlot
open LeanSVM.Verify TxBuilderAuto TxForward WireAuto TxCommitFrame FrameAuto ConstructiveChainAuto
open LeanSVM.Verify.DoStep LeanSVM.Verify.MathSpecs LeanSVM.Verify.SplTokenSpecs LeanSVM.Verify.ChainLiveness
open LeanSVM.Input Percolator.Verify.AbstractWindDownAndLiveness Percolator.Verify.AbstractWindDownTrace
open Percolator.Verify.TypedOutageExit Percolator.TypedAccounts Percolator.Core.Kernels.Specs
open LeanSVM.Verify.DispatchFrameTactic Percolator.Verify.AbstractWithdrawOpenMultiLeg
open Percolator.Verify.AbstractCoreCpiDischarge Percolator.Verify.AbstractVaultWithdrawFull Percolator
open LeanSVM.Verify.WireAuto.CpiBufAuto LeanSVM.Verify.ConstructiveAuto
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiCommitted LeanSVM.Verify.SplTransport
open Percolator.Verify.AbstractVaultWithdrawExists Percolator.Verify.AbstractVaultWithdrawCpi
open Percolator.Verify.AbstractVaultOpenFresh Percolator.Verify.AbstractVaultOpenCore
open Percolator.Verify.AbstractVaultOpenTrailBase

section TrailCpiAux
variable {n : Nat} {calleeId : Pubkey} {u : SvmState} {inv : CpiInvocation} {cs : SvmState}
  (hM : marshalCpiCalleeState calleeId u.mem inv = some cs)
  (hRes : resolveCpiInfos u.mem inv = some inv.infos) (hLenI : inv.infos.length = n)
  (hSpecs : cpiCalleeAccSpecs u.mem inv = List.map (cpiCalleeAccSpec u.mem inv) inv.infos)
  (hND : ∀ k : Fin n, ((cpiCalleeAccSpecs u.mem inv)[k.1]'(by
    rw [cpiCalleeAccSpecs_length hRes, hLenI]
    exact k.2)).isDup = false)
include hM hRes hLenI hSpecs hND

private theorem trail_slot_hdrs {k : Nat} (hkI : k < inv.infos.length) :
    let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
    cs.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (inv.infos[k]'hkI).lamportsPtr ∧
    cs.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[k]'hkI).dataLen ∧
    accOwner cs slot = memReadPubkey u.mem (inv.infos[k]'hkI).ownerPtr := by
  have hkS : k < (cpiCalleeAccSpecs u.mem inv).length := by
    rw [cpiCalleeAccSpecs_length hRes]
    exact hkI
  have hVSp := (marshalCpiCalleeState_valid_input hM).slotsValid k hkS
  unfold ValidAccSlot at hVSp
  have hDk : ((cpiCalleeAccSpecs u.mem inv)[k]'hkS).isDup = false := hND ⟨k, hLenI ▸ hkI⟩
  simp only [hDk, Bool.false_eq_true, ↓reduceIte] at hVSp
  have hSpecK : (cpiCalleeAccSpecs u.mem inv)[k]'hkS = cpiCalleeAccSpec u.mem inv (inv.infos[k]'hkI) := by
    simp only [hSpecs, List.getElem_map]
  rw [hSpecK] at hVSp
  exact ⟨hVSp.2.2.2.2.2.2.1, hVSp.2.2.2.2.2.2.2.1, hVSp.2.2.2.2.2.1⟩

private theorem trail_diff_ok {cs' : SvmState} (hInfoMax : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN)
    (hBs : cs.cpiBaselineMem.isSome = true → cs'.cpiBaselineMem = some cs'.mem)
    (hUnch : ∀ k, k < n →
      cs'.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset) =
        cs.readU64 (accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k + ABI.accDataLenOffset)) :
    cpiDirectDiffValid (cs'.cpiBaselineMem.getD cs.mem) cs'.mem (pubkeyToBytes calleeId)
      cs.cpiBaselineSlots = true := by
  have hBase := marshalCpiCalleeStateWith_baseline hM
  rw [hBs (by
    rw [hBase.1]
    rfl)]
  refine CpiCommitAuto.cpiDirectDiffValid_refl cs'.mem (pubkeyToBytes calleeId) cs.cpiBaselineSlots fun sl hsl => by
    rw [hBase.2, cpiBaselineSlotsOf, List.mem_filterMap] at hsl
    obtain ⟨⟨spec, k⟩, hkIn, hEqSl⟩ := hsl
    have hkLen : k < (cpiCalleeAccSpecs u.mem inv).length := by
      have := List.mem_zipIdx hkIn
      omega
    have hSLen : (cpiCalleeAccSpecs u.mem inv).length = n := by rw [cpiCalleeAccSpecs_length hRes, hLenI]
    have hKn : k < n := by omega
    have hNotDup : spec.isDup = false :=
      (by simpa only [Nat.sub_zero] using (List.mem_zipIdx hkIn).2.2 :
        spec = (cpiCalleeAccSpecs u.mem inv)[k]'hkLen) ▸ hND ⟨k, hKn⟩
    simp only [hNotDup, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hEqSl
    rw [← hEqSl]
    have hkI : k < inv.infos.length := hLenI ▸ hKn
    have hCsLen := (trail_slot_hdrs hM hRes hLenI hSpecs hND hkI).2.1
    have hMaxLe := UInt64.le_iff_toNat_le.mp (hInfoMax _ (List.getElem_mem hkI))
    have : ABI.accDataLenOffset = 80 := rfl
    have : MAX_ACCOUNT_DATA_LEN.toNat = 10_485_760 := rfl
    have : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
    dsimp only
    rw [memReadU64_eq_readU64 cs', ← ‹ABI.accDataLenOffset = 80›, hUnch k hKn, hCsLen]
    omega

private theorem trail_unch_adapt {cs' : SvmState}
    (hUnch : ∀ k, k < n →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) k
      cs'.readU64 (slot + ABI.accLamportsOffset) = cs.readU64 (slot + ABI.accLamportsOffset) ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = cs.readU64 (slot + ABI.accDataLenOffset) ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        cs.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m))) :
    ∀ i (hi : i < inv.infos.length), cpiMetaAllowsWrite u.mem inv (inv.infos[i]'hi) = true →
      let slot := accPtr ACC_MEM_LO (cpiCalleeAccSpecs u.mem inv) i
      cs'.readU64 (slot + ABI.accLamportsOffset) = memReadU64 u.mem (inv.infos[i]'hi).lamportsPtr ∧
      cs'.readU64 (slot + ABI.accDataLenOffset) = (inv.infos[i]'hi).dataLen ∧
      (∀ m : Nat, m < 32 → cs'.mem (slot + ABI.accOwnerOffset + UInt64.ofNat m) =
        u.mem ((inv.infos[i]'hi).ownerPtr + UInt64.ofNat m)) := by
  intro i hi _
  obtain ⟨u1, u2, u3⟩ := hUnch i (hLenI ▸ hi)
  obtain ⟨hCsLam, hCsLen, hOwEq⟩ := trail_slot_hdrs hM hRes hLenI hSpecs hND hi
  refine ⟨u1.trans hCsLam, u2.trans hCsLen, fun m hm => (u3 m hm).trans ?_⟩
  unfold accOwner AccountView.ownerPtr at hOwEq
  rw [← memReadPubkey_eq_readPubkey cs] at hOwEq
  exact readPubkey_byte_eq hOwEq hm

end TrailCpiAux

private theorem linked_core_op7_trail_exists_gen {u raw : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} {amount : UInt64} (fallback : VerifyCpiHandler)
    (prog : SvmProgram) (cs : SvmState)
    (hProg : ∀ t, Core.dispatch ACC_MEM_LO cs = .ok () t → prog ACC_MEM_LO raw = .ok () t)
    (hMem : cs.mem = raw.mem) (hBase : cs.cpiBaselineMem = raw.cpiBaselineMem)
    (geom : TrailCpiTransport u inv views program)
    (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (facts : OpenOp7CalleeFacts u inv amount cs)
    (priv : cpiPrivilegesValid u.mem inv = true) :
    ∃ t, Core.dispatch ACC_MEM_LO cs = .ok () t ∧
      calleeLinkedProgramCpiHandler program prog fallback u.mem inv = (0, commitCpiCalleeWritable u.mem inv t) ∧
      cpiDataLensValid u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = true ∧
      cpiCommittedWritebackOk u.mem (commitCpiCalleeWritable u.mem inv t) inv = true ∧
      cpiTotalDataIncrease u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = 0 ∧
      splBalance t (calleeView u inv 5) = splBalance raw (calleeView u inv 5) - amount ∧
      splBalance t (calleeView u inv 3) = splBalance raw (calleeView u inv 3) + amount ∧
      FiveImGateWords t.readU64 (calleeView u inv 1).dataPtr := by
  obtain ⟨t, run, cap, _, _, debit, credit, frame, base⟩ :=
    core_withdraw_open_exists facts.collateral (calleeMarkets u inv) facts.fresh facts.room
  have gate := fiveImGateWords_of_core_op7_frame facts.collateral cap frame facts.five
  have len : 1 ≤ (calleeIx u inv).len.toNat := by
    change 1 ≤ inv.dataLen.toNat
    rw [geom.ixLen]
    decide
  have dispatch := core_dispatch_op7 facts.parsed len facts.opcode run
  have headers : ∀ i, i < inv.infos.length →
      let slot := calleeView u inv i
      t.readU64 (slot + ABI.accLamportsOffset) = raw.readU64 (slot + ABI.accLamportsOffset) ∧
      t.readU64 (slot + ABI.accDataLenOffset) = raw.readU64 (slot + ABI.accDataLenOffset) ∧
      ∀ k : Nat, k < 32 → t.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) =
        raw.mem (slot + ABI.accOwnerOffset + UInt64.ofNat k) := by
    intro i hi
    have hdr := HdrEq.of_avoids frame (facts.headerMem i hi) (facts.headerClear i hi)
    have rU64 (off : UInt64) : cs.readU64 (calleeView u inv i + off) = raw.readU64 (calleeView u inv i + off) := by
      rw [← memReadU64_eq_readU64 cs, ← memReadU64_eq_readU64 raw, hMem]
    refine ⟨hdr.lamports.trans (rU64 _), hdr.dataLen.trans (rU64 _), fun k hk => ?_⟩
    exact readPubkey_byte_eq (by
      rw [memReadPubkey_eq_readPubkey t, ← hMem, memReadPubkey_eq_readPubkey cs]
      exact hdr.owner) hk
  have maxLen : ∀ info ∈ inv.infos, info.dataLen ≤ MAX_ACCOUNT_DATA_LEN := fun info hmem =>
    let ⟨i, hlt, e⟩ := List.mem_iff_getElem.mp hmem
    e ▸ (geom.originalLength i hlt).2
  have diff := trail_diff_ok marshal geom.resolve rfl geom.specs geom.nondup maxLen
    (fun hb => base (hBase.symm ▸ hb)) (fun i hi => (headers i hi).2.1)
  have linked := calleeLinkedCpiHandler_callee_succeeds program (calleeEntryOfProgram prog)
    fallback u.mem inv raw t geom.target priv marshal
      ((calleeEntryOfProgram_ok0_iff prog raw t).mpr (hProg t dispatch)) diff
  have unchanged := trail_unch_adapt marshal geom.resolve rfl geom.specs geom.nondup headers
  obtain ⟨lens, wb, increase⟩ := CpiCommitAuto.agave_commit_checks_ok geom.resolve rfl geom.unique
    geom.geom geom.originalLength unchanged
  have balEq (v : AccountView) : splBalance cs v = splBalance raw v := by
    unfold splBalance
    rw [← memReadU64_eq_readU64 cs, ← memReadU64_eq_readU64 raw, hMem]
  exact ⟨t, dispatch, linked, lens, wb, increase,
    debit.trans (by rw [balEq]), credit.trans (by rw [balEq]), gate⟩

/-- Execute real Core dispatch and validate its complete Agave proposal for all trailing accounts. -/
theorem linked_core_op7_trail_exists {u cs : SvmState} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} {amount : UInt64} (fallback : VerifyCpiHandler)
    (geom : TrailCpiTransport u inv views program) (marshal : marshalCpiCalleeState program u.mem inv = some cs)
    (facts : OpenOp7CalleeFacts u inv amount cs) (priv : cpiPrivilegesValid u.mem inv = true) :
    ∃ t, Core.dispatch ACC_MEM_LO cs = .ok () t ∧
      calleeLinkedProgramCpiHandler program Core.dispatch fallback u.mem inv =
        (0, commitCpiCalleeWritable u.mem inv t) ∧
      cpiDataLensValid u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = true ∧
      cpiCommittedWritebackOk u.mem (commitCpiCalleeWritable u.mem inv t) inv = true ∧
      cpiTotalDataIncrease u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = 0 ∧
      splBalance t (calleeView u inv 5) = splBalance cs (calleeView u inv 5) - amount ∧
      splBalance t (calleeView u inv 3) = splBalance cs (calleeView u inv 3) + amount ∧
      FiveImGateWords t.readU64 (calleeView u inv 1).dataPtr :=
  linked_core_op7_trail_exists_gen fallback Core.dispatch cs (fun _ h => h) rfl rfl geom marshal facts priv

/-- Execute real Core dispatch at injected slot and validate its complete Agave proposal. -/
theorem linked_core_op7_trail_exists_at_slot {u raw : SvmState} {slot : UInt64} {inv : CpiInvocation}
    {views : List AccountView} {program : Pubkey} {amount : UInt64} (fallback : VerifyCpiHandler)
    (geom : TrailCpiTransport u inv views program) (marshal : marshalCpiCalleeState program u.mem inv = some raw)
    (facts : OpenOp7CalleeFacts u inv amount { raw with slot := slot })
    (priv : cpiPrivilegesValid u.mem inv = true) :
    ∃ t, Core.dispatch ACC_MEM_LO { raw with slot := slot } = .ok () t ∧
      calleeLinkedProgramCpiHandler program (coreDispatchAtSlot slot) fallback u.mem inv =
        (0, commitCpiCalleeWritable u.mem inv t) ∧
      cpiDataLensValid u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = true ∧
      cpiCommittedWritebackOk u.mem (commitCpiCalleeWritable u.mem inv t) inv = true ∧
      cpiTotalDataIncrease u.mem (commitCpiCalleeWritable u.mem inv t) inv inv.infos = 0 ∧
      splBalance t (calleeView u inv 5) = splBalance raw (calleeView u inv 5) - amount ∧
      splBalance t (calleeView u inv 3) = splBalance raw (calleeView u inv 3) + amount ∧
      FiveImGateWords t.readU64 (calleeView u inv 1).dataPtr :=
  linked_core_op7_trail_exists_gen fallback (coreDispatchAtSlot slot) { raw with slot := slot }
    (fun _ h => h) rfl rfl geom marshal facts priv

end Percolator.Verify.AbstractVaultOpenCpi

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultOpenCpi."
