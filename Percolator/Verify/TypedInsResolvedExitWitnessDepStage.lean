import Percolator.Verify.TypedInsResolvedExitWitnessDepFlat
import LeanSVM.Verify.Hygiene

/-!
# Concrete Stage 2b-ii: `depInitReceipt`, `depWrites`, and `s2CpiSetup` -> `s2FlatMem` (Issue #163)

Executes `depInitReceipt`, `depWrites`, and `s2CpiSetup` (via `CpiStaging.stageWord`) on the
output of `s2_depPre_ok`, proving `s2_preProg_spec`: `s2PreProg s2Fast` succeeds with `sPre`
whose `decodeCpiInvocation = s2InvLit`, `decodeCpiMetas`, 9-byte `rIxCoreDep`, and all account
memory (`>= ACC_MEM_LO`) agree identically with `s2FlatMem`.
-/

set_option autoImplicit false

namespace Percolator.Verify.TypedInsResolvedExitWitnessDepStage

open LeanSVM LeanSVM.Verify LeanSVM.ABI LeanSVM.Verify.WitnessAuto LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.CpiStaging LeanSVM.Verify.SymExec
open Percolator Percolator.Core Percolator.InsuranceModule AccountView
open Percolator.Verify.TypedInsDelayedExitFixture
open Percolator.Verify.TypedInsResolvedExitWitnessFixture
open Percolator.Verify.TypedInsResolvedExitWitnessHelper
open Percolator.Verify.TypedInsResolvedExitWitnessDepPre
open Percolator.Verify.TypedInsResolvedExitWitnessDepFlat
open Percolator.Verify.TypedAuthenticModuleDepositStage

private theorem s1_mem_ge_stack {s1 : SvmState} (hFr : SymFrame (fun _ => False) s2Fast s1)
    (a : Ptr) (ha : STACK_MEM_HI.toNat ≤ a.toNat) : s1.mem a = s2Fast.mem a :=
  hFr.mem a fun h => by
    rcases h with hLt | hF
    · have : s2Fast.stackSp.toNat = STACK_MEM_HI.toNat := rfl
      omega
    · exact hF.elim

private theorem s1_rdU64_ge {s1 : SvmState} (hFr : SymFrame (fun _ => False) s2Fast s1)
    (p : Ptr) (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hHi : p.toNat + 8 ≤ 2 ^ 64) :
    s1.readU64 p = s2Fast.readU64 p :=
  readU64_eq_of_memEqRange hHi fun y hy => by
    unfold inSpan at hy
    have : (8 : UInt64).toNat = 8 := rfl
    exact s1_mem_ge_stack hFr y (by omega)

private theorem s1_rdU32_ge {s1 : SvmState} (hFr : SymFrame (fun _ => False) s2Fast s1)
    (p : Ptr) (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hHi : p.toNat + 4 ≤ 2 ^ 64) :
    s1.readU32 p = s2Fast.readU32 p := by
  have hB (k : Nat) (hk : k < 4) : s1.mem (p + UInt64.ofNat k) = s2Fast.mem (p + UInt64.ofNat k) := by
    have hA : (p + UInt64.ofNat k).toNat = p.toNat + k := u64_add_ofNat_toNat_noWrap (by omega)
    exact s1_mem_ge_stack hFr _ (by omega)
  have hB0 : s1.mem p = s2Fast.mem p := by simpa using hB 0 (by omega)
  have hB1 : s1.mem (p + 1) = s2Fast.mem (p + 1) := hB 1 (by omega)
  have hB2 : s1.mem (p + 2) = s2Fast.mem (p + 2) := hB 2 (by omega)
  have hB3 : s1.mem (p + 3) = s2Fast.mem (p + 3) := hB 3 (by omega)
  unfold SvmState.readU32
  simp only [hB0, hB1, hB2, hB3]

private theorem s1_rdPk_ge {s1 : SvmState} (hFr : SymFrame (fun _ => False) s2Fast s1)
    (p : Ptr) (hLo : STACK_MEM_HI.toNat ≤ p.toNat) (hHi : p.toNat + 32 ≤ 2 ^ 64) :
    readPubkey s1 p = readPubkey s2Fast p := by
  have hW (off : UInt64) (ho : off.toNat ≤ 24) : s1.readU64 (p + off) = s2Fast.readU64 (p + off) := by
    have hA : (p + off).toNat = p.toNat + off.toNat := u64_add_toNat_noWrap (by omega)
    exact s1_rdU64_ge hFr (p + off) (by omega) (by omega)
  unfold readPubkey
  rw [s1_rdU64_ge hFr p hLo (by omega), hW 8 (by decide), hW 16 (by decide), hW 24 (by decide)]

theorem s2_depInit_ok {s1 : SvmState} (hFr : SymFrame (fun _ => False) s2Fast s1) :
    depInitReceipt (s2A 1) (s2A 0) (s2A 2) s1 = .ok () s1 := by
  have hCheck : s2Fast.readU32 (dataPtr (s2A 1) + InsRecOff.magic) = MAGIC_INS_RECPT ∧
      readPubkey s2Fast (dataPtr (s2A 1) + InsRecOff.pool) = readPubkey s2Fast (s2A 0).keyPtr ∧
      readPubkey s2Fast (dataPtr (s2A 1) + InsRecOff.owner) = readPubkey s2Fast (s2A 2).keyPtr := by
    decide +kernel
  have hMag : s1.readU32 (dataPtr (s2A 1) + InsRecOff.magic) = MAGIC_INS_RECPT :=
    (s1_rdU32_ge hFr _ (by decide) (by decide)).trans hCheck.1
  have hPool : pubkeyEq (dataPtr (s2A 1) + InsRecOff.pool) (s2A 0).keyPtr s1 = .ok true s1 :=
    (pubkeyEq_ok_iff _ _ true s1 s1).mpr ⟨by
      rw [s1_rdPk_ge hFr _ (by decide) (by decide), s1_rdPk_ge hFr _ (by decide) (by decide), hCheck.2.1]
      rfl, rfl⟩
  have hOwn : pubkeyEq (dataPtr (s2A 1) + InsRecOff.owner) (s2A 2).keyPtr s1 = .ok true s1 :=
    (pubkeyEq_ok_iff _ _ true s1 s1).mpr ⟨by
      rw [s1_rdPk_ge hFr _ (by decide) (by decide), s1_rdPk_ge hFr _ (by decide) (by decide), hCheck.2.2]
      rfl, rfl⟩
  unfold depInitReceipt
  simp only [Bind.bind, SolanaM.bind, loadU32, rawLoadU32, hMag,
    show (MAGIC_INS_RECPT == 0) = false from by decide,
    show (MAGIC_INS_RECPT == MAGIC_INS_RECPT) = true from rfl,
    Bool.false_eq_true, ↓reduceIte, SolanaM.require, hPool, hOwn, SolanaM.pure]

private theorem s2_getClock_ok {s : SvmState} (hSp : s.stackSp = STACK_MEM_HI) (hSlot : s.slot = 2900) :
    ∃ sC, InsuranceModule.getClockSlot s = .ok 2900 sC ∧ sC.stackSp = STACK_MEM_HI - 40 ∧
      (∀ a, STACK_MEM_HI.toNat ≤ a.toNat → sC.mem a = s.mem a) ∧
      sC.cpiBaselineMem = s.cpiBaselineMem ∧ sC.txDataAllocated = s.txDataAllocated ∧
      sC.cpiHandler = s.cpiHandler ∧ sC.linkedCalleeProgs = s.linkedCalleeProgs ∧
      sC.callerProgramId = s.callerProgramId ∧ sC.callerSlotPrivileges = s.callerSlotPrivileges := by
  unfold InsuranceModule.getClockSlot
  have hAl : stackAlloc 40 s = .ok (STACK_MEM_HI - 40) { s with stackSp := STACK_MEM_HI - 40 } := by
    unfold stackAlloc rawStackAlloc
    dsimp only
    rw [hSp]
    rfl
  let sC := (((((({ s with stackSp := STACK_MEM_HI - 40 }.writeU64 (STACK_MEM_HI - 40) s.slot).writeU64
    (STACK_MEM_HI - 40 + 8) s.epochStartTimestamp).writeU64 (STACK_MEM_HI - 40 + 16) s.epoch).writeU64
    (STACK_MEM_HI - 40 + 24) s.leaderScheduleEpoch).writeU64 (STACK_MEM_HI - 40 + 32)
    s.unixTimestamp))
  have hClkRun : sysGetClock (STACK_MEM_HI - 40) { s with stackSp := STACK_MEM_HI - 40 } = .ok 0 sC := by
    unfold sysGetClock
    split
    · exfalso
      rename_i h0
      exact absurd h0 (by decide)
    · split
      · exfalso
        rename_i h1
        exact absurd h1 (by decide)
      · rfl
  simp only [Bind.bind, SolanaM.bind, hAl, hClkRun, SolanaM.require, beq_self_eq_true, ↓reduceIte,
    loadU64, rawLoadU64, SolanaM.pure]
  refine ⟨sC, ?_, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hW (u : SvmState) (p v : UInt64)
        (hD : (STACK_MEM_HI - 40).toNat + 8 ≤ p.toNat ∧ p.toNat + 8 ≤ 2 ^ 64) :
        (u.writeU64 p v).readU64 (STACK_MEM_HI - 40 + 0) = u.readU64 (STACK_MEM_HI - 40 + 0) :=
      readU64_eq_of_memEqRange (by decide) fun y hy =>
        mem_writeU64_outside_span u p y v hD.2 fun hin => by
          unfold inSpan at hy hin
          have : (8 : UInt64).toNat = 8 := rfl
          have : (STACK_MEM_HI - 40 + 0 : Ptr).toNat = (STACK_MEM_HI - 40).toNat := by decide
          omega
    rw [hW _ (STACK_MEM_HI - 40 + 32) _ ⟨by decide, by decide⟩,
      hW _ (STACK_MEM_HI - 40 + 24) _ ⟨by decide, by decide⟩,
      hW _ (STACK_MEM_HI - 40 + 16) _ ⟨by decide, by decide⟩,
      hW _ (STACK_MEM_HI - 40 + 8) _ ⟨by decide, by decide⟩,
      show (STACK_MEM_HI - 40 + 0 : Ptr) = STACK_MEM_HI - 40 from by decide,
      SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 40) _, hSlot]
  · intro a ha
    have hOut (u : SvmState) (p v : UInt64) (hHi : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
        (u.writeU64 p v).mem a = u.mem a :=
      mem_writeU64_outside_span u p a v (by
        have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        omega) fun hin => by
        unfold inSpan at hin
        have : (8 : UInt64).toNat = 8 := rfl
        omega
    rw [hOut _ (STACK_MEM_HI - 40 + 32) _ (by decide),
      hOut _ (STACK_MEM_HI - 40 + 24) _ (by decide),
      hOut _ (STACK_MEM_HI - 40 + 16) _ (by decide),
      hOut _ (STACK_MEM_HI - 40 + 8) _ (by decide),
      hOut _ (STACK_MEM_HI - 40) _ (by decide)]

private theorem rd64_wr64_ne {u : SvmState} (p q v : UInt64)
    (h : p.toNat + 8 ≤ q.toNat ∨ q.toNat + 8 ≤ p.toNat)
    (hp : p.toNat + 8 ≤ 2 ^ 64) (hq : q.toNat + 8 ≤ 2 ^ 64) :
    (u.writeU64 p v).readU64 q = u.readU64 q :=
  readU64_eq_of_memEqRange hq fun y hy =>
    mem_writeU64_outside_span u p y v hp fun hin => by
      unfold inSpan at hy hin
      have : (8 : UInt64).toNat = 8 := rfl
      omega

private theorem s2_stack7_reads (u : SvmState) :
    let w := (((((((u.writeU64 (STACK_MEM_HI - 96 + 0) (s2A 3)).writeU64
      (STACK_MEM_HI - 96 + 8) (s2A 4)).writeU64 (STACK_MEM_HI - 96 + 16) (s2A 2)).writeU64
      (STACK_MEM_HI - 96 + 24) (s2A 5)).writeU64 (STACK_MEM_HI - 96 + 32) (s2A 6)).writeU64
      (STACK_MEM_HI - 96 + 40) (s2A 7)).writeU64 (STACK_MEM_HI - 96 + 48) (s2A 8))
    w.readU64 (STACK_MEM_HI - 96 + 0) = s2A 3 ∧ w.readU64 (STACK_MEM_HI - 96 + 8) = s2A 4 ∧
    w.readU64 (STACK_MEM_HI - 96 + 16) = s2A 2 ∧ w.readU64 (STACK_MEM_HI - 96 + 24) = s2A 5 ∧
    w.readU64 (STACK_MEM_HI - 96 + 32) = s2A 6 ∧ w.readU64 (STACK_MEM_HI - 96 + 40) = s2A 7 ∧
    w.readU64 (STACK_MEM_HI - 96 + 48) = s2A 8 ∧
    ∀ a, ACC_MEM_LO.toNat ≤ a.toNat → w.mem a = u.mem a := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rd64_wr64_ne (STACK_MEM_HI - 96 + 48) (STACK_MEM_HI - 96 + 0) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 40) (STACK_MEM_HI - 96 + 0) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 32) (STACK_MEM_HI - 96 + 0) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 24) (STACK_MEM_HI - 96 + 0) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 16) (STACK_MEM_HI - 96 + 0) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 8) (STACK_MEM_HI - 96 + 0) _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 96 + 0) _
  · rw [rd64_wr64_ne (STACK_MEM_HI - 96 + 48) (STACK_MEM_HI - 96 + 8) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 40) (STACK_MEM_HI - 96 + 8) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 32) (STACK_MEM_HI - 96 + 8) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 24) (STACK_MEM_HI - 96 + 8) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 16) (STACK_MEM_HI - 96 + 8) _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 96 + 8) _
  · rw [rd64_wr64_ne (STACK_MEM_HI - 96 + 48) (STACK_MEM_HI - 96 + 16) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 40) (STACK_MEM_HI - 96 + 16) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 32) (STACK_MEM_HI - 96 + 16) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 24) (STACK_MEM_HI - 96 + 16) _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 96 + 16) _
  · rw [rd64_wr64_ne (STACK_MEM_HI - 96 + 48) (STACK_MEM_HI - 96 + 24) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 40) (STACK_MEM_HI - 96 + 24) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 32) (STACK_MEM_HI - 96 + 24) _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 96 + 24) _
  · rw [rd64_wr64_ne (STACK_MEM_HI - 96 + 48) (STACK_MEM_HI - 96 + 32) _ (by decide) (by decide) (by decide),
        rd64_wr64_ne (STACK_MEM_HI - 96 + 40) (STACK_MEM_HI - 96 + 32) _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 96 + 32) _
  · rw [rd64_wr64_ne (STACK_MEM_HI - 96 + 48) (STACK_MEM_HI - 96 + 40) _ (by decide) (by decide) (by decide)]
    exact SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 96 + 40) _
  · exact SvmState.readU64_writeU64_same _ (STACK_MEM_HI - 96 + 48) _
  · intro a hAcc
    have hOutS (s : SvmState) (p v : UInt64) (hHi : p.toNat + 8 ≤ STACK_MEM_HI.toNat) :
        (s.writeU64 p v).mem a = s.mem a :=
      mem_writeU64_outside_span s p a v (by
        have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
        omega) fun hin => by
        unfold inSpan at hin
        have : (8 : UInt64).toNat = 8 := rfl
        have : STACK_MEM_HI.toNat < ACC_MEM_LO.toNat := by decide
        omega
    rw [hOutS _ (STACK_MEM_HI - 96 + 48) _ (by decide), hOutS _ (STACK_MEM_HI - 96 + 40) _ (by decide),
      hOutS _ (STACK_MEM_HI - 96 + 32) _ (by decide), hOutS _ (STACK_MEM_HI - 96 + 24) _ (by decide),
      hOutS _ (STACK_MEM_HI - 96 + 16) _ (by decide), hOutS _ (STACK_MEM_HI - 96 + 8) _ (by decide),
      hOutS _ (STACK_MEM_HI - 96 + 0) _ (by decide)]

private theorem s2_stack7_exec (u : SvmState) (hu : u.stackSp = STACK_MEM_HI - 40) :
    (stackAlloc 56 >>= fun accs7 =>
      storeU64 accs7 0 (s2A 3) >>= fun _ => storeU64 accs7 8 (s2A 4) >>= fun _ =>
      storeU64 accs7 16 (s2A 2) >>= fun _ => storeU64 accs7 24 (s2A 5) >>= fun _ =>
      storeU64 accs7 32 (s2A 6) >>= fun _ => storeU64 accs7 40 (s2A 7) >>= fun _ =>
      storeU64 accs7 48 (s2A 8) >>= fun _ => pure accs7) u =
    .ok (STACK_MEM_HI - 96)
      ((((((({ u with stackSp := STACK_MEM_HI - 96 }.writeU64 (STACK_MEM_HI - 96 + 0) (s2A 3)).writeU64
        (STACK_MEM_HI - 96 + 8) (s2A 4)).writeU64 (STACK_MEM_HI - 96 + 16) (s2A 2)).writeU64
        (STACK_MEM_HI - 96 + 24) (s2A 5)).writeU64 (STACK_MEM_HI - 96 + 32) (s2A 6)).writeU64
        (STACK_MEM_HI - 96 + 40) (s2A 7)).writeU64 (STACK_MEM_HI - 96 + 48) (s2A 8)) := by
  simp only [Bind.bind, SolanaM.bind, stackAlloc, rawStackAlloc, hu, storeU64, Pure.pure,
    SolanaM.pure]
  rfl

theorem s2_depWrites_ok {s1 : SvmState} (hFr : SymFrame (fun _ => False) s2Fast s1)
    (hSp : s1.stackSp = STACK_MEM_HI) (hSlot : s1.slot = 2900) :
    ∃ sW, depWrites s2Accs 1000 4000 s1 = .ok (STACK_MEM_HI - 96) sW ∧
      sW.stackSp = STACK_MEM_HI - 96 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 0) = s2A 3 ∧ sW.readU64 (STACK_MEM_HI - 96 + 8) = s2A 4 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 16) = s2A 2 ∧ sW.readU64 (STACK_MEM_HI - 96 + 24) = s2A 5 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 32) = s2A 6 ∧ sW.readU64 (STACK_MEM_HI - 96 + 40) = s2A 7 ∧
      sW.readU64 (STACK_MEM_HI - 96 + 48) = s2A 8 ∧
      (∀ a, ACC_MEM_LO.toNat ≤ a.toNat → sW.mem a = s2FlatMem a) ∧
      sW.cpiBaselineMem = s1.cpiBaselineMem ∧ sW.txDataAllocated = s1.txDataAllocated ∧
      sW.cpiHandler = s1.cpiHandler ∧ sW.linkedCalleeProgs = s1.linkedCalleeProgs ∧
      sW.callerProgramId = s1.callerProgramId ∧ sW.callerSlotPrivileges = s1.callerSlotPrivileges := by
  have hShMin : s2Fast.readU64 (dataPtr (s2A 1) + InsRecOff.shares) = 1000 ∧
      s2Fast.readU64 (dataPtr (s2A 1) + InsRecOff.minShares) = 1000 := by decide +kernel
  have hSh : s1.readU64 (dataPtr (s2A 1) + InsRecOff.shares) = 1000 :=
    (s1_rdU64_ge hFr _ (by decide) (by decide)).trans hShMin.1
  have hMin : s1.readU64 (dataPtr (s2A 1) + InsRecOff.minShares) = 1000 :=
    (s1_rdU64_ge hFr _ (by decide) (by decide)).trans hShMin.2
  obtain ⟨sC, hClk, hSpC, hMemC, hBl, hTx, hH, hLk, hPid, hPrv⟩ := s2_getClock_ok hSp hSlot
  unfold depWrites
  have hAdd : checkedAdd64 1000 1000 s1 = .ok 2000 s1 := by
    unfold checkedAdd64
    simp only [Bind.bind, SolanaM.bind, SolanaM.require,
      show decide ((1000 : UInt64) + 1000 ≥ 1000) = true from by decide, ↓reduceIte,
      Pure.pure, SolanaM.pure]
    rfl
  change ∃ sW, (loadU64 (dataPtr (s2A 1)) InsRecOff.shares >>= fun oldRecSh =>
    loadU64 (dataPtr (s2A 1)) InsRecOff.minShares >>= fun oldMin =>
    checkedAdd64 oldRecSh 1000 >>= fun newRecSh =>
    InsuranceModule.getClockSlot >>= fun curSlot =>
    let curBucket := (curSlot >>> 4) &&& 0xFFFFFFFF
    storeU64 (dataPtr (s2A 0)) InsPoolOff.totalShares 4000 >>= fun _ =>
    storeU64 (dataPtr (s2A 1)) InsRecOff.shares newRecSh >>= fun _ =>
    storeU32 (dataPtr (s2A 1)) InsRecOff.lastDepositBucket curBucket.toUInt32 >>= fun _ =>
    storeU64 (dataPtr (s2A 1)) InsRecOff.lastDepositSlot curSlot >>= fun _ =>
    storeU64 (dataPtr (s2A 1)) InsRecOff.startSlot curSlot >>= fun _ =>
    let newMin := if oldRecSh == 0 then newRecSh else if oldMin <= newRecSh then oldMin else newRecSh
    storeU64 (dataPtr (s2A 1)) InsRecOff.minShares newMin >>= fun _ =>
    stackAlloc 56 >>= fun accs7 =>
    storeU64 accs7 0 (s2A 3) >>= fun _ => storeU64 accs7 8 (s2A 4) >>= fun _ =>
    storeU64 accs7 16 (s2A 2) >>= fun _ => storeU64 accs7 24 (s2A 5) >>= fun _ =>
    storeU64 accs7 32 (s2A 6) >>= fun _ => storeU64 accs7 40 (s2A 7) >>= fun _ =>
    storeU64 accs7 48 (s2A 8) >>= fun _ => pure accs7) s1 = .ok (STACK_MEM_HI - 96) sW ∧ _
  have hLd {β : Type} (p off : Ptr) (f : UInt64 → SolanaM β) (st : SvmState) :
      (loadU64 p off >>= f) st = f (st.readU64 (p + off)) st := rfl
  have hSt64 {β : Type} (p off v : UInt64) (f : Unit → SolanaM β) (st : SvmState) :
      (storeU64 p off v >>= f) st = f () (st.writeU64 (p + off) v) := rfl
  have hSt32 {β : Type} (p off : UInt64) (v : UInt32) (f : Unit → SolanaM β) (st : SvmState) :
      (storeU32 p off v >>= f) st = f () (st.writeU32 (p + off) v) := rfl
  have hBind {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (st st' : SvmState) (v : α)
      (hm : m st = .ok v st') : (m >>= f) st = f v st' := by
    simp only [Bind.bind, SolanaM.bind, hm]
  rw [hLd, hSh, hLd, hMin, hBind _ _ _ _ _ hAdd, hBind _ _ _ _ _ hClk,
    hSt64, hSt64, hSt32, hSt64, hSt64]
  simp only [show ((1000 : UInt64) == 0) = false from rfl,
    show ((1000 : UInt64) <= 2000) = true from by decide, Bool.false_eq_true, ↓reduceIte]
  rw [hSt64]
  rw [s2_stack7_exec _ (by exact hSpC)]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, hM⟩ := s2_stack7_reads _
  refine ⟨_, rfl, rfl, h0, h1, h2, h3, h4, h5, h6, fun a hAcc => ?_, hBl, hTx, hH, hLk, hPid, hPrv⟩
  exact (hM a hAcc).trans (s2_acc6_mem_eq sC (fun x hx => (hMemC x hx).trans (s1_mem_ge_stack hFr x hx)) a hAcc)

end Percolator.Verify.TypedInsResolvedExitWitnessDepStage

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedInsResolvedExitWitnessDepStage."
