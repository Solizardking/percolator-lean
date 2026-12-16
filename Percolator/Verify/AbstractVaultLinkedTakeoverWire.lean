import Percolator.Verify.AbstractVaultLinkedTakeoverSlots
import Percolator.Verify.AbstractVaultLinkedTakeoverCpiCfg
import Percolator.Verify.AbstractLinkedCpiListSlotAccs
import LeanSVM.Verify.Hygiene

/-!
The liquidation CPI of `PercolatorVault` Op 4 in list-generic form (Issue #176).

`takeover_liq_wire` reads a successful `handleVaultTakeoverLiquidate` run on the linked entry state
`serializeLinkedCoreTx coreId c metas sg ix vaultId hCpi` up to the first syscall. All `13 + n` outer slots
are non-duplicate, the pre-CPI state `s0` agrees with the entry state above the stack, and the syscall state `u` carries
the wire of the Core `Liquidate` CPI over the account list `slotAccs c metas sg (liqIdx n)`: outer slots
`2 .. 10` with flags (W, W, W, W, R, W, R, W, signer) followed by the `n` trailing read-only market slots.
The allocation counter and the linked-callee list at `u` are the entry ones. The rest of the run (fee
check, optional sweep, counter writes) is returned for the following stages. Any number of trailing markets.
-/
namespace Percolator.Verify.AbstractVaultLinkedTakeoverWire

open LeanSVM LeanSVM.Verify LeanSVM.CPI LeanSVM.Verify.CpiInvokeAuto Percolator Percolator.PercolatorVault
open Percolator.Verify.AbstractAuthenticCoreReplayPrims Percolator.Verify.AbstractShareLedgerVaultTakeover
open Percolator.Verify.AbstractLinkedCpiListSpec Percolator.Verify.AbstractLinkedCpiListSkel
open Percolator.Verify.AbstractLinkedCpiListSlotAccs Percolator.Verify.AbstractLinkedTraceHead
open Percolator.Verify.AbstractVaultLinkedTakeoverPhases Percolator.Verify.AbstractVaultLinkedTakeoverSlots
open Percolator.Verify.AbstractVaultLinkedTakeoverCpiCfg Percolator.Verify.AbstractShareLedgerVaultTakeoverCommit

/-- Outer slots of the Core `Liquidate` CPI: `2 .. 10`, then `n` trailing read-only markets from slot 13. -/
def liqIdx (n : Nat) : List (Nat × Bool × Bool) :=
  [(2, true, false), (3, true, false), (4, true, false), (5, true, false), (6, false, false),
    (7, true, false), (8, false, false), (9, true, false), (10, false, true)] ++
  (List.range' 13 n).map fun j => (j, false, false)

theorem takeover_liq_wire {coreId vaultId : Pubkey} {c : Chain} {metas : List TxAccMeta} {sg : List Pubkey}
    {ix : ByteArray} {hCpi : VerifyCpiHandler} {post : SvmState} (bounds : AgaveTxBounds c metas sg ix)
    (hRun : handleVaultTakeoverLiquidate ACC_MEM_LO
      (serializeLinkedCoreTx coreId c metas sg ix vaultId hCpi) = .ok () post) :
    let s := serializeLinkedCoreTx coreId c metas sg ix vaultId hCpi
    let specs := txAccSpecs c metas sg
    ∃ (n : Nat) (mid gap preFee preRaw vk accs qty count : Ptr) (trail : AccountView) (bump : UInt8)
      (postFee : UInt64) (s0 s1 s2 s3 u : SvmState) (call : CpiCallArgs) (dp : Ptr),
      13 + n = metas.length ∧
      (∀ j (hj : j < metas.length), (specs[j]'(txAccSpecs_length c metas sg ▸ hj)).isDup = false) ∧
      (∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = s.mem x) ∧ s0.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      s0.callerSlotPrivileges = s.callerSlotPrivileges ∧
      CpiInvokeSpec s0 u call (accPtr ACC_MEM_LO specs 11) ⟨dp, 10⟩
        (entriesOf (slotAccs c metas sg (liqIdx n))) (viewsOf (slotAccs c metas sg (liqIdx n))) ∧
      u.mem dp = IxOp.liquidate ∧ u.cpiHandler = hCpi ∧ u.txDataAllocated = 0 ∧
      STACK_MEM_HI.toNat - 2200 ≤ u.stackSp.toNat ∧ u.stackSp.toNat ≤ STACK_MEM_HI.toNat ∧
      u.linkedCalleeProgs = [pubkeyToBytes coreId] ∧
      sysInvokeSignedC call.ixPtr call.infosPtr call.infosLen call.seedsPtr call.seedsLen u = .ok 0 s1 ∧
      cpiTakeoverLiquidateSigned (accPtr ACC_MEM_LO specs 11) accs qty vk bump trail count s0 = .ok () s1 ∧
      pvCheckTakeoverFee (accPtr ACC_MEM_LO specs 5) (AccountView.dataPtr (accPtr ACC_MEM_LO specs 4)) mid gap preFee
        preRaw s1 =
        .ok postFee s2 ∧
      ((postFee > preFee ∧ ∃ accs7 u2,
        takeoverSweepAccounts (accPtr ACC_MEM_LO specs 2) (accPtr ACC_MEM_LO specs 9) (accPtr ACC_MEM_LO specs 10)
          (accPtr ACC_MEM_LO specs 5) (accPtr ACC_MEM_LO specs 6) (accPtr ACC_MEM_LO specs 7)
          (accPtr ACC_MEM_LO specs 8) s2 = .ok accs7 u2 ∧
        cpiVaultTransfer7 (accPtr ACC_MEM_LO specs 11) accs7 IxOp.depositCollateral (postFee - preFee) vk bump
          1 0 0 u2 = .ok () s3) ∨ (¬ postFee > preFee ∧ s3 = s2)) ∧
      finishBody (accPtr ACC_MEM_LO specs 0) (accPtr ACC_MEM_LO specs 9) preFee postFee s3 = .ok () post := by
  intro s specs
  have hSL : specs.length = metas.length := txAccSpecs_length c metas sg
  have hv : ValidSerializedInput s ACC_MEM_LO specs (UInt64.ofNat ix.size) :=
    serializeLinkedCoreTx_valid_input_of_bounds coreId c metas sg ix vaultId hCpi bounds
  have hSp : s.stackSp.toNat = STACK_MEM_HI.toNat := rfl
  have ample : 100000 ≤ STACK_MEM_HI.toNat := by decide
  obtain ⟨vault, pfl, perc, fee, victim, trail, accs, qty, vk, count, mid, gap, preFee, preRaw, bump, postFee,
    s0, s1, s2, s3, entry, countEq, prefixStack, trailing, pointers, prep, ⟨hH0, hL0, hA0, hP0⟩, liquidate,
    feeRun, sweep, finish⟩ := takeover_phases_cfg (by omega) (Nat.le_of_eq hSp) hRun
  obtain ⟨enough, countLen, fixed, nd13⟩ := takeover_slots hv entry
  have fixed' : [vault, entry.amm, entry.dex, entry.market, victim, fee, entry.mint, entry.dexVault,
      entry.token, pfl, entry.auth, perc, entry.feed] =
    [accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2, accPtr ACC_MEM_LO specs 3,
      accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5, accPtr ACC_MEM_LO specs 6, accPtr ACC_MEM_LO specs 7,
      accPtr ACC_MEM_LO specs 8, accPtr ACC_MEM_LO specs 9, accPtr ACC_MEM_LO specs 10,
      accPtr ACC_MEM_LO specs 11, accPtr ACC_MEM_LO specs 12] := fixed
  simp only [List.cons.injEq, and_true] at fixed'
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := fixed'
  have fields := pointers
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at fields
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8⟩ := fields
  rw [e2] at f0
  rw [e3] at f1
  rw [e4] at f2
  rw [e5] at f3
  rw [e6] at f4
  rw [e7] at f5
  rw [e8] at f6
  rw [e9] at f7
  rw [e10] at f8
  have low0 := prefixStack.1
  have high0 := prefixStack.2
  have room0 : 1929 ≤ s0.stackSp.toNat := by omega
  have hi0 : s0.stackSp.toNat ≤ STACK_MEM_HI.toNat := by omega
  have win (j : Nat) (hj : j < 13) : AccWindow (accPtr ACC_MEM_LO specs j) :=
    slot_window hv (by omega) (nd13 j (by omega) hj)
  have windows : ∀ k ∈ ([0, 8, 16, 24, 32, 40, 48, 56, 64] : List UInt64),
      AccWindow (s0.readU64 (accs + k)) := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f0 ▸ win 2 (by decide)
    · exact f1 ▸ win 3 (by decide)
    · exact f2 ▸ win 4 (by decide)
    · exact f3 ▸ win 5 (by decide)
    · exact f4 ▸ win 6 (by decide)
    · exact f5 ▸ win 7 (by decide)
    · exact f6 ▸ win 8 (by decide)
    · exact f7 ▸ win 9 (by decide)
    · exact f8 ▸ win 10 (by decide)
  have countNat : count.toNat = specs.length - 13 := by
    rw [countEq, u64_sub_toNat_noWrap (UInt64.le_iff_toNat_le.mp entry.enough.1), countLen]
    rfl
  have countFit : 13 + count.toNat ≤ specs.length := by omega
  have trailEq : 0 < count → trail = accPtr ACC_MEM_LO specs 13 := by
    intro positive
    rcases trailing with ⟨_, cursor⟩ | ⟨zero, _⟩
    · have hpos : 0 < count.toNat := UInt64.lt_iff_toNat_lt.mp positive
      have current := takeover_cursor_stack prep (win 12 (by decide)) (hv.nextCursor_at (k := 12) (by omega))
      rw [e12, current] at cursor
      exact (SvmStep.ok.inj cursor).1.symm
    · exact False.elim (zero positive)
  have checked := takeover_liquidate_trail_checked hv prep 13 countFit trailEq room0 hi0 windows liquidate
  have ndAll : ∀ j (hj : j < metas.length), (specs[j]'(hSL ▸ hj)).isDup = false := by
    intro j hj
    by_cases h13 : j < 13
    · exact nd13 j (hSL ▸ hj) h13
    · exact checked.2 j (by omega) (by omega)
  have trailLength : ((List.range' 13 count.toNat).map (accPtr ACC_MEM_LO specs)).length = count.toNat := by
    simp
  have path : TakeoverTrailPath s0 trail ((List.range' 13 count.toNat).map (accPtr ACC_MEM_LO specs)) := by
    by_cases positive : 0 < count
    · rw [trailEq positive]
      exact takeover_trail_path_stack prep (trail_path hv count.toNat 13 countFit
        fun j hj h1 h2 => checked.2 j h1 h2)
    · have zero : count.toNat = 0 := by
        have le := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp positive)
        change count.toNat ≤ 0 at le
        omega
      rw [zero]
      exact .nil _
  obtain ⟨buf, u, wire, ok, scF, payOp, bufN⟩ :=
    takeover_liquidate_payload_wire room0 hi0 windows checked.1 trailLength path liquidate
  have hAbove : ∀ x : Ptr, STACK_MEM_HI.toNat ≤ x.toNat → s0.mem x = s.mem x := fun x hx =>
    prep x (fun h => h.elim (fun lt => Nat.not_lt_of_ge hx lt) False.elim)
  have hSys : sysInvokeSignedC buf (buf + 440) (9 + count) (buf + 1856 + 56) 1 u = .ok 0 s1 := ok.run
  obtain ⟨hUA, hUL⟩ := sys_state_cfg (th_cpiTakeoverLiquidateSigned _ _ _ _ _ _ _) liquidate wire.trace hSys
  have wire' : CpiInvokeSpec s0 u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ (accPtr ACC_MEM_LO specs 11)
      ⟨buf + 1840, 10⟩
      ([(s0.readU64 (accs + 0), 1, 0), (s0.readU64 (accs + 8), 1, 0), (s0.readU64 (accs + 16), 1, 0),
        (s0.readU64 (accs + 24), 1, 0), (s0.readU64 (accs + 32), 0, 0), (s0.readU64 (accs + 40), 1, 0),
        (s0.readU64 (accs + 48), 0, 0), (s0.readU64 (accs + 56), 1, 0), (s0.readU64 (accs + 64), 0, 1)] ++
        ((List.range' 13 count.toNat).map (accPtr ACC_MEM_LO specs)).map (fun a => (a, 0, 0)))
      ([0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s0.readU64 (accs + k)) ++
        (List.range' 13 count.toNat).map (accPtr ACC_MEM_LO specs)) := e11 ▸ wire
  have hEnt : entriesOf (slotAccs c metas sg (liqIdx count.toNat)) =
      [(s0.readU64 (accs + 0), 1, 0), (s0.readU64 (accs + 8), 1, 0), (s0.readU64 (accs + 16), 1, 0),
        (s0.readU64 (accs + 24), 1, 0), (s0.readU64 (accs + 32), 0, 0), (s0.readU64 (accs + 40), 1, 0),
        (s0.readU64 (accs + 48), 0, 0), (s0.readU64 (accs + 56), 1, 0), (s0.readU64 (accs + 64), 0, 1)] ++
        ((List.range' 13 count.toNat).map (accPtr ACC_MEM_LO specs)).map (fun a => (a, 0, 0)) := by
    rw [f0, f1, f2, f3, f4, f5, f6, f7, f8]
    simp [entriesOf, slotAccs, slotAcc, liqIdx, List.map_map, Function.comp_def, specs]
  have hVw : viewsOf (slotAccs c metas sg (liqIdx count.toNat)) =
      [0, 8, 16, 24, 32, 40, 48, 56, 64].map (fun k => s0.readU64 (accs + k)) ++
        (List.range' 13 count.toNat).map (accPtr ACC_MEM_LO specs) := by
    simp only [List.map_cons, List.map_nil]
    rw [f0, f1, f2, f3, f4, f5, f6, f7, f8]
    simp [viewsOf, slotAccs, slotAcc, liqIdx, List.map_map, Function.comp_def, specs]
  have wire2 : CpiInvokeSpec s0 u ⟨buf, buf + 440, 9 + count, buf + 1856 + 56, 1⟩ (accPtr ACC_MEM_LO specs 11)
      ⟨buf + 1840, 10⟩ (entriesOf (slotAccs c metas sg (liqIdx count.toNat)))
      (viewsOf (slotAccs c metas sg (liqIdx count.toNat))) := by
    rw [hEnt, hVw]
    exact wire'
  refine ⟨count.toNat, mid, gap, preFee, preRaw, vk, accs, qty, count, trail, bump, postFee, s0, s1, s2, s3, u,
    _, buf + 1840, by omega, ndAll, hAbove, hi0, hP0, wire2, payOp,
    wire.handler.trans hH0, hUA.trans hA0, by rw [scF.sp]
                                              omega, by rw [scF.sp]
                                                        omega, hUL.trans hL0, hSys, e11 ▸ liquidate, ?_, ?_, ?_⟩
  · rw [← e5, ← e4]
    exact feeRun
  · rw [← e2, ← e9, ← e10, ← e5, ← e6, ← e7, ← e8, ← e11]
    exact sweep
  · rw [← e0, ← e9]
    exact finish

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedTakeoverWire."
end Percolator.Verify.AbstractVaultLinkedTakeoverWire
