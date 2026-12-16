import Percolator.Verify.AbstractVaultLinkedDepositCpi
import Percolator.Verify.AbstractVaultWithdrawFullF
import LeanSVM.Verify.Hygiene

/-!
Staged PDA-signed `PercolatorVault` Op 3 CPI, backward from a successful run (Issue #176).

`withdraw_cpi_linked_spec` reads a successful `cpiVaultTransfer7 .. WithdrawCollateral` with the PDA signer and
zero trailing market accounts from a state whose seven-account table holds `dex .. tp`: it exposes the syscall
state `u` after the scratch buffer and the PDA seed block are staged, the `CpiInvokeSpec` wire at `u`, the
successful `sysInvokeSignedC` ending in the final state, and the configuration fields at `u`. It is the Op 3
counterpart of `AbstractVaultLinkedDepositCpi.deposit_cpi_linked_spec`.
-/
namespace Percolator.Verify.AbstractVaultLinkedWithdrawCpi

open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)
open Percolator.PercolatorVault Percolator.Verify.AbstractVaultDeposit
open Percolator.Verify.AbstractAuthenticLinkedStage Percolator.Verify.AbstractExactVaultSpecFrame
open Percolator.Verify.AbstractVaultWithdrawCpi Percolator.Verify.AbstractVaultWithdrawFull

/-- **Staged vault withdraw CPI**: the wire and the syscall of a successful PDA-signed 7-account
    `cpiVaultTransfer7 .. WithdrawCollateral`. -/
theorem withdraw_cpi_linked_spec {s t : SvmState} {pp dex pfl pda token mint vault tp : AccountView}
    {accs vk : Ptr} {ts : AccountView} {amount : UInt64} {bump : UInt8}
    (room : StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, pda, token, mint, vault, tp], inAccMem a 88)
    (t0 : s.readU64 (accs + 0) = dex) (t1 : s.readU64 (accs + 8) = pfl) (t2 : s.readU64 (accs + 16) = pda)
    (t3 : s.readU64 (accs + 24) = token) (t4 : s.readU64 (accs + 32) = mint)
    (t5 : s.readU64 (accs + 40) = vault) (t6 : s.readU64 (accs + 48) = tp)
    (run : cpiVaultTransfer7 pp accs IxOp.withdrawCollateral amount vk bump 1 ts 0 s = .ok () t) :
    let L := vtLayout (s.stackSp - 1208) dex pfl pda token mint vault tp
    ∃ u, CpiInvokeSpec s u L.call pp ⟨s.stackSp - 1208 + 1120, 9⟩ L.entries L.views ∧
      sysInvokeSignedC L.call.ixPtr L.call.infosPtr L.call.infosLen L.call.seedsPtr L.call.seedsLen u = .ok 0 t ∧
      u.txDataAllocated = s.txDataAllocated ∧ u.linkedCalleeProgs = s.linkedCalleeProgs ∧
      u.mem (L.call.inv u).dataPtr = IxOp.withdrawCollateral ∧
      memReadU64 u.mem ((L.call.inv u).dataPtr + 1) = amount := by
  intro L
  rw [body_shape, t0, t1, t2, t3, t4, t5, t6] at run
  let buf := s.stackSp - 1208
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  obtain ⟨alloc, _, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl room nz (rfl : _ = buf)
  obtain ⟨s2, sM, sI, sX, op, metas, infos, hdr, -, scX, cfgX, metasR, infosR, hdrR, bytesR, -⟩ :=
    marshal_stage (percProg := pp) (op := IxOp.withdrawCollateral) (amount := amount) bg mems
  have bn := buf1208_nat bg
  have sb : (buf + 1136).toNat = buf.toNat + 1136 := buf1208_off bg 1136 (by decide)
  have hLim : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have hi := room.2
  obtain ⟨sS, hS, cfgS, trS, prS, spS, hdS, cpS, txS, slS, -, fr⟩ := seeds_run (buf + 1136) vk bump sX (by omega)
  have scS : CpiScratchFrame buf s.stackSp s sS :=
    ⟨spS.trans scX.sp, hdS.trans scX.handler, cpS.trans scX.caller, txS.trans scX.txAlloc,
      slS.trans scX.slot, trS.trans scX.trace, prS.trans scX.privileges, fun x hx =>
      (fr x (by
        unfold inSpanNat
        have : (72 : UInt64).toNat = 72 := rfl
        omega)).trans (scX.outside x hx)⟩
  have b40 : (buf + 40).toNat = buf.toNat + 40 := buf1208_off bg 40 (by decide)
  have b280 : (buf + 280).toNat = buf.toNat + 280 := buf1208_off bg 280 (by decide)
  have eL1 : (vtEntries dex pfl pda token mint vault tp).length = 7 := rfl
  have eL2 : [dex, pfl, pda, token, mint, vault, tp].length = 7 := rfl
  have metasS := metasR.preserve (W := inSpanNat (buf + 1136) 72) fr fun x hx => by
    dsimp only [vtLayout] at hx
    unfold inSpanNat at hx ⊢
    omega
  have infosS := infosR.preserve (W := inSpanNat (buf + 1136) 72) fr fun x hx => by
    dsimp only [vtLayout] at hx
    unfold inSpanNat at hx ⊢
    omega
  have hdrS := hdrR.preserve (W := inSpanNat (buf + 1136) 72) fr fun x hx => by
    unfold inSpanNat at hx ⊢
    svm_frame_arith
  have hlen9 : ([IxOp.withdrawCollateral] ++ u64ToLeBytes amount).length = 9 := by simp [u64ToLeBytes]
  have bytesS := bytesR.preserveSpan bg (k2 := 1136) (w2 := 72) (by decide) (by decide) hlen9 (by decide) fr
  have wire := CpiInvokeSpec.of_slices (ix := ⟨buf + 1120, 9⟩)
    (L := vtLayout buf dex pfl pda token mint vault tp) scS metasS infosS hdrS
  simp only [vtLayout, vtEntries, writeMetasList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff] at metas
  simp only [vtLayout, writeInfosList, u64_add_assoc, UInt64.reduceAdd, bind_ok_iff, pure_ok_iff] at infos
  obtain ⟨⟨⟩, a1, m1, ⟨⟩, a2, m2, ⟨⟩, a3, m3, ⟨⟩, a4, m4, ⟨⟩, a5, m5, ⟨⟩, a6, m6, ⟨⟩, a7, m7, -, rfl⟩ := metas
  obtain ⟨⟨⟩, b1, i1, ⟨⟩, b2, i2, ⟨⟩, b3, i3, ⟨⟩, b4, i4, ⟨⟩, b5, i5, ⟨⟩, b6, i6, ⟨⟩, b7, i7, -, rfl⟩ := infos
  unfold vtTail at run
  obtain ⟨_, s1, o1, o2⟩ := (bind_ok_iff ..).mp op
  rw [bind_at alloc, bind_at o1, bind_at o2] at run
  simp only [u64_add_assoc, UInt64.reduceAdd] at run
  rw [bind_at m1, bind_at m2, bind_at m3, bind_at m4, bind_at m5, bind_at m6, bind_at m7, bind_at i1, bind_at i2,
    bind_at i3, bind_at i4, bind_at i5, bind_at i6, bind_at i7, bind_at hdr, bind_at hS] at run
  have step : CpiStep L.call 0 sS t := cpi_require_rc0_elim (err := id) run
  obtain ⟨hOp, hAmt⟩ := bytesReady_op_amt bytesS
  have hDp : (L.call.inv sS).dataPtr = buf + 1120 := wire.dataPtr
  refine ⟨sS, wire, step, scS.txAlloc, cfgS.2.2.trans cfgX.2.2, ?_, ?_⟩
  · rw [hDp]
    exact hOp
  · rw [hDp]
    exact hAmt

#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultLinkedWithdrawCpi."
end Percolator.Verify.AbstractVaultLinkedWithdrawCpi
