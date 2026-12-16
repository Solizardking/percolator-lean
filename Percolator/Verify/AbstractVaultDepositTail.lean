import Percolator.Verify.AbstractVaultDepositPrefix
import Percolator.Verify.AbstractExactVaultSpecCpi
open LeanSVM LeanSVM.Verify LeanSVM.Verify.SymExec LeanSVM.Verify.DoStep Percolator
open LeanSVM.Verify.CpiInvokeAuto
open LeanSVM.AccountView (dataPtr keyPtr ownerPtr nextCursor)
open Percolator.PercolatorVault
open Percolator.Verify.AbstractExactVaultSpecModel Percolator.Verify.AbstractExactVaultSpecFrame
open Percolator.Verify.AbstractExactVaultSpecAlgebra (deposit_pool_bounds)

/-! Deposit transfer tail: staged seven-account CPI, supply and capital readback. -/

namespace Percolator.Verify.AbstractVaultDeposit

/-- The actual final transfer, including its account table allocation. -/
def depositTransferTail (percProg dex vaultPfl depositor depositorTok mint dexVault tokProg : AccountView)
    (amount : UInt64) : SolanaM Unit := do
  let accs7 ← stackAlloc 56
  storeU64 accs7 0 dex
  storeU64 accs7 8 vaultPfl
  storeU64 accs7 16 depositor
  storeU64 accs7 24 depositorTok
  storeU64 accs7 32 mint
  storeU64 accs7 40 dexVault
  storeU64 accs7 48 tokProg
  cpiVaultTransfer7 percProg accs7 IxOp.depositCollateral amount 0 0 0

section DepositCpiBridge
open LeanSVM.Verify.MathSpecs LeanSVM.CPI
open LeanSVM.Verify.WireAuto.CpiBufAuto (inAccMem)

def depositEntries (dex pfl owner token mint vault tp : AccountView) : List MetaEntry :=
  [(dex, 1, 0), (pfl, 1, 0), (owner, 0, 1), (token, 1, 0), (mint, 0, 0), (vault, 1, 0), (tp, 0, 0)]

def depositLayout (buf : Ptr) (dex pfl owner token mint vault tp : AccountView) : CpiBufLayout :=
  ⟨buf, buf + 40, buf + 280, depositEntries dex pfl owner token mint vault tp,
    [dex, pfl, owner, token, mint, vault, tp], 0, 0⟩

def depositCpiBody (pp dex pfl owner token mint vault tp : AccountView) (amount : UInt64) : SolanaM Unit := do
  let buf ← stackAlloc 1208
  (do
    storeU8 (buf + 1120) 0 IxOp.depositCollateral
    storeU64 (buf + 1120) 1 amount)
  writeMetasList (buf + 40) (depositEntries dex pfl owner token mint vault tp)
  writeInfosList (buf + 280) [dex, pfl, owner, token, mint, vault, tp]
  writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 1120) 9
  let rc ← sysInvokeSignedC buf (buf + 280) 7 0 0
  SolanaM.require (rc == 0) rc

theorem deposit_cpi_body_shape (pp : AccountView) (accs : Ptr) (amount : UInt64) (s : SvmState) :
    cpiVaultTransfer7 pp accs IxOp.depositCollateral amount 0 0 0 0 0 s =
      depositCpiBody pp (s.readU64 (accs + 0)) (s.readU64 (accs + 8)) (s.readU64 (accs + 16))
        (s.readU64 (accs + 24)) (s.readU64 (accs + 32)) (s.readU64 (accs + 40)) (s.readU64 (accs + 48)) amount s := by
  unfold cpiVaultTransfer7 depositCpiBody
  have load {α : Type} (p off : Ptr) (f : UInt64 → SolanaM α) (s : SvmState) :
      (loadU64 p off >>= f) s = f (s.readU64 (p + off)) s := rfl
  have req (f : Unit → SolanaM Unit) (s : SvmState) :
      (SolanaM.require ((0 : UInt64) ≤ MAX_LEGS) PErr.invalidParams >>= f) s = f () s := rfl
  rw [req, load, load, load, load, load, load, load]
  simp only [show ¬ ((0 : UInt64) > 0) from by decide,
    show ((0 : UInt8) != 0) = false from by decide, Bool.false_eq_true, ↓reduceIte,
    show (7 : UInt64) + 0 = 7 from rfl]
  simp only [depositEntries, writeMetasList, writeInfosList, bind_assoc, pure_bind,
    u64_add_assoc, UInt64.reduceAdd]

theorem deposit_fits {s : SvmState} {buf : Ptr} (bg : CpiScratchBudget s 1208 buf)
    (dex pfl owner token mint vault tp : AccountView) :
    (depositLayout buf dex pfl owner token mint vault tp).Fits buf s.stackSp := by
  have h1 : buf.toNat = s.stackSp.toNat - 1208 := bg.bNat
  have h2 : 1208 ≤ s.stackSp.toNat := bg.room.1
  have hi := bg.room.2
  have : STACK_MEM_HI.toNat < 2 ^ 64 := by decide
  have m40 : (buf + 40).toNat = buf.toNat + 40 := u64_add_toNat_noWrap (by
    change buf.toNat + 40 < 2 ^ 64
    omega)
  have m280 : (buf + 280).toNat = buf.toNat + 280 := u64_add_toNat_noWrap (by
    change buf.toNat + 280 < 2 ^ 64
    omega)
  refine ⟨⟨Nat.le_refl _, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hi, Or.inl ?_, Or.inl ?_, Or.inl ?_,
    by simp [depositLayout, depositEntries], by simp [depositLayout, depositEntries]⟩
  all_goals simp only [depositLayout, depositEntries, List.length_cons, List.length_nil, m40, m280]
  all_goals omega

/-- Successful unsigned seven-account CPI exposes its actual staged invocation and final writeback. -/
theorem deposit_body_spec {s t : SvmState} {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64}
    (room : StackRoom s 1208) (nz : (1208 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, vault, tp], inAccMem a 88)
    (run : depositCpiBody pp dex pfl owner token mint vault tp amount s = .ok () t) :
    let L := depositLayout (s.stackSp - 1208) dex pfl owner token mint vault tp
    ∃ u, CpiForwardSpec s u t L.call pp ⟨s.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧ CpiStaging.CfgKept s u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes amount := by
  intro L
  let buf := s.stackSp - 1208
  have bg : CpiScratchBudget s 1208 buf := CpiScratchBudget.of_room room nz
  obtain ⟨alloc, _, _⟩ := CpiScratchBudget.alloc_frame_eq (reserve := 1208) rfl room nz (rfl : _ = buf)
  obtain ⟨s2, sM, sI, u, op, metas, infos, hdr, wire, scratch, cfg, _, _, _, bytes, _⟩ :=
    CpiStaging.stageWord (L := L) (km := 40) (ki := 280) (kd := 1120) pp IxOp.depositCollateral
      amount bg (deposit_fits bg dex pfl owner token mint vault tp) mems rfl rfl rfl
      (by decide) (by simp [L, depositLayout, depositEntries]) (by simp [L, depositLayout]) (by decide)
  change writeMetasList (buf + 40) (depositEntries dex pfl owner token mint vault tp) s2 = .ok () sM at metas
  change writeInfosList (buf + 280) [dex, pfl, owner, token, mint, vault, tp] sM = .ok () sI at infos
  change writeInstruction buf pp.keyPtr (buf + 40) 7 (buf + 1120) 9 sI = .ok () u at hdr
  unfold depositCpiBody at run
  rw [bind_at alloc, bind_at op, bind_at metas, bind_at infos, bind_at hdr] at run
  have result := signedCall_of_run (show CpiStep L.call 0 u t from cpi_require_rc0_elim (err := id) run)
  have hSub : buf.toNat = s.stackSp.toNat - 1208 := u64_sub_toNat_noWrap room.1
  have hr := room.1
  refine ⟨u, ⟨wire, result, ?_, ?_, result.frame.slotEq.trans scratch.slot⟩, cfg,
    wire.bytes_of_ready_len bytes rfl⟩
  · intro x outside
    have above : s.stackSp.toNat ≤ x.toNat := Nat.le_of_not_gt fun h => outside (Or.inl h)
    exact (result.frame.mem x fun h => h.elim (fun h => by
      rw [scratch.sp] at h
      omega) (fun hw => outside (Or.inr hw))).trans (wire.above x above)
  · have hs := result.frame.stack
    unfold StackStep at hs ⊢
    rw [scratch.sp] at hs
    omega

/-- The compiled transfer tail, including its stack table, supplies the actual committed-call interface. -/
theorem deposit_tail_spec {s t : SvmState} {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64}
    (room : StackRoom s 1264) (nz : (1264 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, vault, tp], inAccMem a 88)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) : ∃ table u,
      SymFrame (fun _ => False) s table ∧ StackStep s table 56 ∧
      SplTransport.TailMeta s table ∧ CpiStaging.CfgKept s table ∧
      let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      CpiStaging.CfgKept table u ∧
      memReadBytes u.mem (L.call.inv u).dataPtr 9 = [IxOp.depositCollateral] ++ u64ToLeBytes amount := by
  unfold depositTransferTail at run
  svm_symexec run
  have t0 : s₈.readU64 (accs7 + 0) = dex := by svm_frame_close
  have t1 : s₈.readU64 (accs7 + 8) = pfl := by svm_frame_close
  have t2 : s₈.readU64 (accs7 + 16) = owner := by svm_frame_close
  have t3 : s₈.readU64 (accs7 + 24) = token := by svm_frame_close
  have t4 : s₈.readU64 (accs7 + 32) = mint := by svm_frame_close
  have t5 : s₈.readU64 (accs7 + 40) = vault := by svm_frame_close
  have t6 : s₈.readU64 (accs7 + 48) = tp := by svm_frame_close
  rw [deposit_cpi_body_shape, t0, t1, t2, t3, t4, t5, t6] at run
  have r1 := room.1
  have r2 := room.2
  have hs := hstack.2
  have hs1 := hstack.1
  have nz' := UInt64.lt_iff_toNat_lt.mp nz
  obtain ⟨u, spec, cfg, bytes⟩ := deposit_body_spec ⟨by omega, by omega⟩
    (UInt64.lt_iff_toNat_lt.mpr (by
      change 1208 < s₈.stackSp.toNat
      change 1264 < s.stackSp.toNat at nz'
      omega)) mems run
  refine ⟨s₈, u, by svm_frame_close, hstack, ?_, ?_, spec, cfg, bytes⟩
  · apply SplTransport.TailMeta.of_plain
    simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact ⟨_, _, rfl⟩
  · simp only [hs₈, hs₇, hs₆, hs₅, hs₄, hs₃, hs₂, hs₁]
    exact ⟨rfl, rfl, rfl⟩

/-- Address geometry keeping the vault supply outside every forwarded account write window. -/
structure DepositSupplyLayout (s : SvmState) (vData : Ptr) (views : List AccountView) : Prop where
  room : StackRoom s 1264
  nonzero : (1264 : UInt64) < s.stackSp
  headers : ∀ a ∈ views, inAccMem a 88
  word : inAccMem (vData + PvOff.totalShares) 8
  nowrap : ∀ a ∈ views, a.dataPtr.toNat + (s.readU64 (a + ABI.accDataLenOffset)).toNat +
    MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64
  outside : ∀ x, inSpan (vData + PvOff.totalShares) 8 x → ¬ CpiCommitted.CpiFoot s views x

/-- The deposit transfer tail (table setup plus the Core `DepositCollateral` CPI) is an instance of the
    reusable CPI frame `AbstractExactVaultSpecCpi.CpiKeeps`. -/
theorem deposit_tail_keeps {s t : SvmState} {pp dex pfl owner token mint vault tp : AccountView}
    {amount : UInt64} (room : StackRoom s 1264) (nz : (1264 : UInt64) < s.stackSp)
    (mems : ∀ a ∈ [dex, pfl, owner, token, mint, vault, tp], inAccMem a 88)
    (nowrap : ∀ a ∈ [dex, pfl, owner, token, mint, vault, tp], a.dataPtr.toNat +
      (s.readU64 (a + ABI.accDataLenOffset)).toNat + MAX_PERMITTED_DATA_INCREASE.toNat < 2 ^ 64)
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    AbstractExactVaultSpecCpi.CpiKeeps s t [dex, pfl, owner, token, mint, vault, tp] := by
  obtain ⟨table, u, frame, step, _, _, spec, _, _⟩ := deposit_tail_spec room nz mems run
  have same (y : Ptr) (yHi : STACK_MEM_HI.toNat ≤ y.toNat) : table.mem y = s.mem y :=
    frame_false_above frame (Nat.le_trans room.2 yHi)
  exact .of_prefix same mems (AbstractExactVaultSpecCpi.forward_cpi_keeps spec (Nat.le_trans step.2 room.2) mems
    fun a ha => AbstractExactVaultSpecCpi.CpiKeeps.len_eq same (mems a ha) ▸ nowrap a ha)

/-- A vault supply word outside the forwarded account footprints survives the actual final CPI state. -/
theorem deposit_tail_supply {s t : SvmState}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t) :
    t.readU64 (vData + PvOff.totalShares) = s.readU64 (vData + PvOff.totalShares) :=
  readU64_eq_of_memEqRange (Nat.le_of_lt layout.word.2) fun x hx =>
    deposit_tail_keeps layout.room layout.nonzero layout.headers layout.nowrap run x
      (Nat.le_trans layout.word.1 hx.1) (layout.outside x hx)

/-- Capital credit composed through the real table allocation and committed linked call. -/
theorem deposit_tail_capital {s0 s t : SvmState} {H K : Prop}
    {pp dex pfl owner token mint vault tp : AccountView} {amount : UInt64} {vData : Ptr}
    (layout : DepositSupplyLayout s vData [dex, pfl, owner, token, mint, vault, tp])
    (run : depositTransferTail pp dex pfl owner token mint vault tp amount s = .ok () t)
    (preserved : H → K → s.readU64 (pfl.dataPtr + PflOff.capital) = s0.readU64 (pfl.dataPtr + PflOff.capital)) :
    ∃ table u, let L := depositLayout (table.stackSp - 1208) dex pfl owner token mint vault tp
      CpiForwardSpec table u t L.call pp ⟨table.stackSp - 1208 + 1120, 9⟩ L.entries L.views 1208 ∧
      (LinkedCoreDepositInputs table u L pp pfl amount → H → K →
        t.readU64 (pfl.dataPtr + PflOff.capital) = s0.readU64 (pfl.dataPtr + PflOff.capital) + amount ∧
        (t.readU64 (pfl.dataPtr + PflOff.capital)).toNat =
          (s0.readU64 (pfl.dataPtr + PflOff.capital)).toNat + amount.toNat) := by
  obtain ⟨table, u, frame, step, _, _, spec, _, _⟩ :=
    deposit_tail_spec layout.room layout.nonzero layout.headers run
  refine ⟨table, u, spec, fun I hH hK => ?_⟩
  have credit := I.credit spec (Nat.le_trans step.2 layout.room.2)
  rwa [frame_false_u64 frame (Nat.le_trans layout.room.2 I.capitalMem.1) (Nat.le_of_lt I.capitalMem.2),
    preserved hH hK] at credit

end DepositCpiBridge

end Percolator.Verify.AbstractVaultDeposit

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultDeposit."
