import Percolator.Verify.AbstractVaultInvExitArm

/-!
# Concrete `UnwindW`: the Compiled Reducing Fill on the Inventory-Bearing Fixture (Issue #195)

`fill_witness` inhabits `UnwindW raw1 t raw2` with the kernel-checked compiled Core `TradeWithMatcher`
run of `AbstractVaultInvExitRuns.fill_run` against the ARMED matcher context:
- `fill_parse`, `fill_unpack`: `t.lpPfl` and `t.mctx` are the accounts the compiled handler unpacks.
- `fill_pfl_pre`: the LP portfolio of the transaction is wordwise the vault portfolio of `raw1.svm`
  (structural `ser_word_eq`, then the frame of the single exit-word write of `raw1`).
- `fill_pfl_post`: the vault portfolio of `raw2.svm` is wordwise the LP portfolio of the compiled
  post-state (from the 976 kernel-checked bytes of `fill_run`).
- `reduces`: `totalIm` falls from `10000` to `5000`, and `fill_frame` shows every other abstract field
  (shares, queue, custody, wealth, `armed`) is unchanged between `raw1` and `raw2`.
-/

set_option autoImplicit false

namespace Percolator.Verify.AbstractVaultInvExitFill

open LeanSVM LeanSVM.AccountView LeanSVM.Verify Percolator Percolator.PercolatorVault Percolator.OracleAmmMatcher
open Percolator.Core.TradeAndLiqOps Percolator.Verify.TypedChainComposition
open Percolator.Verify.AbstractVaultLpWitnessFixture Percolator.Verify.AbstractVaultLpOracleAmmFixture
open Percolator.Verify.TypedCoreOwnerScopedNi Percolator.Verify.AbstractOpenOwnerBase
open Percolator.Verify.AbstractVaultSovereignModel Percolator.Verify.AbstractVaultSovereignConcState
open Percolator.Verify.AbstractVaultSovereignConcTx Percolator.Verify.AbstractVaultInvExitData
open Percolator.Verify.AbstractVaultInvExitKit Percolator.Verify.AbstractVaultInvExitRuns
open Percolator.Verify.AbstractVaultInvExitStates Percolator.Verify.AbstractVaultInvExitArm

/-- Account `i` of the Core Op 23 serialization. -/
def fillAcc (i : Nat) : AccountView := accPtr ACC_MEM_LO (txAccSpecs (ixDb 1) ammMetas ammSigners) i

def fillIxS : LeanSVM.ByteSlice :=
  ⟨afterAccsPtr ACC_MEM_LO (txAccSpecs (ixDb 1) ammMetas ammSigners) + 8, 20⟩

/-- The Core `TradeWithMatcher` transaction with compiled post-state `post`. -/
def fillTx (post : SvmState) : CoreTradeTx :=
  ⟨ACC_MEM_LO, fillS, post, 8, fillAcc 0, fillIxS, fillIxS.ptr + 20, fillAcc 3, fillAcc 5⟩

theorem fill_parse : Input.parseIxOnly ACC_MEM_LO fillS = .ok (8, fillAcc 0, fillIxS, fillIxS.ptr + 20) fillS := by
  have hP := (fill_bounds.valid_input_withCpi concreteTypedWorld.progId (matcherCpi 10 1000)).parseIxOnly_valid
  have e1 : UInt64.ofNat (txAccSpecs (ixDb 1) ammMetas ammSigners).length = 8 := by decide +kernel
  have e2 : UInt64.ofNat fillIx.size = 20 := by decide +kernel
  rw [e1, e2] at hP
  exact hP

theorem fill_unpack_check : WitnessAuto.stepOkPred (TradeWithMatcherPrefixAccs.unpack ACC_MEM_LO fillS)
    (fun r _ => r.2.2.2.1 == fillAcc 3 && r.2.2.2.2.2.1 == fillAcc 5) = true := by decide +kernel

/-- The compiled handler unpacks `fillAcc 3` as the LP portfolio and `fillAcc 5` as the matcher context. -/
theorem fill_unpack : ∃ (dex taker owner prog : AccountView) (oix : LeanSVM.ByteSlice) (oprog : Ptr),
    TradeWithMatcherPrefixAccs.unpack ACC_MEM_LO fillS =
      .ok (dex, taker, owner, fillAcc 3, prog, fillAcc 5, oix, oprog) fillS := by
  obtain ⟨⟨dex, taker, owner, lp, prog, mctx, oix, oprog⟩, post, hRun, hChk⟩ :=
    WitnessAuto.of_stepOkPred fill_unpack_check
  have hPure : PureM (TradeWithMatcherPrefixAccs.unpack ACC_MEM_LO) :=
    PureM.bind (LeanSVM.Verify.PeelFrameAuto.instUnpack6 ACC_MEM_LO _).pureM fun _ => PureM.pure _
  obtain rfl := hPure _ _ _ hRun
  simp only [Bool.and_eq_true, beq_iff_eq] at hChk
  obtain ⟨rfl, rfl⟩ := hChk
  exact ⟨dex, taker, owner, prog, oix, oprog, hRun⟩

/-- Key, exit-word, opcode and pre-fill `totalIm` reads (each key compared to its literal). -/
theorem fill_static :
    readPubkey fillS (keyPtr (fillAcc 5)) = sampleAmmCtxKey ∧
    readPubkey raw1.svm (keyPtr wdAmm) = sampleAmmCtxKey ∧
    readPubkey fillS (keyPtr (fillAcc 3)) = sampleLpPflKey ∧
    readPubkey raw1.svm (keyPtr wdA.vaultPfl) = sampleLpPflKey ∧
    fillS.readU64 (dataPtr (fillAcc 5) + AmmOff.exitRequestSlot) = 10 ∧
    fillS.readU8 fillIxS.ptr = IxOp.tradeWithMatcher ∧ fillS.slot = raw1.svm.slot ∧
    (fillS.readU64 (dataPtr (fillAcc 3) + PflOff.totalIm)).toNat = 10000 := by decide +kernel

theorem fill_nodup : ((txAccSpecs (ixDb 1) ammMetas ammSigners)[3]'(by decide +kernel)).isDup = false := by
  decide +kernel

theorem fillS_mem : fillS.mem =
    (serializeTx (ixDb 1) ammMetas ammSigners fillIx concreteTypedWorld.progId).mem := rfl

/-- The LP portfolio of the fill transaction is wordwise the vault portfolio of the armed state. -/
theorem fill_pfl_pre (off : UInt64) (ho : off.toNat + 8 ≤ PflOff.size.toNat) :
    fillS.readU64 (dataPtr (fillAcc 3) + off) = raw1.svm.readU64 (dataPtr wdA.vaultPfl + off) := by
  have hSz : PflOff.size.toNat = 976 := rfl
  have hp : (dataPtr wdA.vaultPfl + off).toNat = 17179921720 + off.toNat := by
    rw [UInt64.toNat_add, show (dataPtr wdA.vaultPfl).toNat = 17179921720 from by decide, Nat.mod_eq_of_lt (by omega)]
  have hE : raw0.exitReqPtr.toNat = 17179996088 := by decide +kernel
  have hW : raw1.svm.readU64 (dataPtr wdA.vaultPfl + off) = (wdS 0).readU64 (dataPtr wdA.vaultPfl + off) := by
    change ((wdS 0).writeU64 raw0.exitReqPtr 10).readU64 _ = _
    refine SvmState.readU64_writeU64_disjoint _ _ _ _ (Or.inr (UInt64.le_iff_toNat_le.mpr ?_))
      (UInt64.le_iff_toNat_le.mpr ?_) (UInt64.le_iff_toNat_le.mpr ?_)
    · rw [UInt64.toNat_add, hp, hE, show (8 : UInt64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [hE]
      decide
    · rw [hp, show (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 18446744073709551607 from rfl]
      omega
  have hfit : off.toNat + 8 ≤ (ixPflAcct 0).data.size := by
    rw [ixPfl_size.1]
    exact ho
  rw [hW, ← wd0_ptrs.2]
  exact ser_word_eq (acct := ixPflAcct 0) fillS_mem (wdS_mem 0) fill_bounds (wd_bounds 0 (Or.inl rfl))
    (j1 := 3) (j2 := 5) (by decide) (by decide) fill_nodup wd0_nodup.2 (ix_pfl_lk 1) (ix_pfl_lk 0) off hfit

/-- Fieldwise extensionality of the abstract state. -/
theorem abs_ext {a b : VaultAbsState} (h1 : a.slot = b.slot) (h2 : a.totalShares = b.totalShares)
    (h3 : a.pendingShares = b.pendingShares) (h4 : a.userShares = b.userShares)
    (h5 : a.userPending = b.userPending) (h6 : a.unlockSlot = b.unlockSlot) (h7 : a.depositCap = b.depositCap)
    (h8 : a.vaultNav = b.vaultNav) (h9 : a.totalIm = b.totalIm) (h10 : a.armed = b.armed)
    (h11 : a.custody = b.custody) (h12 : a.openGate = b.openGate)
    (h13 : a.coalitionWealth = b.coalitionWealth) : a = b := by
  cases a
  cases b
  simp only [VaultAbsState.mk.injEq]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- Across the fill only `totalIm`, `vaultNav` and the open-leg gate may differ (read off both states). -/
theorem fill_frame : absOfConc raw2 =
    unwindAbs (absOfConc raw2).totalIm (absOfConc raw2).vaultNav (ConcOp3Open raw2) (absOfConc raw1) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, _, _, a10, _, a12⟩ := raw0_fields
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, _, _, b10, b11, b12⟩ := raw2_fields
  rw [raw1_abs]
  exact abs_ext (b1.trans a1.symm) (b2.trans a2.symm) (b3.trans a3.symm) (b4.trans a4.symm) (b5.trans a5.symm)
    (b6.trans a6.symm) (b7.trans a7.symm) rfl rfl b11 (b10.trans a10.symm) rfl (b12.trans a12.symm)

/-- **Concrete `UnwindW`**: a compiled fill whose post-state LP portfolio is bytewise the stage `2`
    portfolio is an `UnwindW` step from the armed state `raw1` to the post-fill state `raw2`. -/
theorem fill_witness (post : SvmState) (run : Core.dispatch ACC_MEM_LO fillS = .ok () post)
    (bytes : ∀ j : Fin 976, post.mem (fillLp + UInt64.ofNat j.val) =
      (wdS 2).mem (dataPtr wdA.vaultPfl + UInt64.ofNat j.val)) : UnwindW raw1 (fillTx post) raw2 := by
  obtain ⟨kC, kC1, kP, kP1, hWord, hOp, hSlot, hIm⟩ := fill_static
  have hReq : raw1.exitReq = 10 := exitReq_setExitReq raw0 10
  have hPost : ∀ off : UInt64, off.toNat + 8 ≤ PflOff.size.toNat →
      raw2.svm.readU64 (dataPtr raw2.wdAccs.vaultPfl + off) = post.readU64 (dataPtr (fillAcc 3) + off) :=
    fun off ho => (words_of_bytes (n := 976) bytes off ho).symm
  refine ⟨fill_parse, hOp, hSlot, fill_unpack, kC.trans kC1.symm, hWord.trans hReq.symm, raw1_canon,
    kP.trans kP1.symm, fill_pfl_pre, run, hPost, ?_, ?_, fill_frame⟩
  · rw [hReq]
    decide
  · change (post.readU64 (dataPtr (fillAcc 3) + PflOff.totalIm)).toNat <
      (fillS.readU64 (dataPtr (fillAcc 3) + PflOff.totalIm)).toNat
    have h2 : (raw2.svm.readU64 (dataPtr raw2.wdAccs.vaultPfl + PflOff.totalIm)).toNat = 5000 :=
      raw2_fields.2.2.2.2.2.2.2.1
    rw [← hPost PflOff.totalIm (by decide), hIm, h2]
    decide

/-- The compiled reducing fill unwinds half of the armed vault's inventory: an `UnwindW` step exists. -/
theorem fill_exists : ∃ t, UnwindW raw1 t raw2 :=
  let ⟨post, run, bytes⟩ := fill_run
  ⟨fillTx post, fill_witness post run bytes⟩

end Percolator.Verify.AbstractVaultInvExitFill

open Lean Elab Command in
#eval show CommandElabM Unit from liftTermElabM do
  LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.AbstractVaultInvExitFill."
