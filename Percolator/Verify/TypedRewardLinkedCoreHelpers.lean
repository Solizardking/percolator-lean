import Percolator.Core.Dispatch
import Percolator.Verify.TypedAuthenticCorePoolFrame
import Percolator.Verify.TypedRewardDbCpiInv
import LeanSVM.Verify.SplTokenSpecs
import LeanSVM.Verify.PeelFrameAuto

/-!
Helper lemmas for compiled Core `handleClaimReward` (`IxOp.claimReward = 21`) on any
`ValidSerializedInput cs ACC_MEM_LO specs 9`: dispatch routing, `RewardTransferAccs.unpack`,
slot geometry, and SPL `TransferChecked` footprint exclusion.
-/
namespace Percolator.Verify.TypedRewardLinkedCoreHelpers

open LeanSVM LeanSVM.Input LeanSVM.Verify LeanSVM.Verify.MathSpecs
open LeanSVM.Verify.DoStep LeanSVM.Verify.SymExec LeanSVM.Verify.PeelFrameAuto
open LeanSVM.Verify.SplTokenSpecs
open Percolator Percolator.Core Percolator.Core.VaultOps
open Percolator.Verify.TypedAuthenticCorePoolFrame

/-- Route `Core.dispatch` on a 9-byte `ValidSerializedInput` with tag `IxOp.claimReward`
directly to `Core.VaultOps.handleClaimReward`. -/
theorem dispatch_claimReward {cs cs' : SvmState} {specs : List SerializedAccSpec}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs 9)
    (hOp : cs.mem (afterAccsPtr ACC_MEM_LO specs + 8) = IxOp.claimReward)
    (hRun : Core.dispatch ACC_MEM_LO cs = .ok () cs') :
    handleClaimReward ACC_MEM_LO cs = .ok () cs' := by
  unfold Core.dispatch at hRun
  svm_symexec hRun
  cases hv.parseIxOnly_valid.symm.trans hparse
  simp only [u64_add_0] at hRun
  have hEq : cs.readU8 (afterAccsPtr ACC_MEM_LO specs + 8) = 21 := hOp
  rw [hEq] at hRun
  simpa [IxOp.initDex, IxOp.createMarket, IxOp.updateOracle, IxOp.initPortfolio,
    IxOp.depositCollateral, IxOp.withdrawCollateral, IxOp.depositInsurance, IxOp.withdrawInsurance,
    IxOp.refreshLeg, IxOp.trade, IxOp.liquidate, IxOp.clearDeadLeg, IxOp.startWindDown,
    IxOp.resolveMarket, IxOp.claimResolved, IxOp.closeAccount, IxOp.claimReward] using hRun

/-- Eliminate `RewardTransferAccs.unpack` on any `ValidSerializedInput`. -/
theorem unpack_rewardTransfer {cs s' : SvmState} {specs : List SerializedAccSpec}
    {ixLen : UInt64} (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {r}
    (h : RewardTransferAccs.unpack ACC_MEM_LO cs = .ok r s') :
    s' = cs ∧ ∃ _ : 7 ≤ specs.length,
      r = (accPtr ACC_MEM_LO specs 0, accPtr ACC_MEM_LO specs 1, accPtr ACC_MEM_LO specs 2,
        accPtr ACC_MEM_LO specs 3, accPtr ACC_MEM_LO specs 4, accPtr ACC_MEM_LO specs 5,
        accPtr ACC_MEM_LO specs 6, ⟨afterAccsPtr ACC_MEM_LO specs + 8, ixLen⟩,
        afterAccsPtr ACC_MEM_LO specs + 8 + ixLen) ∧
      ∀ k : Fin 7, (specs[k.val]'(by omega)).isDup = false := by
  unfold RewardTransferAccs.unpack unpack7 at h
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, a6, ix, pid⟩, s1, hp, hrest⟩ := (bind_ok_iff ..).mp h
  obtain ⟨rfl, hLen, h0, h1, h2, h3, h4, h5, h6, hix, hpid, hNd⟩ := hv.parseStrict7_ok hp
  obtain ⟨hEq, rfl⟩ := (pure_ok_iff ..).mp hrest
  refine ⟨rfl, hLen, ?_, fun k => by
    match k with
    | ⟨0, _⟩ => exact hNd.1
    | ⟨1, _⟩ => exact hNd.2.1
    | ⟨2, _⟩ => exact hNd.2.2.1
    | ⟨3, _⟩ => exact hNd.2.2.2.1
    | ⟨4, _⟩ => exact hNd.2.2.2.2.1
    | ⟨5, _⟩ => exact hNd.2.2.2.2.2.1
    | ⟨6, _⟩ => exact hNd.2.2.2.2.2.2⟩
  subst hEq h0 h1 h2 h3 h4 h5 h6 hix hpid
  rfl

theorem w64_out {s : SvmState} {p v x : UInt64} (hNW : p.toNat + 8 ≤ 2 ^ 64)
    (hOut : x.toNat < p.toNat ∨ p.toNat + 8 ≤ x.toNat) : (s.writeU64 p v).mem x = s.mem x :=
  mem_writeU64_outside_span s p x v hNW fun hIn => by
    unfold inSpan at hIn
    have : (8 : UInt64).toNat = 8 := rfl
    omega

theorem slot_in_bounds {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {k : Nat} (hk : k < specs.length)
    (hnd : (specs[k]'hk).isDup = false) :
    let p := accPtr ACC_MEM_LO specs k
    ACC_MEM_LO.toNat ≤ p.toNat ∧
    p.toNat + 88 + (specs[k]'hk).dataLen.toNat + 10240 < 2 ^ 64 ∧
    cs.readU64 (p + ABI.accDataLenOffset) = (specs[k]'hk).dataLen ∧
    WireAuto.CpiBufAuto.inAccMem p 88 := by
  have hb := nonDup_slot_bounds hv (k := k) hk hnd
  dsimp only at hb
  have hEq := hb.2.2.1
  rw [hEq] at hb
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  refine ⟨hb.2.1, by omega, hEq, ⟨by omega, by omega⟩⟩

theorem slot_disj_nat {cs : SvmState} {specs : List SerializedAccSpec} {ixLen : UInt64}
    (hv : ValidSerializedInput cs ACC_MEM_LO specs ixLen) {i j : Nat}
    (hi : i < specs.length) (hj : j < specs.length) (hne : i ≠ j)
    (hni : (specs[i]'hi).isDup = false) (hnj : (specs[j]'hj).isDup = false) :
    (accPtr ACC_MEM_LO specs i).toNat + 88 + (specs[i]'hi).dataLen.toNat + 10240 ≤
      (accPtr ACC_MEM_LO specs j).toNat ∨
    (accPtr ACC_MEM_LO specs j).toNat + 88 + (specs[j]'hj).dataLen.toNat + 10240 ≤
      (accPtr ACC_MEM_LO specs i).toNat := by
  have hbi := nonDup_slot_bounds hv hi hni
  have hbj := nonDup_slot_bounds hv hj hnj
  dsimp only at hbi hbj
  rw [hbi.2.2.1] at hbi
  rw [hbj.2.2.1] at hbj
  have hd := slot_disj_other hv hi hj hne
  have h10240 : MAX_PERMITTED_DATA_INCREASE.toNat = 10240 := rfl
  omega

theorem add_nat {a b : UInt64} (n : Nat) (hb : b.toNat = n) (h : a.toNat + n < 2 ^ 64) :
    (a + b).toNat = a.toNat + n := by
  rw [u64_add_toNat_noWrap (by omega), hb]

theorem not_spl_gen {src dst : AccountView} {x : UInt64} (hs : src.toNat + 253 < 2 ^ 64)
    (hd : dst.toNat + 253 < 2 ^ 64)
    (h1 : ¬ (src.toNat + 72 ≤ x.toNat ∧ x.toNat < src.toNat + 80))
    (h2 : ¬ (src.toNat + 152 ≤ x.toNat ∧ x.toNat < src.toNat + 217))
    (h3 : ¬ (dst.toNat + 72 ≤ x.toNat ∧ x.toNat < dst.toNat + 80))
    (h4 : ¬ (dst.toNat + 152 ≤ x.toNat ∧ x.toNat < dst.toNat + 160)) :
    ¬ SplTransferFootprintGen src dst x := by
  have hDs : (AccountView.dataPtr src).toNat = src.toNat + 88 := add_nat 88 rfl (by omega)
  have hDd : (AccountView.dataPtr dst).toNat = dst.toNat + 88 := add_nat 88 rfl (by omega)
  have hAs : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [add_nat 64 rfl (by omega), hDs]
  have hAd : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [add_nat 64 rfl (by omega), hDd]
  have hLs : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 := add_nat 72 rfl (by omega)
  have hLd : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := add_nat 72 rfl (by omega)
  have h65 : (65 : UInt64).toNat = 65 := rfl
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rintro (a | b | c | d)
  all_goals
    unfold inSpan at *
    omega

theorem not_spl_tight {src dst : AccountView} {x : UInt64} (hs : src.toNat + 253 < 2 ^ 64)
    (hd : dst.toNat + 253 < 2 ^ 64)
    (h1 : ¬ (src.toNat + 72 ≤ x.toNat ∧ x.toNat < src.toNat + 80))
    (h2 : ¬ (src.toNat + 152 ≤ x.toNat ∧ x.toNat < src.toNat + 160))
    (h3 : ¬ (dst.toNat + 72 ≤ x.toNat ∧ x.toNat < dst.toNat + 80))
    (h4 : ¬ (dst.toNat + 152 ≤ x.toNat ∧ x.toNat < dst.toNat + 160)) :
    ¬ SplTransferFootprintTight src dst x := by
  have hDs : (AccountView.dataPtr src).toNat = src.toNat + 88 := add_nat 88 rfl (by omega)
  have hDd : (AccountView.dataPtr dst).toNat = dst.toNat + 88 := add_nat 88 rfl (by omega)
  have hAs : (AccountView.dataPtr src + 64).toNat = src.toNat + 152 := by
    rw [add_nat 64 rfl (by omega), hDs]
  have hAd : (AccountView.dataPtr dst + 64).toNat = dst.toNat + 152 := by
    rw [add_nat 64 rfl (by omega), hDd]
  have hLs : (src + ABI.accLamportsOffset).toNat = src.toNat + 72 := add_nat 72 rfl (by omega)
  have hLd : (dst + ABI.accLamportsOffset).toNat = dst.toNat + 72 := add_nat 72 rfl (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  rintro (a | b | c | d)
  all_goals
    unfold inSpan at *
    omega

end Percolator.Verify.TypedRewardLinkedCoreHelpers

#print axioms Percolator.Verify.TypedRewardLinkedCoreHelpers.dispatch_claimReward
#print axioms Percolator.Verify.TypedRewardLinkedCoreHelpers.unpack_rewardTransfer
#eval LeanSVM.Verify.Hygiene.auditNamespace "Percolator.Verify.TypedRewardLinkedCoreHelpers."
